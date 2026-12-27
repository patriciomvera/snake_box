import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s29265 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864780748316999696) (lf 9002983996548232970314) (lf 90117)) (node (lf 1581231) (lf 138548129792016) (lf 1581231) (lf 1581231)) (node (lf 65426780905495) (lf 136352327729216) (lf 65426780905495) (lf 65426780905495)) (node (lf 9150697582724241866934) (lf 1099000919121363032) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154255887) (lf 13087653934) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 7896071240443822080028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767837) (lf 9298086866831360507980) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 972888576092618764) (lf 1056891) (lf 1056891))) (node (node (lf 14564139159) (lf 918841539252813888) (lf 14564139159) (lf 14564139159)) (node (lf 565315) (lf 105558753935400) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 127556167467103) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 111061815083046) (lf 3522845) (lf 3522845))) (node (node (lf 1269911) (lf 1008926176385433690) (lf 1269911) (lf 1269911)) (node (lf 120960038027460) (lf 927840484922605620) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194343) (lf 13154115652) (lf 16175194343) (lf 16175194343)) (node (lf 3490135) (lf 9003056034351061729318) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335435) (lf 1135014318145765392) (lf 1335435) (lf 1335435)) (node (lf 102816485367955) (lf 1008885487811330064) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777753) (lf 8043744292016778559552) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 120955406614536) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10035172900632860393480) (lf 107214463991860) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136901614297269) (lf 8043699236229295472668) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103322218701) (lf 9150666036628746534988) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056415) (lf 111060607123476) (lf 2056415) (lf 2056415))) (node (node (lf 972878685320413320) (lf 14631329882) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1026932878448541828) (lf 1135019264605519912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 81370235961356) (lf 16577798375) (lf 16577798375)) (node (lf 3326259) (lf 108863999754296) (lf 3326259) (lf 3326259))) (node (node (lf 1319069) (lf 6641530507245635469328) (lf 1319069) (lf 1319069)) (node (lf 6510207053) (lf 112162400469046) (lf 6510207053) (lf 6510207053)) (node (lf 1990771) (lf 14967079004) (lf 1990771) (lf 1990771)) (node (lf 3440993) (lf 8560172056890246201400) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4764803079) (lf 963859940924637212) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412501) (lf 85767544438812) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694859) (lf 117661569302606) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854496202495295672) (lf 882786895388639244) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14161240211) (lf 107214598209590) (lf 14161240211) (lf 14161240211)) (node (lf 104466155454618) (lf 8265105201110486532124) (lf 104466155454618) (lf 104466155454618)) (node (lf 1827035) (lf 981902372551442516) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 8117396136133673811988) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 981896882039767116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663051) (lf 136351119769646) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 122610042732556) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522881) (lf 120959433146436) (lf 3522881) (lf 3522881))) (node (node (lf 1368103) (lf 6715425569931664982032) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 864793388674187322) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 891820484734795844) (lf 68727597867093) (lf 68727597867093)) (node (lf 3309941) (lf 1098989367538040892) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9740061023700435124228) (lf 1335336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 134152768102548) (lf 7084369465202851627036) (lf 134152768102548) (lf 134152768102548)) (node (lf 9224371956933029675162) (lf 138552827412566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 990883183660941324) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 927848738104918074) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 1008905279020367912) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 9150593984532266614870) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 9002902902068126203924) (lf 3219847) (lf 3219847))) (node (node (lf 120957017759898) (lf 117653516222499) (lf 120957017759898) (lf 120957017759898)) (node (lf 8634058124478159274122) (lf 8265006135112823734324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2072811) (lf 1004418175557320724) (lf 2072811) (lf 2072811)) (node (lf 3293515) (lf 134155988795496) (lf 3293515) (lf 3293515))) (node (node (lf 10920940896786378440712) (lf 837748701165731856) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 46734814781461) (lf 963872580610719802) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117027414004498612) (lf 972888576562495562) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3408255) (lf 7969939303522319876164) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 155655) (lf 918841536031588368) (lf 8560280157574954451026) (lf 155655)) (node (lf 1581201) (lf 8855355968876922372112) (lf 1581201) (lf 1581201)) (node (lf 119311441748167) (lf 8855355995265201438784) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528305946681) (lf 828737101985054728) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956871) (lf 963877534318641198) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558581) (lf 9150449837458353291292) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718556749) (lf 1080976068271833164) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007727) (lf 990907372917112844) (lf 1007727) (lf 1007727))) (node (node (lf 12416360585) (lf 981890282822516800) (lf 12416360585) (lf 12416360585)) (node (lf 1614019) (lf 1135012667535654952) (lf 1614019) (lf 1614019)) (node (lf 1908965) (lf 1004384089891045384) (lf 1908965) (lf 1908965)) (node (lf 3522847) (lf 134151559610406) (lf 3522847) (lf 3522847))) (node (node (lf 1237135) (lf 1135026965952036954) (lf 1237135) (lf 1237135)) (node (lf 7449731143) (lf 1008905279020630068) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 14966898758) (lf 16040911055) (lf 16040911055)) (node (lf 3227993) (lf 9003001997752602951730) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7158066364012550996100) (lf 810737553593761820) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133602945163411) (lf 9298122862643030704144) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526963769429) (lf 9298167925027583557696) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641238745) (lf 7231952413996934955016) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3422724115) (lf 981891933230809140) (lf 3422724115) (lf 3422724115)) (node (lf 12953526453) (lf 9298077833243826683932) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520908) (lf 1080977167783460942) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2023615) (lf 127553281785876) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 16107724912) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504854511682) (lf 131948912214056) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 1826828) (lf 16040911015) (lf 16040911015)) (node (lf 3473719) (lf 127555697705016) (lf 3473719) (lf 3473719))) (node (node (lf 1319057) (lf 702640712344371216) (lf 1319057) (lf 1319057)) (node (lf 6510206993) (lf 131953610063926) (lf 6510206993) (lf 6510206993)) (node (lf 7718199347) (lf 16376127604) (lf 7718199347) (lf 7718199347)) (node (lf 3162467) (lf 7969939296925250109496) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597689991) (lf 1008895937198424092) (lf 9597689991) (lf 9597689991)) (node (lf 64325524299797) (lf 1080949679992406044) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 136353267253326) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 491532) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004465157) (lf 1008906383028650038) (lf 29139004465157) (lf 29139004465157)) (node (lf 35738222026805) (lf 9298140883638609985564) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321753) (lf 1008926169741606996) (lf 6510321753) (lf 6510321753)) (node (lf 17249050849) (lf 945837291111677972) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569877) (lf 1080976073842098252) (lf 51131384569877) (lf 51131384569877)) (node (lf 99740291179273090748661770) (lf 7084369478396991160372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093924) (lf 12819005460) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227973) (lf 134153707094086) (lf 3227973) (lf 3227973))) (node (node (lf 88859811120682653817520134) (lf 7527082309176361648144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981902380672499858) (lf 9298023806540972556346) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329169461) (lf 1004418178778546244) (lf 68727329169461) (lf 68727329169461)) (node (lf 3449251) (lf 1098997064119550012) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79174032212100) (lf 113262784528424) (lf 79174032212100) (lf 79174032212100)) (node (lf 93696104730989123407855654) (lf 8043600157037493141532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555817045) (lf 138553095848026) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 990893079265738764) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237127) (lf 981886984287633466) (lf 1237127) (lf 1237127)) (node (lf 1564855) (lf 100061195714600) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 9298167939321234718810) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 9002956945263654748180) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 123158389325908) (lf 270359) (lf 270359)) (node (lf 5167996941) (lf 113261777895476) (lf 5167996941) (lf 5167996941)) (node (lf 16980517069) (lf 1044916484390510612) (lf 16980517069) (lf 16980517069)) (node (lf 3244369) (lf 8560090982201348735014) (lf 3244369) (lf 3244369))) (node (node (lf 10994736881380117200906) (lf 864770298930003984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133264076821) (lf 8043744288718243676218) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 1044946171204460618) (lf 8121147479) (lf 8121147479)) (node (lf 102265520676922) (lf 8117540277710028996676) (lf 102265520676922) (lf 102265520676922))))) (node (node (node (node (lf 1204357) (lf 981874338628845584) (lf 9003056061838852423768) (lf 1204357)) (node (lf 131954281660560) (lf 7896134284241535614992) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415255) (lf 9150512907644345892928) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643491687329514818043960) (lf 7231790284410349322248) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 13892706443) (lf 1135002774548742190) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 10469670940) (lf 66524816023607) (lf 66524816023607)) (node (lf 105181121531399715726983244) (lf 8265105227498765598796) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 115457138689183988937637950) (lf 1098999263142838284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14563942537) (lf 1135012670153392192) (lf 14563942537) (lf 14563942537)) (node (lf 1613893) (lf 14362001448) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 882780300131205128) (lf 1876165) (lf 1876165)) (node (lf 3260715) (lf 11945869362) (lf 3260715) (lf 3260715))) (node (node (lf 1826959) (lf 1117015865977405536) (lf 1826959) (lf 1826959)) (node (lf 113813078204559) (lf 9298140896832749518900) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 14094426194) (lf 1974385) (lf 1974385)) (node (lf 3440987) (lf 972878680487854136) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 864780749122306076) (lf 4630618117) (lf 4630618117)) (node (lf 8929061900174174208146) (lf 9150666003643397701648) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1549304248956297300) (lf 13690896460) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 141303956185273) (lf 1098953083654209544) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570453523) (lf 1135014320561684532) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 9150512887853136592924) (lf 1531963) (lf 1531963)) (node (lf 1135028616763637916) (lf 9150548944137946316878) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067577) (lf 7969741118750436147220) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 16913031292) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 1008926169741606952) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 6375833612) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391803) (lf 13556596796) (lf 3391803) (lf 3391803))) (node (node (lf 15100813457) (lf 810727101253877776) (lf 15100813457) (lf 15100813457)) (node (lf 7583932433) (lf 7896134305132256542774) (lf 7583932433) (lf 7583932433)) (node (lf 16443662515) (lf 882810542673657912) (lf 16443662515) (lf 16443662515)) (node (lf 3178857) (lf 9003002001051137835064) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208351879) (lf 1134996726765027356) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025331) (lf 6862999529118679597084) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733373595) (lf 15033172052) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 14496235532) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312403) (lf 1116992774085738550) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860085) (lf 9298239962830412316700) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474209) (lf 1117015860944044116) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249018049) (lf 1098959680723976212) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280076) (lf 963883583041880142) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113813212455051) (lf 102266661453876) (lf 113813212455051) (lf 113813212455051)) (node (lf 7181262891) (lf 860288693830090772) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 118761349382226) (lf 3162439) (lf 3162439))) (node (node (lf 1035927981531652258) (lf 8855247882485865283600) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51133264076883) (lf 123157785346106) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905641320629) (lf 909835982755938374) (lf 136905641320629) (lf 136905641320629)) (node (lf 3375485) (lf 7748524331441874059332) (lf 3375485) (lf 3375485)))) (node (node (node (lf 5033517067) (lf 119859854393384) (lf 5033517067) (lf 5033517067)) (node (lf 135802102669491) (lf 837755298235498524) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398294605) (lf 136355548954736) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980599029) (lf 127550328635404) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282159239) (lf 1080966176089964602) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 12482723880) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892515) (lf 12818571276) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 8560280123490093989908) (lf 3178765) (lf 3178765))) (node (node (lf 778267) (lf 138549404860500) (lf 778267) (lf 778267)) (node (lf 6241755205) (lf 123157382692916) (lf 6241755205) (lf 6241755205)) (node (lf 1876173) (lf 1826858) (lf 1876173) (lf 1876173)) (node (lf 3277139) (lf 909818389160493094) (lf 3277139) (lf 3277139))) (node (node (lf 11142328850567594852390) (lf 112159850332176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045637) (lf 9298276008120105762874) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 990907373118521426) (lf 16712130791) (lf 16712130791)) (node (lf 89619861667856) (lf 9003002007648207601732) (lf 89619861667856) (lf 89619861667856))))) (node (node (node (node (lf 1204359) (lf 1080953530431176720) (lf 1204359) (lf 1204359)) (node (lf 92487031319405306755432466) (lf 9150512881256066826256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191327264458147414166) (lf 1008911876090396736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554777) (lf 91268592222216) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7600842263877932630150) (lf 12080930868) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279119913) (lf 131951865233436) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890977949) (lf 9298140910026889052236) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105567) (lf 101165002326036) (lf 2105567) (lf 2105567))) (node (node (lf 972865490509791368) (lf 13826023502) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11953940565910645915652) (lf 16643981352) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 972852292678778888) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 127555295051826) (lf 3457327) (lf 3457327))) (node (node (lf 6509830173) (lf 1135039058432458864) (lf 6509830173) (lf 6509830173)) (node (lf 999912930287337614) (lf 105565330604086) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194345) (lf 14496292952) (lf 16175194345) (lf 16175194345)) (node (lf 3277149) (lf 7453367412465659838520) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13221666949) (lf 918841536836894748) (lf 13221666949) (lf 13221666949)) (node (lf 31339638579221) (lf 837755296490520604) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711950553) (lf 131955086458956) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812360888) (lf 9002893888271801679880) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161191059) (lf 13087719478) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 1080949679992766492) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 9298167932724164952142) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 828743699323617300) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 112163272949836) (lf 14698111123) (lf 14698111123)) (node (lf 963883583311200390) (lf 112161863598126) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 122609103093772) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 16375513148) (lf 3408193) (lf 3408193))) (node (node (lf 352291) (lf 918813493921382416) (lf 352291) (lf 352291)) (node (lf 1728595) (lf 1116992771199762486) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 107758515421244) (lf 16846315699) (lf 16846315699)) (node (lf 3457393) (lf 990899676335603772) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13356032135) (lf 102265520603176) (lf 13356032135) (lf 13356032135)) (node (lf 134152768102578) (lf 810733700471226396) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003407855771) (lf 119861129461846) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 91263491948556) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147990677) (lf 13087752250) (lf 12147990677) (lf 12147990677)) (node (lf 68723839311901) (lf 819754091852234792) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 1135043453861691476) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9482761497348356702400) (lf 7969876226739257507860) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 121506840682645) (lf 1080977171206242382) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634058124478226456770) (lf 9297996781644673400884) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 1004411578487455764) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 127557845188696) (lf 3162443) (lf 3162443))) (node (node (lf 31338833174537) (lf 819734302656217104) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132995625029) (lf 918836584202731578) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205941) (lf 1098987168514752575) (lf 136905641205941) (lf 136905641205941)) (node (lf 3506557) (lf 7969903274725300846660) (lf 3506557) (lf 3506557)))) (node (node (node (lf 42333143965709) (lf 131954482479144) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617327796375) (lf 9297996768450533867548) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398229021) (lf 7896134317226884448332) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719069) (lf 990899676335603724) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416376981) (lf 1135014320964337722) (lf 12416376981) (lf 12416376981)) (node (lf 12953526433) (lf 1080966172666970152) (lf 12953526433) (lf 12953526433)) (node (lf 1990851) (lf 12818571324) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 97867675353126) (lf 3277077) (lf 3277077))) (node (node (lf 1319063) (lf 1080981569252753494) (lf 1319063) (lf 1319063)) (node (lf 121509793849541) (lf 918833285667848244) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211023) (lf 14966784056) (lf 7584211023) (lf 7584211023)) (node (lf 3539285) (lf 7748515307749944885286) (lf 3539285) (lf 3539285))) (node (node (lf 16040452263) (lf 119856431841296) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 117660629778496) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 1099000918718709842) (lf 16577880247) (lf 16577880247)) (node (lf 819744752043212816) (lf 9002956972751445442630) (lf 819744752043212816) (lf 819744752043212816)))))) (node (node (node (node (node (lf 155653) (lf 878307490117713936) (lf 9003002010946742485066) (lf 155653)) (node (lf 1433745) (lf 7600977371862391160848) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215151174) (lf 138551351017536) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 1044956066809110620) (lf 2039929) (lf 2039929))) (node (node (lf 5301739535) (lf 918841538044854318) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651826838) (lf 8043645193033766928412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057741) (lf 963882476215369804) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056887) (lf 990902974870536204) (lf 1056887) (lf 1056887))) (node (node (lf 10805747849) (lf 927847087293972544) (lf 10805747849) (lf 10805747849)) (node (lf 581699) (lf 1008911876090232872) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 74773166129160) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 118758396592166) (lf 3359007) (lf 3359007))) (node (node (lf 1269903) (lf 1080983768276009050) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 8265069185507607035956) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 14966882372) (lf 16175194319) (lf 16175194319)) (node (lf 3539287) (lf 134148203708458) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597579) (lf 89620666974236) (lf 1597579) (lf 1597579)) (node (lf 133603213615283) (lf 1116971880478834704) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332287348821) (lf 8265105220901695832128) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956283625) (lf 127552476479496) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9731956873) (lf 963869287243235380) (lf 9731956873) (lf 9731956873)) (node (lf 12953526455) (lf 8265060165114212745244) (lf 12953526455) (lf 12953526455)) (node (lf 123709890863261) (lf 963883575726997582) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056383) (lf 115458653700116) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 125357547602052) (lf 1135020364117164072) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 122605478772748) (lf 15638257863) (lf 15638257863)) (node (lf 3424565) (lf 111063023042616) (lf 3424565) (lf 3424565))) (node (node (lf 10805813393) (lf 6862891436130552741904) (lf 10805813393) (lf 10805813393)) (node (lf 7583948877) (lf 12214501430) (lf 7583948877) (lf 7583948877)) (node (lf 7852679251) (lf 15570821224) (lf 7852679251) (lf 7852679251)) (node (lf 3490145) (lf 9002893914660080746552) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764852231) (lf 963877533110681628) (lf 4764852231) (lf 4764852231)) (node (lf 33538930286613) (lf 963856087935942684) (lf 33538930286613) (lf 33538930286613)) (node (lf 104575551798932480008470554) (lf 119860592590926) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056315) (lf 11140382732) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 963877534855512118) (lf 14161436819) (lf 14161436819)) (node (lf 137451705688242) (lf 9150548916650155622428) (lf 137451705688242) (lf 137451705688242)) (node (lf 1827031) (lf 1008923970718318676) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 8560117993903508357140) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286173) (lf 1008918477656555596) (lf 1286173) (lf 1286173)) (node (lf 50033081294923) (lf 138550143057966) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465828) (lf 120952655151116) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3547567) (lf 127556503011396) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 6862999522521609830416) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605361377491) (lf 8265006138411358617658) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 909834883244310596) (lf 68727597867061) (lf 68727597867061)) (node (lf 3252619) (lf 1098993765584617532) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188972292462395396) (lf 1597480) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1499191) (lf 100066027552796) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 123159932829786) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 101159096745996) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691175955) (lf 102265520816186) (lf 3691175955) (lf 3691175955)) (node (lf 516143) (lf 1080962874132037672) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 9298167937122211463254) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 7748542319452104507412) (lf 3285391) (lf 3285391))) (node (node (lf 120956816408724) (lf 117660831105108) (lf 120956816408724) (lf 120956816408724)) (node (lf 1679437) (lf 8855301945472603127860) (lf 1679437) (lf 1679437)) (node (lf 1925325) (lf 972858889748545556) (lf 1925325) (lf 1925325)) (node (lf 3490127) (lf 909818389160345638) (lf 3490127) (lf 3490127))) (node (node (lf 32438747488267) (lf 9297996761853464100880) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135158293) (lf 1008908577555513402) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980596) (lf 1004421477716131914) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3506559) (lf 8117513256112264724548) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 927848735286345744) (lf 9003002015344788996178) (lf 77978150488493595035746308)) (node (lf 1974465) (lf 9150503874056812068880) (lf 1974465) (lf 1974465)) (node (lf 135804250415315) (lf 9150503900445091135552) (lf 135804250415315) (lf 135804250415315)) (node (lf 66527500640313) (lf 74770817318920) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745239183) (lf 981891932828155950) (lf 11745239183) (lf 11745239183)) (node (lf 31339772813353) (lf 9298023790048298139676) (lf 31339772813353) (lf 31339772813353)) (node (lf 51132995575837) (lf 1117004865827668044) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007711) (lf 1098993765584617484) (lf 1007711) (lf 1007711))) (node (node (lf 14563844233) (lf 1008911880586788928) (lf 14563844233) (lf 14563844233)) (node (lf 1630403) (lf 13690830888) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 12818907144) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 491562) (lf 3326247) (lf 3326247))) (node (node (lf 1564823) (lf 1080987066810892384) (lf 1564823) (lf 1564823)) (node (lf 61028197556295) (lf 1080962874132299828) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 13557555274) (lf 16040911023) (lf 16040911023)) (node (lf 3277145) (lf 882806686598266936) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1089541) (lf 819744752848519196) (lf 1089541) (lf 1089541)) (node (lf 6863008549520194945170) (lf 8855446040869469945872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691900407449987498068) (lf 9298239982621621616704) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905641238713) (lf 8560117987306438590472) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570207763) (lf 1008905283517022260) (lf 5570207763) (lf 5570207763)) (node (lf 16711622837) (lf 927827290783072284) (lf 16711622837) (lf 16711622837)) (node (lf 1008927827197264028) (lf 1117005965339295822) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1958111) (lf 134150351650836) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 16644333688) (lf 6107144219) (lf 6107144219)) (node (lf 12027664488512300269574) (lf 136347495596072) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 6375686156) (lf 16577781959) (lf 16577781959)) (node (lf 3506487) (lf 134152767569976) (lf 3506487) (lf 3506487))) (node (node (lf 1581217) (lf 8264843985735028801552) (lf 1581217) (lf 1581217)) (node (lf 7583948817) (lf 136351656640566) (lf 7583948817) (lf 7583948817)) (node (lf 16577896691) (lf 16375513183) (lf 16577896691) (lf 16577896691)) (node (lf 3228003) (lf 8560235107285029503032) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10134560903) (lf 1008913529384468508) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337364) (lf 1134992876326158364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139091) (lf 138552290541646) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 13153894412) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801187861) (lf 1008913531129298998) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738222026781) (lf 8855446047466539712540) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537184) (lf 1117012562409111636) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050817) (lf 972858889278554132) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569869) (lf 1135019267223158860) (lf 51131384569869) (lf 51131384569869)) (node (lf 99740291233316286277107722) (lf 100067638165556) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136355549880550) (lf 14966489108) (lf 136355549880550) (lf 136355549880550)) (node (lf 3260741) (lf 118760812511306) (lf 3260741) (lf 3260741))) (node (node (lf 100617059360903) (lf 7600869285471334072336) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089988771729391762) (lf 112162668904506) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434528969722038816768052) (lf 972885278027612228) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3539321) (lf 1044956066809086012) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1812045835) (lf 10939433000) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407855638) (lf 9297978754052024352796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817037) (lf 131956428636256) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020102025499227422780) (lf 1044936275599491084) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1499287) (lf 981891933633462330) (lf 1499287) (lf 1499287)) (node (lf 1564847) (lf 1008906378532012072) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 9150666047623862812768) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 8117540251321749930004) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 131952334995540) (lf 778273) (lf 778273)) (node (lf 51132458688581) (lf 12080283700) (lf 51132458688581) (lf 51132458688581)) (node (lf 2072817) (lf 12819152934) (lf 2072817) (lf 2072817)) (node (lf 3162451) (lf 8117396146029278461990) (lf 3162451) (lf 3162451))) (node (node (lf 1433647) (lf 8265006115321614434320) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 9150548933142830039098) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147447) (lf 1099000918181838922) (lf 8121147447) (lf 8121147447)) (node (lf 105564055560256) (lf 8560262135479863541828) (lf 105564055560256) (lf 105564055560256))))) (node (node (node (node (lf 1335429) (lf 981891930814890000) (lf 9003056064037875679324) (lf 1335429)) (node (lf 1466419) (lf 8043708236831480463376) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 9298086860234290741312) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445145505848) (lf 7748299118475156291592) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745222791) (lf 819754099167117364) (lf 11745222791) (lf 11745222791)) (node (lf 66524279136297) (lf 117658213859356) (lf 66524279136297) (lf 66524279136297)) (node (lf 105180088500219139439820828) (lf 9150548943038434689100) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2105595) (lf 91269397528596) (lf 2105595) (lf 2105595))) (node (node (lf 14564139169) (lf 13691543628) (lf 14564139169) (lf 14564139169)) (node (lf 11953940565911115702338) (lf 14630469672) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443547845) (lf 909801897895477256) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 107764085456946) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627507527822) (lf 1135030262339436640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717199) (lf 8855446060660679245876) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200723048) (lf 14093639762) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3490139) (lf 990893079265771576) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 10940022812) (lf 4630683653) (lf 4630683653)) (node (lf 8929061901273685835922) (lf 9298239956233342550032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136904298930391) (lf 117661435084876) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956054201) (lf 7748515291257270468616) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10134659219) (lf 837769597188259894) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 963856087936303132) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232406172) (lf 9298122896727891165262) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8658067569) (lf 8117315071340380995604) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550643867) (lf 927853684363739212) (lf 12550643867) (lf 12550643867)) (node (lf 118211393151111) (lf 1135043453861691432) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 107758515421196) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 14496235580) (lf 3440955) (lf 3440955))) (node (node (lf 15101075617) (lf 819734300642836496) (lf 15101075617) (lf 15101075617)) (node (lf 7584096273) (lf 963870381587464246) (lf 7584096273) (lf 7584096273)) (node (lf 16577880275) (lf 1004413779926663224) (lf 16577880275) (lf 16577880275)) (node (lf 3211625) (lf 9003056044246666379320) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355835527) (lf 1135014318951071772) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573461) (lf 7084360458003596869660) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139035) (lf 16107044948) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599003) (lf 15570108428) (lf 16980599003) (lf 16980599003))) (node (node (lf 12147925139) (lf 1135007172595253302) (lf 12147925139) (lf 12147925139)) (node (lf 68723570860061) (lf 9298275991627431346204) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942040) (lf 1135030259721961556) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952545) (lf 7305793440084505690132) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663780156267462668) (lf 981897981551394894) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 120410282221707) (lf 837768492375031860) (lf 120410282221707) (lf 120410282221707)) (node (lf 1958123) (lf 122605479100436) (lf 1958123) (lf 1958123)) (node (lf 3211591) (lf 120960372670546) (lf 3211591) (lf 3211591))) (node (node (lf 1035923583015338118) (lf 9297969740255699828752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972369477) (lf 131953878499386) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664576181) (lf 1004413780866187334) (lf 139104664576181) (lf 139104664576181)) (node (lf 3391869) (lf 8117459212916736180292) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13624270987) (lf 123156241842216) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 8264979100320919928860) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 138554572243056) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 134148203708428) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 1080971125435793466) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 918836583665713192) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990891) (lf 105013293342740) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 9003001981259928535060) (lf 3293453) (lf 3293453))) (node (node (lf 188431) (lf 138551552344148) (lf 188431) (lf 188431)) (node (lf 5167947789) (lf 131953475846196) (lf 5167947789) (lf 5167947789)) (node (lf 2072781) (lf 12819251250) (lf 2072781) (lf 2072781)) (node (lf 3342675) (lf 972868784883204134) (lf 3342675) (lf 3342675))) (node (node (lf 11142328850567594852366) (lf 113259361976336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 112163071557696) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 1004423677276291154) (lf 16712130775) (lf 16712130775)) (node (lf 107212047712272) (lf 9003056050843736145988) (lf 107212047712272) (lf 107212047712272))))) (node (node (node (node (lf 1335431) (lf 1080971122617221136) (lf 1335431) (lf 1335431)) (node (lf 102816619602099) (lf 9298086833846011674640) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571222) (lf 1080969471202066496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554745) (lf 101164197019656) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (node (lf 66524816023593) (lf 136349911810076) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766861) (lf 8855446073854818779212) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105535) (lf 9932603412) (lf 2105535) (lf 2105535))) (node (node (lf 972878685320429716) (lf 1335380) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 97926681115943859833552900) (lf 16912449576) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 990866691188293640) (lf 7986798631) (lf 7986798631)) (node (lf 3522863) (lf 134152364916786) (lf 3522863) (lf 3522863))) (node (node (lf 4362346513) (lf 1135039060579942512) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998050958) (lf 864791189650931766) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17248952553) (lf 14967046232) (lf 17248952553) (lf 17248952553)) (node (lf 3318163) (lf 7748515317645549535288) (lf 3318163) (lf 3318163)))) (node (node (node (lf 107762072748165) (lf 927848736091652124) (lf 107762072748165) (lf 107762072748165)) (node (lf 64325255864371) (lf 864776894657396764) (lf 64325255864371) (lf 64325255864371)) (node (lf 136354476007638) (lf 136353133035596) (lf 136354476007638) (lf 136354476007638)) (node (lf 9445854497302812229816) (lf 9002956938666584981512) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013723795) (lf 918834390481076278) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 1116978477548601372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 9150666037728258162766) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 7231952420594004721684) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627467) (lf 963882481382768716) (lf 12550627467) (lf 12550627467)) (node (lf 1035941177349128326) (lf 113261375242286) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282160193960349040680) (lf 115455096930316) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440961) (lf 111063828348996) (lf 3440961) (lf 3440961))) (node (node (lf 417827) (lf 79170474672144) (lf 417827) (lf 417827)) (node (lf 50033618231379) (lf 1135007169977679926) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 108858027065404) (lf 16309182643) (lf 16309182643)) (node (lf 3482023) (lf 1098986069003108412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 107214866432040) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098979476296319124) (lf 8264952078723155656732) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003407790235) (lf 123159664394326) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 882796790993436684) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147925125) (lf 918836589504331834) (lf 12147925125) (lf 12147925125)) (node (lf 68723570810909) (lf 864790088797028392) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564909216) (lf 8265123247394833252438) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162371) (lf 8117450179329202356244) (lf 3162371) (lf 3162371))) (node (node (lf 87971467575444) (lf 1080977173353726030) (lf 87971467575444) (lf 87971467575444)) (node (lf 8043708269824413548682) (lf 105565196386356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250187) (lf 909808494965243924) (lf 16846250187) (lf 16846250187)) (node (lf 3195211) (lf 134154915053656) (lf 3195211) (lf 3195211))) (node (node (lf 57728185999399) (lf 9150404794865009737744) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327672045651) (lf 8265060181606887161914) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 1099000917913403462) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3539325) (lf 8117477227315245695044) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9887797105876965343236) (lf 136350381572136) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135801968418983) (lf 105563585773596) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 8265069198701746569292) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 1044942872669356044) (lf 17249050845) (lf 17249050845))) (node (node (lf 14563860629) (lf 12886237248) (lf 14563860629) (lf 14563860629)) (node (lf 17248559289) (lf 1135009369000722472) (lf 17248559289) (lf 17248559289)) (node (lf 1990819) (lf 107764958093380) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 101166210285606) (lf 3326229) (lf 3326229))) (node (node (lf 1319055) (lf 1080981571400237142) (lf 1319055) (lf 1319055)) (node (lf 13758980293) (lf 8043699249423435006004) (lf 13758980293) (lf 13758980293)) (node (lf 7584210991) (lf 1564732) (lf 7584210991) (lf 7584210991)) (node (lf 3359063) (lf 9002893904764476096550) (lf 3359063) (lf 3359063))) (node (node (lf 16040452239) (lf 123154966773776) (lf 16040452239) (lf 16040452239)) (node (lf 102762974726248130400518164) (lf 119859653066816) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781975) (lf 990910671653404760) (lf 16577781975) (lf 16577781975)) (node (lf 878301992559493136) (lf 9003002008747719229510) (lf 878301992559493136) (lf 878301992559493136)))))) (node (node (node (node (node (lf 286725) (lf 10939924496) (lf 8117540285406610391122) (lf 286725)) (node (lf 1974447) (lf 918813494458548240) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215151126) (lf 918839882737614912) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077785) (lf 666607512983797768) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5301985295) (lf 927848737299611694) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 8265006121918684200988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555702301) (lf 981896874993287244) (lf 53332555702301) (lf 53332555702301)) (node (lf 1056863) (lf 1098989367538040844) (lf 1056863) (lf 1056863))) (node (node (lf 12416458901) (lf 927848738507571264) (lf 12416458901) (lf 12416458901)) (node (lf 614467) (lf 1080969471201902632) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 122604673400840) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 120957419880486) (lf 3440927) (lf 3440927))) (node (node (lf 1564827) (lf 1080983770423492698) (lf 1564827) (lf 1564827)) (node (lf 5302214727) (lf 8855364995867386429492) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 13289119814) (lf 16040943823) (lf 16040943823)) (node (lf 3178841) (lf 1098999263142838314) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335443) (lf 107212853018652) (lf 1335443) (lf 1335443)) (node (lf 102816619585683) (lf 1134986279256752144) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426882133) (lf 9150548936441364922432) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283609) (lf 134149546344456) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 87970662170760) (lf 963877534721294388) (lf 87970662170760) (lf 87970662170760)) (node (lf 136902151184567) (lf 8855355975473992138780) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103322218653) (lf 981897974504915022) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 118757188632596) (lf 2023663) (lf 2023663))) (node (node (lf 1946378259) (lf 15033983072) (lf 1946378259) (lf 1946378259)) (node (lf 1026932878448541828) (lf 117653516222504) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 1564684) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 118759604551736) (lf 3359031) (lf 3359031))) (node (node (lf 12953329821) (lf 7084252365015470014480) (lf 12953329821) (lf 12953329821)) (node (lf 5302231057) (lf 117659958689846) (lf 5302231057) (lf 5302231057)) (node (lf 7852679219) (lf 15570108511) (lf 7852679219) (lf 7852679219)) (node (lf 3514795) (lf 9002902921859335503928) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 981874339434151964) (lf 4764917767) (lf 4764917767)) (node (lf 64325524332597) (lf 981870486713860124) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357961242) (lf 123159127523406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615731) (lf 344076) (lf 8389615731) (lf 8389615731))) (node (node (lf 7748434236364146507923) (lf 981884785264377910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 8265123215508996046876) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827023) (lf 1080981565829988436) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 9002839851673342902292) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 1008918479804039244) (lf 33537050976269) (lf 33537050976269)) (node (lf 58829174317131) (lf 918829987132964910) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117024664621465828) (lf 122610311200780) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178821) (lf 134153572876356) (lf 3178821) (lf 3178821))) (node (node (lf 25841275035655) (lf 7084360451406527102992) (lf 25841275035655) (lf 25841275035655)) (node (lf 120410953375891) (lf 8855301948771138011194) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305913909) (lf 1004413780731969604) (lf 66528305913909) (lf 66528305913909)) (node (lf 3375481) (lf 990910671452045372) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9731907719) (lf 112161125400616) (lf 9731907719) (lf 9731907719)) (node (lf 65424633258023) (lf 7527091322972686172188) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 131956025983066) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619420) (lf 882806686598234124) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838921751) (lf 107214866645050) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 864791188308672552) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 9150666042126304673878) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 7969939277134040809492) (lf 3293443) (lf 3293443))) (node (node (lf 120957017759892) (lf 119859854393428) (lf 120957017759892) (lf 120957017759892)) (node (lf 5167996997) (lf 9298023803242437673012) (lf 5167996997) (lf 5167996997)) (node (lf 16980517093) (lf 990873288258060308) (lf 16980517093) (lf 16980517093)) (node (lf 3178833) (lf 1044926379994726438) (lf 3178833) (lf 3178833))) (node (node (lf 58827831894059) (lf 105562780467216) (lf 58827831894059) (lf 58827831894059)) (node (lf 51133264076869) (lf 1116994970223018042) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135043461982748852) (lf 990902975072010314) (lf 1135043461982748852) (lf 1135043461982748852)) (node (lf 3539327) (lf 8560235113882099269700) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1106053) (lf 107212048072720) (lf 8560280160873489334360) (lf 1106053)) (node (lf 1974417) (lf 9298077826646756917264) (lf 1974417) (lf 1974417)) (node (lf 135804250415303) (lf 927847081992372288) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943288) (lf 990866690986311688) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892722831) (lf 1008913530592428078) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136309) (lf 112160655638556) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556701) (lf 1135019264605585484) (lf 68725718556701) (lf 68725718556701)) (node (lf 974943) (lf 990910671452045324) (lf 974943) (lf 974943))) (node (node (lf 14564139157) (lf 1080969474624847936) (lf 14564139157) (lf 14564139157)) (node (lf 1663171) (lf 13825065000) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 14966390792) (lf 15638241477) (lf 15638241477)) (node (lf 3424553) (lf 14496235562) (lf 3424553) (lf 3424553))) (node (node (lf 1826967) (lf 1080987068958376032) (lf 1826967) (lf 1826967)) (node (lf 100949364644899552838074382) (lf 1135006070466052148) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040714415) (lf 13556768842) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 909828284765143096) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 878301993364799516) (lf 4630585349) (lf 4630585349)) (node (lf 8929061901273753084066) (lf 9150593946049359642640) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1549304248486510676) (lf 9298276011418640646208) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 136905641107641) (lf 9002839845076273135624) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5570224147) (lf 1080962877555081268) (lf 5570224147) (lf 5570224147)) (node (lf 16711688377) (lf 7896134290838605381660) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520860) (lf 1135020364117213262) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958079) (lf 7231871355800711905300) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 16644595832) (lf 6107389979) (lf 6107389979)) (node (lf 12027736546106338197510) (lf 138546787287080) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 105015708942348) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 13153894460) (lf 3522871) (lf 3522871))) (node (node (lf 1843361) (lf 8855139796094808195088) (lf 1843361) (lf 1843361)) (node (lf 7584096333) (lf 138550679928886) (lf 7584096333) (lf 7584096333)) (node (lf 16846332147) (lf 16376389748) (lf 16846332147) (lf 16846332147)) (node (lf 3309923) (lf 9002956965054864048184) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208302727) (lf 1080953531236483100) (lf 11208302727) (lf 11208302727)) (node (lf 11363716799950966136852) (lf 95667980976156) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510733439131) (lf 14362001492) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 13288128524) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981059645083369476) (lf 1080963977066709046) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723839311931) (lf 9150593952646429409308) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474265) (lf 1135026961187029076) (lf 141302345474265) (lf 141302345474265)) (node (lf 17249018097) (lf 990873288056471572) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127537679366701088780) (lf 1135019269370642508) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291233317385788735498) (lf 819754093865517108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880548) (lf 1004393986301149204) (lf 136355549880548) (lf 136355549880548)) (node (lf 3293509) (lf 120959835799626) (lf 3293509) (lf 3293509))) (node (node (lf 127005875364007) (lf 810727103401459728) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089990970752647314) (lf 113262180548666) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676543674628493180980) (lf 990899676537126980) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3187075) (lf 1098999263142838332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2885787659) (lf 117658683621416) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407757334) (lf 7084387479601361141788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 136354475212896) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675216444) (lf 107756703416332) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1761431) (lf 1008908582051905594) (lf 1761431) (lf 1761431)) (node (lf 1581121) (lf 1116992771199516712) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 9298240000213807661152) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 8560262109091584475156) (lf 3293449) (lf 3293449))) (node (node (lf 221207) (lf 131954482479188) (lf 221207) (lf 221207)) (node (lf 42336231399437) (lf 117659824472116) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974477) (lf 14966636582) (lf 1974477) (lf 1974477)) (node (lf 3195219) (lf 8560118003799113007142) (lf 3195219) (lf 3195219))) (node (node (lf 25841409253391) (lf 9150449830861283524624) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972254741) (lf 9298167921729048674362) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 972892974609006674) (lf 7986667575) (lf 7986667575)) (node (lf 734172510832263184) (lf 9002983993249698086980) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 1597573) (lf 1008895936393117712) (lf 1597573) (lf 1597573)) (node (lf 32439284441139) (lf 8265069165716397735952) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211661586583) (lf 963875879145603136) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955257345633878072) (lf 8117233999950018412552) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892706439) (lf 837768497676632116) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542185) (lf 119857237147676) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709890977997) (lf 9298122895628379537484) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105591) (lf 9932455956) (lf 2105591) (lf 2105591))) (node (node (lf 14564139145) (lf 13691805772) (lf 14564139145) (lf 14564139145)) (node (lf 11953868503918561476612) (lf 15033172008) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986815079) (lf 1004413776705437704) (lf 7986815079) (lf 7986815079)) (node (lf 3359023) (lf 118759201898546) (lf 3359023) (lf 3359023))) (node (node (lf 2214830097) (lf 1135030264486920288) (lf 2214830097) (lf 2214830097)) (node (lf 131405532684431) (lf 9298167918430513791028) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194345) (lf 14966997074) (lf 16175194345) (lf 16175194345)) (node (lf 3539291) (lf 1044936275599523896) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 810733698323644444) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 119860458373196) (lf 15101272279) (lf 15101272279)) (node (lf 136904835801273) (lf 8117450172732132589576) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403094675) (lf 864791194952532022) (lf 10403094675) (lf 10403094675)) (node (lf 67624059232299) (lf 981870486714220572) (lf 67624059232299) (lf 67624059232299)) (node (lf 1826911) (lf 8855446074954330406990) (lf 1826911) (lf 1826911)) (node (lf 8658067553) (lf 9002758786880050085908) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698127515) (lf 927853686511222860) (lf 14698127515) (lf 14698127515)) (node (lf 127007486173319) (lf 98967723868206) (lf 127007486173319) (lf 127007486173319)) (node (lf 62129454243881) (lf 108858027065356) (lf 62129454243881) (lf 62129454243881)) (node (lf 3350935) (lf 14764703804) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 864770297587630096) (lf 1335331) (lf 1335331)) (node (lf 1513271053890732108) (lf 981884780365381686) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 16577880243) (lf 945860937456959544) (lf 16577880243) (lf 16577880243)) (node (lf 3309929) (lf 909834881834975292) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208417415) (lf 98966985670696) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025301) (lf 98966515908636) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407855819) (lf 16643981396) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 16375513100) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516339626131) (lf 864793393975787578) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738221977629) (lf 11677319208) (lf 35738221977629) (lf 35738221977629)) (node (lf 1013431976714764448) (lf 1117024657037197396) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248952513) (lf 7453367392674450538516) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736230924) (lf 1008919577168183374) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129207314800843) (lf 8264979113515059462196) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056427) (lf 882786897200971796) (lf 2056427) (lf 2056427)) (node (lf 3227975) (lf 134154512400466) (lf 3227975) (lf 3227975))) (node (node (lf 1035927981061849222) (lf 7084369458605781860368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 64327403610195) (lf 136351925076026) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028069) (lf 1004421477447696454) (lf 139104933028069) (lf 139104933028069)) (node (lf 3416479) (lf 9002902928456405270596) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624369291) (lf 123158389325864) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669479) (lf 8855274910680699322396) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 138555109113976) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599005) (lf 909834881834975244) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429905047) (lf 1116994973108994106) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 102260219002920) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925315) (lf 1826879) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 9003056024455457079316) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614215221262) (lf 981902379597906006) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 6241755149) (lf 136351522422836) (lf 6241755149) (lf 6241755149)) (node (lf 1135039063198040268) (lf 14966734898) (lf 1135039063198040268) (lf 1135039063198040268)) (node (lf 3375445) (lf 990883183661121574) (lf 3375445) (lf 3375445))) (node (node (lf 11142328850567594819598) (lf 9664364560) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 113262583201856) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 1044950569250971730) (lf 16712130743) (lf 16712130743)) (node (lf 810737552788455440) (lf 7748542346939895201862) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 1597575) (lf 1116982327450206224) (lf 1597575) (lf 1597575)) (node (lf 100617462112403) (lf 963849490866536464) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061472918) (lf 1116998268757901376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456473) (lf 9127297032) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1140973581) (lf 918833290969448500) (lf 1140973581) (lf 1140973581)) (node (lf 106115288719541) (lf 138548935098396) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510733389981) (lf 9150593979034708475980) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056439) (lf 107762072190996) (lf 2056439) (lf 2056439))) (node (node (lf 972878684649324680) (lf 1597524) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125358017388738) (lf 112155823800360) (lf 125358017388738) (lf 125358017388738)) (node (lf 6912794663) (lf 1004423672310235144) (lf 6912794663) (lf 6912794663)) (node (lf 3227955) (lf 12348522552) (lf 3227955) (lf 3227955))) (node (node (lf 6509830161) (lf 1135043456478969976) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998018190) (lf 9150449851752004452406) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974505) (lf 14765514844) (lf 1974505) (lf 1974505)) (node (lf 3375457) (lf 7969876246530466807864) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1105927) (lf 89620667334684) (lf 1105927) (lf 1105927)) (node (lf 33538661834773) (lf 10469310492) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 138552156323916) (lf 1794139) (lf 1794139)) (node (lf 9187586568371679461560) (lf 8560280116893024223240) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14161207443) (lf 918841538581725238) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 1134992876326518812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 9298239990318203011150) (lf 778319) (lf 778319)) (node (lf 8658034753) (lf 7748461254658811691028) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 963882483530252364) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575395639430) (lf 11677630510) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196222757368004648) (lf 122609640030220) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473729) (lf 115461874925636) (lf 3473729) (lf 3473729))) (node (node (lf 1368227) (lf 1116971880478474256) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222141603906) (lf 8043744286519220420662) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 115455096930364) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539313) (lf 990902974870536252) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1122313) (lf 105564055535656) (lf 1122313) (lf 1122313)) (node (lf 1098979476296319124) (lf 8855247889082935050268) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675210) (lf 131955757547606) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 909818389160312844) (lf 16846250171) (lf 16846250171))) (node (node (lf 99516339626117) (lf 918841538850160698) (lf 99516339626117) (lf 99516339626117)) (node (lf 532543) (lf 12080021544) (lf 532543) (lf 532543)) (node (lf 876647) (lf 9150566962934502342742) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 8560172037099036901396) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 1117005970372755534) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8634004080183119200394) (lf 7527136372163099492404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980517099) (lf 1004413777510744084) (lf 16980517099) (lf 16980517099)) (node (lf 3244363) (lf 127558113624156) (lf 3244363) (lf 3244363))) (node (node (lf 57727112241161) (lf 7084387473004291375120) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995624981) (lf 8855355991966666555450) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298276040563618513076) (lf 945866978798223434) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3359103) (lf 8560199085085080240196) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9887797112474035109892) (lf 138549404860456) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7010591510958326464662) (lf 7527136358968959959068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767885) (lf 8855365009061525962828) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980549853) (lf 1098986069003108364) (lf 16980549853) (lf 16980549853))) (node (node (lf 12416376969) (lf 13087801408) (lf 12416376969) (lf 12416376969)) (node (lf 1153027620231119008) (lf 12885426216) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1597603) (lf 115461539487826) (lf 1597603) (lf 1597603)) (node (lf 3391773) (lf 11140562982) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 1135024764781297750) (lf 1564833) (lf 1564833)) (node (lf 14832738507) (lf 8265060178308352278580) (lf 14832738507) (lf 14832738507)) (node (lf 7449731119) (lf 1826876) (lf 7449731119) (lf 7449731119)) (node (lf 3408215) (lf 9002956955159259398182) (lf 3408215) (lf 3408215))) (node (node (lf 131403384938639) (lf 131951059927056) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 123158187999296) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1004423677678944344) (lf 16577781943) (lf 16577781943)) (node (lf 837759150552727568) (lf 8117513259410799607882) (lf 837759150552727568) (lf 837759150552727568)))))) (node (node (node (node (node (lf 90119) (lf 13087408144) (lf 9002984000946279481426) (lf 90119)) (node (lf 16174669969) (lf 8265060158517142978576) (lf 16174669969) (lf 16174669969)) (node (lf 103367511432038939215052822) (lf 8265060184905422045248) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077753) (lf 9126903816) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956875) (lf 107214061338670) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 8855301932278463594524) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 1008918473160163404) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 972892974139195404) (lf 1007735) (lf 1007735))) (node (node (lf 14563942549) (lf 105564055699520) (lf 14563942549) (lf 14563942549)) (node (lf 680003) (lf 1116998268757737512) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 666607518017028104) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 127554489745446) (lf 3490079) (lf 3490079))) (node (node (lf 1826971) (lf 1135026963804553306) (lf 1826971) (lf 1826971)) (node (lf 7449731147) (lf 981883680853753908) (lf 7449731147) (lf 7449731147)) (node (lf 16040943791) (lf 13288333382) (lf 16040943791) (lf 16040943791)) (node (lf 3211609) (lf 8560118010396182773810) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597587) (lf 878297595318222876) (lf 1597587) (lf 1597587)) (node (lf 133603213631667) (lf 9150548910053085855760) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769431) (lf 9298122889031309770816) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283577) (lf 6789149491433807593480) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1204243) (lf 981883685752750132) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 9150503880653881835548) (lf 16711622839) (lf 16711622839)) (node (lf 139103053652125) (lf 1008919572671791182) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023647) (lf 120956211920916) (lf 2023647) (lf 2023647))) (node (node (lf 1946378251) (lf 16107462768) (lf 1946378251) (lf 1946378251)) (node (lf 1630279) (lf 123151745450024) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 778252) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 120958627840056) (lf 3424567) (lf 3424567))) (node (node (lf 15100813469) (lf 85771570872336) (lf 15100813469) (lf 15100813469)) (node (lf 7584096335) (lf 123157516910646) (lf 7584096335) (lf 7584096335)) (node (lf 7986896947) (lf 15571083368) (lf 7986896947) (lf 7986896947)) (node (lf 3539297) (lf 8117477220718175928376) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4765048839) (lf 981891931620196380) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 1008892084880736284) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357895706) (lf 131955220676686) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615723) (lf 12348489740) (lf 8389615723) (lf 8389615723))) (node (node (lf 1220629) (lf 981891933365026870) (lf 1220629) (lf 1220629)) (node (lf 137451705688218) (lf 8855419025868775440412) (lf 137451705688218) (lf 137451705688218)) (node (lf 1843297) (lf 1135024762163740756) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 882786895388966932) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 1080976071694614604) (lf 51129237020685) (lf 51129237020685)) (node (lf 99739700883462732043010058) (lf 1008901980485746734) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957033582820) (lf 127550328922124) (lf 131957033582820) (lf 131957033582820)) (node (lf 3195205) (lf 118760544075846) (lf 3195205) (lf 3195205))) (node (node (lf 56628003282983) (lf 98965710602256) (lf 56628003282983) (lf 56628003282983)) (node (lf 1089990970954113218) (lf 9150449853951027707962) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329300533) (lf 945863680263340100) (lf 68727329300533) (lf 68727329300533)) (node (lf 3424633) (lf 1044953867785797692) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9731907717) (lf 113260637044776) (lf 9731907717) (lf 9731907717)) (node (lf 93694038668630720082395158) (lf 819740899725983772) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 136354072559706) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619388) (lf 909828284765110284) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1237139) (lf 963877535123947578) (lf 1237139) (lf 1237139)) (node (lf 1564859) (lf 12214255656) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 9298239994716249522262) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 8117513229723985657876) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 123156241842260) (lf 270363) (lf 270363)) (node (lf 6241755211) (lf 112162266251316) (lf 6241755211) (lf 6241755211)) (node (lf 1974501) (lf 1004423673115541524) (lf 1974501) (lf 1974501)) (node (lf 3211601) (lf 801731997163995174) (lf 3211601) (lf 3211601))) (node (node (lf 10994736874783047434250) (lf 7600923328666862616592) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672078421) (lf 1135009369000935482) (lf 64327672078421) (lf 64327672078421)) (node (lf 2023543) (lf 1004423676739420234) (lf 2023543) (lf 2023543)) (node (lf 10939293736) (lf 9002956971651933814852) (lf 10939293736) (lf 10939293736))))) (node (node (node (node (lf 1138821) (lf 963877532305375248) (lf 9003002018643323879512) (lf 1138821)) (node (lf 16174817425) (lf 927820693713305616) (lf 16174817425) (lf 16174817425)) (node (lf 119311441649815) (lf 7896134310629814681664) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950812216) (lf 666607515668217864) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11745222795) (lf 1080971124630487086) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558569) (lf 113260167282716) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718491165) (lf 8043744298613848326220) (lf 68725718491165) (lf 68725718491165)) (node (lf 909407) (lf 1098997064119549964) (lf 909407) (lf 909407))) (node (node (lf 12416458889) (lf 1080971125838446656) (lf 12416458889) (lf 12416458889)) (node (lf 1728707) (lf 688168) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 74773166522376) (lf 2007269) (lf 2007269)) (node (lf 3244331) (lf 101167015591986) (lf 3244331) (lf 3244331))) (node (node (lf 1564815) (lf 1117015863829921888) (lf 1564815) (lf 1564815)) (node (lf 131405532717255) (lf 8265123228703135580212) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 14966931530) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391835) (lf 945857082320977976) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 837759151358033948) (lf 1409392645) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 9298167898639304491024) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549304248956297302) (lf 113263388508236) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956185305) (lf 990866690986704904) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5570256915) (lf 1135006073083625524) (lf 5570256915) (lf 5570256915)) (node (lf 1116998273120780468) (lf 8855364982673246896156) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9298167940976811278492) (lf 8265105228598277226574) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445859000902036996286) (lf 7748380189865518874644) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 16912769148) (lf 10537361555) (lf 10537361555)) (node (lf 12027736550504384708614) (lf 1008923970718318632) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 122607894986764) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 13288128572) (lf 3359035) (lf 3359035))) (node (node (lf 12953329809) (lf 9297861653864642740240) (lf 12953329809) (lf 12953329809)) (node (lf 6510190609) (lf 918834385179476022) (lf 6510190609) (lf 6510190609)) (node (lf 16443662547) (lf 122610042732586) (lf 16443662547) (lf 16443662547)) (node (lf 3342691) (lf 9002983986652628320312) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355786375) (lf 1080971123422527516) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740181) (lf 783712102706954268) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139083) (lf 14630469716) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 13556596748) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980840616371454885892) (lf 1080971125167358006) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064504349) (lf 9298167905236374257692) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890961569) (lf 1080987063388209236) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249018081) (lf 1044916484390223892) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280084) (lf 113262784577614) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 120410416455883) (lf 7084387492795500675124) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 122605478952980) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 134153975529546) (lf 3342661) (lf 3342661))) (node (node (lf 819750800901554310) (lf 8264952072126085890064) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8929206034056095482002) (lf 12482936890) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 1044942872669577284) (lf 139104933028083) (lf 139104933028083)) (node (lf 3219847) (lf 1099005860212703292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033271307) (lf 119857706909736) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957927) (lf 102265050841116) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 138553498501216) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025498824769596) (lf 120952453562380) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12282159251) (lf 1008913531397734458) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 864793387331960872) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 105012488036360) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 9002983966861419020308) (lf 3326217) (lf 3326217))) (node (node (lf 221199) (lf 136352529055828) (lf 221199) (lf 221199)) (node (lf 51132458688525) (lf 119858847760436) (lf 51132458688525) (lf 51132458688525)) (node (lf 2072805) (lf 1564714) (lf 2072805) (lf 2072805)) (node (lf 3227987) (lf 882796790993616934) (lf 3227987) (lf 3227987))) (node (node (lf 61026049810471) (lf 9298023783451228373008) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610133) (lf 9298239979323086733370) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130803) (lf 1004421478253002834) (lf 16712130803) (lf 16712130803)) (node (lf 878287698908119056) (lf 8560280149878373056580) (lf 878287698908119056) (lf 878287698908119056))))) (node (node (node (node (lf 1138823) (lf 1008913528579162128) (lf 1138823) (lf 1138823)) (node (lf 30240126951443) (lf 8855364976076177129488) (lf 30240126951443) (lf 30240126951443)) (node (lf 9076798002144061571270) (lf 981890277923520576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554793) (lf 9002677715489687502856) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892968591) (lf 864790095440904244) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023605) (lf 123155772080156) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218715) (lf 8265123241897275113548) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105583) (lf 97866467393556) (lf 2105583) (lf 2105583))) (node (node (lf 828750302433935496) (lf 13825761358) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11953940561512599404548) (lf 16107044904) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 1004418174752014344) (lf 7047274567) (lf 7047274567)) (node (lf 3440943) (lf 120958225186866) (lf 3440943) (lf 3440943))) (node (node (lf 4362346525) (lf 1117024662070427760) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998051014) (lf 9298239976024551850036) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974511) (lf 14497079384) (lf 1974511) (lf 1974511)) (node (lf 3244381) (lf 1098979471933276216) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13221568645) (lf 918823944650850332) (lf 13221568645) (lf 13221568645)) (node (lf 33538930286643) (lf 819740897712603164) (lf 33538930286643) (lf 33538930286643)) (node (lf 16711885015) (lf 123158993305676) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360920) (lf 8560172030501967134728) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013707411) (lf 12215148598) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 1008892084881096732) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 9150593980134220103758) (lf 794719) (lf 794719)) (node (lf 8658067521) (lf 882786895388819476) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 112161125466188) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575865442498) (lf 105564793733166) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129454227497) (lf 111057050353676) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375425) (lf 15570108476) (lf 3375425) (lf 3375425))) (node (node (lf 319523) (lf 9664004112) (lf 319523) (lf 319523)) (node (lf 1513262256589733904) (lf 1008906378532257846) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 16846315731) (lf 1044940129259290680) (lf 16846315731) (lf 16846315731)) (node (lf 3285391) (lf 972885277557686332) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 100066497314856) (lf 13355901063) (lf 13355901063)) (node (lf 101167217918100) (lf 7527082315773431414812) (lf 101167217918100) (lf 101167217918100)) (node (lf 120410684874907) (lf 16912449620) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 828753594659684364) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312389) (lf 12483584058) (lf 10537312389) (lf 10537312389)) (node (lf 68723839311925) (lf 95663149137960) (lf 68723839311925) (lf 68723839311925)) (node (lf 9445746397716005191840) (lf 1135039055815114836) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248821441) (lf 7748515297854340235284) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572230805) (lf 1008919579315667022) (lf 121506572230805) (lf 121506572230805)) (node (lf 120410416439435) (lf 8855274923874838855732) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925323) (lf 1004410478975811604) (lf 1925323) (lf 1925323)) (node (lf 3260743) (lf 120960775323736) (lf 3260743) (lf 3260743))) (node (node (lf 8486322024707295297670) (lf 100065222246416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933972369429) (lf 138550948364346) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028021) (lf 990900776048754758) (lf 139104933028021) (lf 139104933028021)) (node (lf 3441021) (lf 7748542345840383574084) (lf 3441021) (lf 3441021)))) (node (node (node (lf 111061010333835) (lf 131952334995496) (lf 111061010333835) (lf 111061010333835)) (node (lf 135802102669463) (lf 9150422815860589019164) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605901) (lf 927853679062138956) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050869) (lf 972885277557686284) (lf 17249050869) (lf 17249050869))) (node (node (lf 10134659209) (lf 1135009371618508858) (lf 10134659209) (lf 10134659209)) (node (lf 11806492703664705568800) (lf 1008908577555300392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925283) (lf 105015306608690) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 11140415526) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 1008923977362178134) (lf 1319067) (lf 1319067)) (node (lf 51132458639373) (lf 138550545711156) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 12819300408) (lf 1957999) (lf 1957999)) (node (lf 3424597) (lf 1044926379994873894) (lf 3424597) (lf 3424597))) (node (node (lf 11745419407) (lf 117657408552976) (lf 11745419407) (lf 11745419407)) (node (lf 64327135043605) (lf 12885590080) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 1098993765584617535) (lf 16577880279) (lf 16577880279)) (node (lf 878300893047848976) (lf 8117513257211776352326) (lf 878300893047848976) (lf 878300893047848976))))) (node (node (node (node (lf 1204363) (lf 1134996725959720976) (lf 1204363) (lf 1204363)) (node (lf 133602945179827) (lf 981863889644453904) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 1135012667535818816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 118756383326216) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140957193) (lf 918841538447507508) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 918820091528314908) (lf 12416639157) (lf 12416639157)) (node (lf 139103053766813) (lf 9298167931624653324364) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 108861583835156) (lf 2056431) (lf 2056431))) (node (node (lf 972878685320429704) (lf 14362894422) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 112163408068740) (lf 1008918473160097832) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040927463) (lf 1099000913752653832) (lf 16040927463) (lf 16040927463)) (node (lf 3277107) (lf 107764488110136) (lf 3277107) (lf 3277107))) (node (node (lf 6510092321) (lf 1135043458626453624) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092016033906830) (lf 9298023804341949300790) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105585) (lf 14764728412) (lf 2105585) (lf 2105585)) (node (lf 3408225) (lf 8117450199120411656248) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617319431) (lf 107212853379100) (lf 2617319431) (lf 2617319431)) (node (lf 64325524299827) (lf 918820090991149084) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 13825114190) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302006923448) (lf 828743699054886924) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12013756563) (lf 927848737836482614) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109979) (lf 8043744272225569259548) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 9298276019115222040654) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 7969822183543728963604) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 981896879892283468) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 123156980039726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 118753631862796) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506497) (lf 118760409858116) (lf 3506497) (lf 3506497))) (node (node (lf 1466531) (lf 783705505637187600) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 105565599039546) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 122610311200828) (lf 2007157) (lf 2007157)) (node (lf 3277173) (lf 1044946171204288572) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1188959098322862084) (lf 107215269134376) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 134152566751380) (lf 9297969746852769595420) (lf 134152566751380) (lf 134152566751380)) (node (lf 8191345281055680184474) (lf 136353804124246) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 972868784883023884) (lf 16846119099) (lf 16846119099))) (node (node (lf 810733704834072708) (lf 927843788759089210) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516155) (lf 918833285130780712) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 9298140915524447191126) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 9002893894868871446548) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084564) (lf 1135020368882270286) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8634058123378647646346) (lf 864790090139303988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974507) (lf 945837291984273428) (lf 1974507) (lf 1974507)) (node (lf 3260747) (lf 134155183489116) (lf 3260747) (lf 3260747))) (node (node (lf 57728185999369) (lf 102264245534736) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158341) (lf 9150503897146556252218) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863540) (lf 1004418179181199434) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3383707) (lf 9002920942854914785348) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1171471) (lf 11678277678) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 864776895999770652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057749) (lf 9150512914241415659596) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975708) (lf 945866977925742604) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14563860617) (lf 918839888039215168) (lf 14563860617) (lf 14563860617)) (node (lf 1597507) (lf 918839882200645672) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 120959097626716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 107763280150566) (lf 3490077) (lf 3490077))) (node (node (lf 1826977) (lf 1135024766928781398) (lf 1826977) (lf 1826977)) (node (lf 14832738501) (lf 8855355988668131672116) (lf 14832738501) (lf 14832738501)) (node (lf 16175194347) (lf 13154902084) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 9002983976757023670310) (lf 3424599) (lf 3424599))) (node (node (lf 1071961176664227982) (lf 136349106503696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587207) (lf 131954281152576) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 1044953867785855064) (lf 16577650871) (lf 16577650871)) (node (lf 878304191582781456) (lf 9002956974950468698186) (lf 878304191582781456) (lf 878304191582781456)))))))
set_option maxRecDepth 524288 in
private def p29265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xce21aec30d06b90d7e186835e879b0c3c1e644178986105a20cc4c30831135e25f84d6a1bf160c583446589821192230c4c108c1117e260845e88c713042315023861a408a26ac4bf09a9134e25f84d289b312fc26c50db8616437a863c2a721b542e618790b889fb13f486350478986411a82dc1bf20b541461749050a06b00e481a470d8f921c323c0c7a50f011c9e3e48726a1cf04cc0ad47c18b960c643a687c09d6b02a47be4eaf9d5e3ad2872c15b026a12a2871c52d0a4a18e23d9c5110f6543862ae856509fd07f635781fd0325437e02c852f067d024e049808f00510c661808318a1bb13bc00e81d2a1b70ba42fa80eb05013de625b86c30995280e1d68a029db33b641ea83ef07d63b5a772c2cb21b13b6677283e307be3b62772cee507ee3f821e5c30f07953abe86d8eaf07ee3de286dc3e307be3ab286cc4811d65435e0cb82cb0252053a86ac3e31fc53f961fb83e31fc9434e09e80870325434635d84bb219a0eec3c6878f0fbe1f543ce877d212a05a420250cf8a1215223d3c6bb0852120442d81990f4e053c380c7430e013ace0cf8eb2a19b04b432683bb0889432e0d481169e8319541614c0b98163cf474e83dd1e813dce2148425165d0c8e01b83229d63130c25f843a9cbf14942a44e2f9d623dcc0a28e5e9c2b3fac77683f3201915fe2c0857f09fd383617480eb04f9382e3d087c78f921f1a42dc4b7033212042654825904a217c43a885b05963aca702ce0b1c1a05240a58e049c1b38540a28e0c9c1f14942a24e0b9c1e382c0a38e2ea1933b7c7f683d71fcd426e7798ff107c2402a7bec3010066033484d8318879716ec1e54f7b8262056a75aceb51efa0f847bd4f759da23f0c1f08fba8797030c1e54aa79eea2b3423e8aa69eeb12042458c9c9d6712dc36184cb20d60bd2730ceb31cc205147ba50c789de00740ea42c585ce0b12862c1770302045a861c17f031a045a860d05f034206040af50bf81720f3285ed0b7217701340ea50b98982130c1e350b78a5a14a4357505f8342045a5f2cabb17ca0b2c60e4fd5861e02e41e54ea78caa0b12605cc0b1d460f647534c0b87e60f847a94bdf98162a9c1658bde8f5f1b1c82f42fd8d960bf229ec30f0795018e28b80410a7a018c376c7b50f361bb2374c0eb0505169e7ea83851fbd146e0de852503a1099617281ab05f9072628d85a704ca137c0e486e90f5d0b1e17382c6a16b0b9c32a82c6a16704cc0b050b18d62170c33450af8a0a14f2856c58b0b0e13fa216c3ff08590c56180831489b71b4c26d50ab8a0a0c62854c37506e60da47ed50a78d3a1a4c31f50a581da106a851c17703020462850c2e70b5a16c4161509f837201c40f4474d8f361d3284ec1770302047a84dc74f0df71cd437d509989d613b43304b9d8a5e2e7284bc0cb029d425621484ca873712fc046839aa1270b9436b81b305f9424636b84d8a11f1adc179508d86e6027c50350878dae421a845c61f0c621aba844c1ff00e6025c1ae41e780e2079a843c4bf0366136a842c1a921070234052412189fe173c2ba411d823a05e4090508181860f3a135c2e104d541fe016831700be1bac3a3506785ba419a83ec02d062d41ee1378b9c94070ecc1d38a028e2b1f7c38a507982fa063c05246fd8faa1bf283bc1ab20eb03b408f50658bd64192839c6510c9e13fa0e9c1bd03a52e760de8b9ca0e30b9417e506f8256111a836c57b038607d281dc4c5012e40ea835c73f0f471e943d1506985c20a3c833c19f05ed419617081c30af607d40b9826ca0c703ac0d582a3023d4186326812d0575417e2bf86aea0bb1304173865f0d5d0c8601c8320a0b716ec061822e82cb16ac27f85f10bc1058e0b1817702c9416628e8047065d1bae3e786eaa0af010403146418caa1aba31ec6410d2a18f282ac0050e89414e0d0811aa0a317fc07a8280a09f005c0078068a09b040c07b8192a097141c01983f70635166e2cd85950d5d41262dc865f0461411e2ff80f508351be60cc817509961c0c3ef879c8c471edc37c46178c2e188c35750458c261c943ef87c4a087194c2305041897e136a317c61d0c5e1aba81fc10501f2064a059c0b50166064a81dc58d073540be262858d073d0c7e184831e8eb306fc129902e8ea303ac14f81168e1713141cd46e98dd21c2a36ec7cd0eb10c961848324800b1b743a84003800a000c11f903aa06b0c2481a503d8ea61d6a3b8c0ed03251b8e37187708f670dfc19246e18dc21eca81dc2b30b4a086238fc6e30e3d1d4e3708752a0730c2419150378dce1c4a81ac51306491d8605b80de8dcf1b9c3b0471d8e3a1c3e3e1870e81e303c40778028a06703a40738028a063194c09a8460973b01640ea4b0789820d3c1cd4aed8e5e1f7c3e842f585ba0bd22f2c24f016e08ba2efc5e509ca177a572cae5052e0a2414a8aec95cb2b945ce828b160d2b96146829915c940be05b85b1045d40b60bc818102c13e9e8168f9f06da3e9a816c36f06ee3e62815c1a101d6047a811c131026a0d7a810c17b0306058211dd021204608ec79c50298d361a4c1635021a042091411b8f1aa04f25041dd893ca04b1a6c3498133058908ee11d8f10a0473c74810cf2b047e3c3a80fcc37076627c280ecc6b075e27f280dc3ad0746311280cc05100aa064a80bc3d307ca3b9a80ac19f05e5) (ReplayFast.packedGroup 6 0x11dc89c4ceb85ce04cc0c94cb782660b1a518c9ff18e20eac6244a2d99560ea45114a19943233ac51883a91975286650c83b3075632da50cca2d074e28628cdc58d2333025c1ce517f81ca45fa8cbc3b318d9465611a918904750af615e87318e621ce2878c19f21e1464e3269118a263126c8984c9d87420ebc4f94a0b993a28b451883ad141532860998ea6993b32741d783b31941327667583b11939276e14489da8a9b04ac23a90968a97152c270854c8e5703942f681750e5609aa8c6d18d027208aa8c8c50f0bb9463682d918d0459463e324866aa31b16e4230518b8d3a41241405061842a41828c4c0b70455461e07a841ca30b03b420e51838996423c3345181861e0c3422f517f8bda09aa8bec34f22ed45ee2e480cb1de5405607285ed202945e609c8192a2ef1a4c34b846322eb060c3855173a23605428b8c12b088945be0c184628dc31b843a3516d834e44fa8b5c035009600a28b4cfc91d960fdc7db5167806e0c7a880c65322014596075811aa2c704d424c8160a2c3138c27985e0a2bf142c2f0515d894213628adc735088d45660d384a3227d455e0d08160a2ab0a8c849515385ea45460a8914f8dfe1cfa87fc6c921fd434e36490d2a29b068c0338029025e03440ad514b81da107a8a0c129228145260978131005145061699140a28f16bc7ea5145826642d28a1c5f70d5d1c1e2da86ae8dcf1b9c383510d85b24432890c2d32241450632582bca27f1b4c26c513d8a2640e23b8c4c30ee144ee35b913985ea44de33591358f7e1ce288bc0d7222d44ce21a9074a263194c897c135220144b636484a121d944ae0c48116a25319341a18446a24f197c23251258ace13fa891c5ed01ca101a890c64b090e1ad43cf87bf0cd5447e0758280a23b1acc247812b0c920d0c3359103088d446e38087daa23304b4223511781a200a288ac17b03120462889c525222301340e9510f8a220c72886c6b705e9442e297833ca213060c0525107835a1352882c649088d440e39a87d8a2030d3c23150ff894243f60d684d8a1f7069c25184d8a1f31a9420e50f7832e43d636082f4a1e7126426c50d3894a434a878c6c305e943be28585488f7b1d043de50ed83621362869c1a709b143460258068a19b04ac32490c98776111285ec57d03e942ae29290ba8dc71b8c3a550958c921112848c189023d423e3df879ea11306b4820507f834e410283ec7a90f39012e024804b032541be29190698a121512832c0c7022d40560ba87aa9c1f160c1ce47c18a0e1f023f2c5091c1d1e4e32487928fc7030c2dd82308fc3003400c80de83fb0bac0fe41218a1e048237cc4b70df11ba62f490d083930ba437441b7836e07223efc1bd21791f76180907e8fab0c3484447d3852641923e7ced921911f3635d90948f93130486947c3897243323d7c02d2155194632887ae85870bac16147bb897e42423d2c2dd211d1e6e180907c83cf15440f34793897241ba1a6c6c320d10bde16e82f683e70b8c0f941e9837207a2194c30506990c0e1818328865f0c0c197426d85c209b20fac2e303e90d26182834884d30b84134426785c2099a0f8c2e303e108660dd82188e870b7480a42f385ba0bca178c2dd05e10bbe16e82ee862f0c0418b431386020c4a18dc30106350efe18383be86570c0c195432d86060cb21dec30707790f0618383c0888712e422144478972111a382c7430e091d063a187408e5b1d0c396471b8e861c6a0bac7a502e91bfe3d286fe8ec71e943b147358f4a1e4a37bc7a50ded1bd639a86f48ddf1cd437747218e6a1c82005c79b00151bce3cd86f28f731eec3dc47198f761c623bbc7c90eed1c8e3e487228eff1f243bf47bf8faa1f4a3c7c7d50f1d1cc63ea87308f531f7c3d446e58fbe1b923c6c7df0f191dee3ef877a8e5f1f7c39747258fbe1c923dbc7b70f7d1e663db87988f171edc3c547978f861e5a3b4c7c30ed11d763e1875c8f0f1f3c3c347678f9e1d9a384c7cd0e111b6e3e686da8ed71f343b546918fca1a423d6c7e10d211eae3f186908f531f7434844df8f56137a384c7a909bd1c1e3d684de82eb1c1c0ba47058e1205d2381c70502e91b96381817480171b9400546df8dbe002a36dc6db00150aee16f82ba857b0b7c15e444589721112201c4bb0805101625d8404880f12ec203438d897a0e321a3c305068d0d2e182834a899712dc265501787da405a3d9c3090f653de60cf8f789e830b9c7a0432386120c8a821c4c12085136e25f84da85fb0b9417e50bb837a42ea852c4c321493a9e1738ea6a17f0c3c85f50eb8552099283dc52f20f5419e3619066a13f154484f50818b764202825c301209541260df9048a0c30b7c830505986064162190c309064140c624f903083ff0bac0ff439f898a0e7a22ec4c108b90c76184831c86c30c341b0435b861a0d6a1acc30d06b117960df85e4873313141cc4397898a0e5a1cec4c5073909fe174827e85070ba4141428585d20a121e3c30f078d43a617382c285830b9c16041d5837a07520e8c1bd03a1075e0de81d6845706fc115422f837e08ba1e7c30f079d0f2618783c8839f06f40e7433d86160cf220fc4c3083d1076261841c8837130c20d427d85d209f2140c2e9050108ce0df8232845b06fc1164231837e08c219fc30b067d0cee185833a866f0c2c19b43398616)) (q (ReplayFast.packedGroup 6 0x34526a9d0b902fe061c6b38d5d02ba358421f836f2506052c6a95283897e130455a8ac5154211fc2b98ac8a50316c405b8253046149fe1be9250a4fb12fc0bf8187098240d492a527b813e288228ec4c91985011e023851d065949e62d483be9427130c26084c514220eec5095277a4e6029293ac51323d949ce26184c5249949c60bf81870982031c0a3815d087e0f7455a526f86da0c6a936c10d0c723ac2935c7b300220f22934c51123d946a68d4874ea4cf12fc2608abd199a11bc66946238c461d2c18a526586f24982931c09f135146ae8d58c6ca4c31304262835b06b2003c2718324a4bf130c2609080a4bb16c42f147878f0e1d1a92dc03f0fb9496636082f0a4af44d433452538986130492950b98b5e42e292ac15b0955494e05c83c8a1030c3c840525189821314927c55706b149360278338a4971ad433751b58d9212948da5249957a491e2368ab4a48b197c09f82c6a2731adc3249138a21701648854e0b896e11fc2e087cd1c16183a7e5cfcb151d490e366863e8c831b1c320453b8dc214ea884c1772211490636790ec8b97140c2e5523f8a460cea91ec385141d48c61dc8467246148de302842aa46b194c22e523188ba10fc1b78c84860f10fc64240af8aae0d72035c307015e01ac36d5229822604040c9520d895204d425951f7826a11928f3c26f03a946a637d80cca2a703b420c50578bfe46a281ec01706b9364617987cb0c1d362e204839c9b0b065c8a94d6b8cfa2ee628785e28f971d043e547b585a62f0201ec03d1ad6478c83c82eb05ca1bb62b6821080c30184376853a8f6340f41a447af85d61d3617290790421146e2d7853c807b35ac28d803c8e0702a40558d73241a364201ed229007a153e6d185051afd00f6914803d1ad50e0e3938702868b13ac2ba40a784c2029c12c41bb8a1e176c2798574814f0b9c1748063816e08ca01ecd7f065e00f46a480631b3a0fcc0534063a3ce35fc03182e905d606ec6d4850f246d06ee01e8d491afe0cbc1fb80a785d20bac0e884ed014d00f68f38d7f065e018c6d1803d244e36141a28d9d070635dc0dd8da90c0e47dc0ef9230870735fc6d182551b5204346cb83eb0c0a31521a2d2271b0a0d141c18da907e20c643a587b70a9e35dc1278d731af6169433185cc8a9f0ba4172860723ee30741fec28f17710e0e1a292271b0a09541c18d770e9e1bbc8f18d0b03be415a01ec7b50e9a00f46ce8383868a0c5c1bb8d24868b00b4918403d9b461ed43a6923d1a921ec401e8da90377143c91f403da44e361428b8301007a1ebc918403d800a0c041ef83eb1b22365c9068d7303761694384803d0f3648d201ed2271b0a0ba4175803d03ae13b47ea90bf07fa112418183451b1500f62a7803d002e0cb41c1834506ba362a91fc2e905d648de33e92370bb548f6019831907c20fdc1f98d911b5236742d7923b8a1e19f42ed40a785ce0ba47be80a7015208cc6b940638c06489c6c28da3055635dc8f18d0b005a077c03152358216342a8f3c32f246a35cc6bd91e71add3ad61fb8eb4a3cf0b9c1598b50a28f13cc2ee432f9afe08d491a8d73247a35dc1978da90482479c6a4432f846a48d46b9923d1aee0cbc6a4823d1af50cbe28792271b0a478c6858041005a368c28b818b0d52043420e8d97247619f46ce83e506321d14002832f07fe451c6c8523d846e35ea91dc2e905d648dc2f151e785d20b948f3523985ce0ba417581cf003208cc91bc4ed03a148d617382e905d608b411584ed0032075a919c06d00f548c68f18d0aa45335ac17482eb245213840e8522f801a0c92916c551069148a69148d6aa45712f40428174a4530ba41758325001a073a64ecc9d188a0e944fd522785d20bac912c52f00b2075a28dc2e905d6146a911c039063d488601c87b2a43f453c0a743218a1a0c8290ec5170605486e2049219809e0cf21a5c0710aa20d2a90bc2cb05b22f9a90ac62b242716742a545cb8c0a0fbc2e552118b5e176a907c50d0639483617382e92417030c2dd8232a413155c2ba5207806e0c92902c71b0d21480e2d8822c96b30b2c5ac520180da01f28ffc67d0bbd29465298a51059a297a8fec09f138d47ee288837f063947e628b8041065d47de28b90aea3eb10247ea51e7a3ce0aba8f9c4ed219d47c62898322a3df14348f6c039207147ae2868322a3d316bc85f51e78d361aa48f2c639021a18da8f1c2e905d6478602681cea3bf0b5c3d251dd85be192c3d451db82f6060c0ad51d9a3b22d6c1668b50a3b30b4416b8bbea3af0b3407285ed042a0a2413587a523ab1c9439b51d3a3a6475462283ab13f547561d983a713e5474e4fe8c47075231aa8e8ca5516ee0b4c5a847078b721c1a8e7c64b0cd547360d680ed09ae1a5420e51cb8362136a8e4c18108c9471e0768118a38b068c0b051c3827e197c23051838d6a460a8e0c6cf0c7546fe0438089005146f6098812f2377019c0328028a2bb1b248ae51b98252192c15d47bb83661eea8dbc5fd050946d60d384d6a36706c4820426d8bda039413651b1890e05428d7c487165946b623d847519a546ae63883a718913f2e1d38a989d9f3f2c73881471d9d46a607a841ea34f17a430751a5825e056a05ec0c1017a064a8d1c483090a11ac56451a18906121423e8abc9c2b14e470a519f8552045a8cec6b70c92) (ReplayFast.packedGroup 6 0xb8c8364dc5891637128e6c435239946e616991b8a1e7069c879510d832e44328b1c1a722c5440624d9100a26706b4899512f893a44ba0f3c1b903cd1d0e36187429c1f023470750eb8d9643aa818c4c120614886910925511ee0b2c4285255859a0b64417522191aa24441698830a3cf141c18c51e58166037a8c3c5ff230d45e628586291cbd456e28f85210d5d436e2d882510bc1382e2148e0aa18717ac13550af893245b281ac13508c140660d384d49c0313bc27385429bfb015c19c4df98aa6142427f4df38a4e0cea6f7c0530325379e1d783b31871377e752823d1e29374e1f883f71de136fe85b901903a935860c381851abb1c1c1184d59898a02340c94d4d88de132a6a2c2c90596296a6a0c58509fd34f624a834f22fa34be26c817702f6118c34f870a9a3f16c42ed4d1d80ea11441af4d178d8a18da3e4c1a90f9246ec26091789a2b11dc324918f233a1f640b3915a999706948384a0fa066045a28ec199029d0dbe1208d74860305fc0c384c10a66283c68a90b9060235046f7807d018e332c0ae8dfd028e14741b792511bc50dbe21f836f15411476299807d1bfa49c41bd8de28603345485c851d0602332c6f94c79818e0daa180c5331a46345428e83ff06020dfc28e8da08603130c0bf8187098a49f481a830102ba347463c8d1f07422ab263cc4c3098a31e41c28d169a3f35140a28dbe9a3b12fc26184c1098a32446578cdb0686345e9288de68a3b348c68b83d107fe12fc261851c9a2f119c85c84bf02fe061c2998d3d00fa051c0638a1302ba358268ac53306d6360c5078d151a2e497c68e80ab1b2934765098505018e35b47be8235031a05fc68e4d179a46347c6c18a130a0a00cc18c87450ed635d405490b91a2d347e5078d9a9a3b357408d4d179b2a0ffc93c4d15818e3534507ca0f1a3e360a682c5b10bb9283e6ef8d0523e234bc5098d23032205fc0528a0f070a35646e98d38941f1314507809f1a5134168f885331a2a01f46824d15a17247c468b8d051a3a49f49308d149a3b0dfc1bd8d051a2b34749388d149ba7027c4dd4d2f9a3e374c6fc853300fa0c040868d2e9bf3347c509817f030e031c0ad81911b0635f469491f1028a343405292629ba7077c6c191f11a19347e68f8d571bbe1414509803301560c643a786fb1afa34a41218dd29bbf14cc1b54d1f8a6635e408683010066141450983190e9e1bec6ab8d6d1a3e02ac0198d291afa36cc6e9c145019d37263bd87c49a3f094468f4db39aea08f46be4d1f8d42061c2d8826f1a3d35c61c28c3e87130e243d54a2d86fe28b26b0c4c9156d35763508187009a09bc8f384ed1a3f0b1c1164a139426347c6c183f71b59347e68f8d57a172365268fca1307c2360a509c5110646348c26184c11aae49ac5098d1707c6332c68f4a13a4ca06440bf8d291b1e284c6ca4d579aae36841ee8d949ab30dec9304d57a17236841fa8dac9a9f056c2564a13814a284a6a6c18d02fe0462691c4c3098a3532665c37f24f91bd613782ae819b02ac1eb80cc8a2f031c86144318986131428b436b80fa34a2183c3d906d60c1a180cd2300fb01f4928837b1a960c046b886f524a20dec1b1927f1b4e360c18d874b0f163684686810b1b3613241f281090862182c6bc46f5a4a20dec1b18da719961bd43a7831b1b05332e04f925106c648ca384c47b090e3322370d0af0dc20c5a34cc74f0dea48ca023c385008d0dde9398d888637141418b407d86ee1a649108da7060201f42828d82860300c46c1407d86ee1a6418d874f1b4e1bd403e922124a60c0203ec4bf098219f466584ad06c6050c03e806f1b1d0c6e91092531b060c6c66583630e11332e25f84c10cfa12a2384c3171b050c6e18d8ccb1bbe0f7c6f5431b86e60c6a180c4c3098a360c6d68d951b1e35c418085050062168c1ef926f037215443a287090a2f146428b8d4d9ada436c6c44d098b62094c6b54ccb86da0c5a50fc19f0d860bdc8358f788d330ddc6d38d5d00de1a6450f8d570a0a00c41b683170e8a1b741c283490aa2353a516c4bf02fe061c2609254943f0da41c2837f098a30ba34cc3771ab21a646ab851106fe130c262922f06711a666ae8d591b4e0db428284c50986436c6a692731a12027c92d43779a960ddc6d08a2d143e332c34c86a724d9284e1c2809f1425332e92986990d4e130431b8d611b6610fc1e88cca9b6712fc6fc83e7099233426b0c4c11c0237bc1ed8dc8943f36841bb8a2d24a6358425f84c30982287c7008df907a2374a50fcda70c0a37bc1ed8a1e9ac3180c7584a2d9b4e37ac6b08a2d0c0e18146d9810d1bc5358634c86a723c928b66f592531bbe0f6c0c884bf02fe13146b08de319a2042c0528a2c9ac3494c2108d60a46304346bc4dd3887e33242138cc09b9310fc6654d67816e08c26a9c51120710dde6d38d5324ea0ddc6d04ca58dba1d1418b437786ee01bc1b783811ace14140188ca5062e1d3c37a807d1b8b12fc26084750902325a652c36f1949359e1b790b90d4212fc0bf81870982372421f9231192e12040b08aa086ef42e46ef8de71b8a0ddc1ec8381194b12fc0bf818709823214643846f02c22a7a50fc43f032212fc0bf84c1098a329466484c9070a0ea46ea9277143d35860c884bf098605fc6ef8de31bce0f442648cc307fe374c93980a524f6))) (q (q (ReplayFast.packedGroup 6 0x1043ee4e119c66384470983df1c2d38ce71983f707c238ea719ce3907c638ca9b7c3e11ea94db670e8f3703ba3bf29b5ceaf03ba3f967b08fe51d514da679e8e9d07c63d129b3cc53187e0e9c62853658a7231b29b1c5390c21147e28f8af98a12151a524caf9059629229b0c42518b5030e33e84ab08ca02e4061825ea6bf2c2c58b83a316194d768a5843aa6b730ec14d8bf2a68f0b2c9a3501ba03630da581cb03148e0b2c57b5359875a249a435c86b10e621744118ee510b13dce58c8f73161d4d5e58b8b0d074e2c529aac3a1188d24ae2eb8d16923724ac491842912354d4e57e8b0f162a436451e4e1590c224ac4938e1512354d4658c8b0f08522c52858cba1186242c459c534fa066047a4edc1bf13b5275601983f70f8116ee2dd89d4a69b0c3c1e190aca6974b0c98192d0a6932ffc5f983ad17f932162378c84a5a306a4052932f25a14d1e0948d84a68b045c08e80ed08754d0e06a92b8958f0eb456346118d7a184417b5341817a0f2280dd01b18d53b9e77383df1db54ce65fe933917fd4cfe1c28918a67b1b0417b533b874e30ba99cc3a717e94cde33f825502c54cd63608592a6671a5c35293318bae18e26a6c6c10b261ef487a4a698d7a0bdc39d873f0f8e1e8c3078f790bd629a46a6885b176929a6533846914d14cbe0bc818901494cae995932d86e20d9c7da532b9f7a0d947dc5315a62a0b3416c8a72a62b2fb41658ace888b1924095847b08892fc62c585d3262929de5f882cd05b229da5f8cad305962fc2994c1ad0d2e4c9e21a9040a64b268c4f753238302062403b9032a187430c15dc16d057549b62e0842908fe460a881c6b7059a44a488191ce8c231f2c30849dd8f9649b24d2c7e320ad268e4d189a505a62772990c5d304bd1ca616782d115151c6638c8728a63f11c43d649a3859a0b644d14cb5874a32d298ec5c30d62066c14b91df26371f2c8d35319886a046a98bc5530ae92a0e2368a82a62b154c989c56f09fd27b63df866493b74c1401449d581860f324e0c9c113aa27b24e0c9db052e0a444e049db93b62dd2988cc9d13e14c3e06c905ea61b0364130530b8d3e1a94970c21b25c20b124e9c9d305ae0b644d049d3935e0b544e9530981aa056a94ec69f0d4a4a72983c2cf177d087e2e9821f04b14c1635686ab01764a2a981c4f109ee163a980c6bd05e52f161858bc4a5ff2a145e182d318514bf61668a6ea5d716c41174bc5861a4b0c5b1c08d07312a1e9758b63178a0b3c54352738d7a49ca563c48508d62b1a97dc46f0902313a97cc50b256d4bde2938336a5df13849774c2b98562a1c1698bc494f30b2416a82d714f14bd635e86c118e14bce5fc8c01084a2fda978c42718660e8462052ef89c6163a976c48f08f6325a92dc2d724b54b360cb82d522a24b328bdcc1918522d848bd8a84a5d74bac52e82cb16ad4bae16a82c914e94b0e27792c283af1ab434f86ab0d2e075a974c55906b94b9e47e883505aa226a972c21522fd4b8e2428b1c83af42dc0eb52cba0664b2c01452e183020a0296fc0e1050941f625b907d1a991be6237812b0df14b7618791c313114b6e0bc8280a5b30b542a652d78872472a96ac1c304d94b4e28f8546a5a3045c967c0d301b646fa966c19705aa0bca965c0d3022d1a0e14f8682a5934914255506b88fe41aa944c29725111e960cb82d90f4a1f2c95a478389da13cc2c747058e0a1e0a3d6c4bd225219343d652c782f2106a962d1dd0e6d446e246911a8f431ac40cc87a0a58713d42c7509782520b3c84b52c184360b1295fc1bd037e09fa3d0c2db090e170c3d084caa57b1f4433452bb8976433432487ad8f1e1eb295cc6ad0d56055c06e91bf03254ade28f85429a8316246a0470582521c1295ac6b10b82183a959d2651c1644ca958c30f0616105a957c1bf061e16ec27f52ad843e0a02341c21f223d1856326812d0889184630a86830c214aae166864b2553170433452a783322692952c5c901960fe2951c5c50b862cb2858c1c31d5d1e863d0879f0f8e1efc307868721614a8629e8464a53f31d462b85c516ed4a762328181083d2cee59f8b3b07422ce294dc6490256446e334911b029d4a662e48b74a0d70b5c83552978436414294ac0f505094a4e0728404a51f3aa49478f60a5231efc925528f84823c62946c48705b241aa375c18105091b7e37586dea51702fc0c9528985aa41aa507c4e909ce283a943c13f026e0f32942c0f505054116822826ca507065c93ec2d90f49059e3c7873882ab18d42a5415382a6059c0aa47a781961e9a5c2cb8513a20ea45c949d593aa0a344e2527b80aa075293cc2ad0a9549de3f18284a4d701640e94a2b80aa49aa50bca1714560e84504527385e61f2c30952718bd6153a937c057081e0cf277acedd1ba63bd2936c6b10b86183a935c27303a9499621a9184a4c702dc117506b9ef241ac3a1507d8c9a41f2930c5eb0c2548fe027923ea4b7170c14b8f96a4ab068c0ad4e0b809e0cea29dc53b062d345635b8d148dc31414370472b89761caa2a7c6b11c150cbe2a7832ea36306648d8517b891a45ea374c4270dd11f7e8f187de8fab0bac3ea51e787d6479a6fcc51f1bf1358605f8d609a9b06646a6464185ce1902915c2e3245546b623791aca33f06ac8cf5129825a44a2866c47521991f3625b87cca0db) (ReplayFast.packedGroup 6 0xfc41ef8f52860f3a147488e7d060e3a2a9e1c52503a92bb6358864b22822bb433447498ed21d2298dc5ad0b561aba92ac19b0d7a4c6c17b50bd8c9211cc33240d581aa03740494f7b810a42f2604c1a91ef649546049108a7831bf439c82eea77f17c42f784fea627158498953bd8d9a43842f785cf0c713ebe7d48faf07be3e729ddc0eb035a17d486382a702364a048e053b98556152a135c2a70391085e10b826a9b6300841af4d2d9a5a0dcc6d853b78b9e345a9dac5f308394ece2e285c116ed4ec62ab8360a75f0cdc97b93ad8a561aba951d15b0a852cce9518b32a72f47649cb53ab9aa60e029d4c6cf0872135a9cac0d701a20bac04981930262445a947c539251d2cce5ba8b2b0b922cca8acd395040645629d0c1bd03fd456625187bb22b1006e009801b00d145669ca84a322b24e842108439086a434c2a5939902c6043408593a92336442c70c9382a7534e840d39159094610e48698163021a035c06893990bbe42cc9d393a920721394118823aa753128c0d383810ac6458c0b0813106c14e9e5b989c7274b0eac5b45383a7062c6a9d1cc750a7231ca9d0c4a320314e560d384a3272a13529cfc05306714e7616882d717814e5625181a7272a058c085910902c14e6e0cd82f4a73303640b15395a2b24e54108539798060b245eb53958946424c9c9c10d02c54e4623983bb2015481625e82e30afa48140fa538f81d6045a9bad375072d4e362768542a71730fc4fa83ab18a54e0e9c18adca71301a4024804f07394e0e5888b19136e4c7457e5375867a014c3855363809e01a29b0c29b26c54cce0bd818324aa4c2406e91bea643156c1ac4ccb8552332a15dc73b0e6e1c9c39782bb04d549de07a9187208e453493b531583560bf297fc0eb05090c061808da6a57306b421c92ad8d9e41026f9c5230a8d2f161668a3896130c2c95c4aef95e228f41658afc95a328ec58482d315dd276e1668ad092374c5497f425198de2ff416c8a96835f06a406c91bd02b5030e061856b04a2147c9998065035e1a5c35289db2366080c9bf8bc50392246c9ab86a5230a147c9998bdd1e49246e35281c90ac2147c999856f0a4e37cc19e90a5255e09649ab933312363c92374c4690dd14a162fc92aca3cf00b48f346838bf21a0a935c5ff25094536297926a981301948a649db8186042c03280670352094428f93330d2e1a94990826104ae174c0df8c0917e24dfc0e480a313b53026187830b26b92f765ee8c0918da108c62f5357a6ea4cde99b829305362e6299bcbab051e3002990d0ed02164bc228fc5950a3d4bc633e8260a5873d640ed8f02a573149c27f4e2f8d76132a4edc69f260a276c96882328d331a6418b4e1583b63c12128c20d04a130265ee842926c12f766288c55084e31324aac3ad07462552579c1e10e1b1c3439d492b925628fa552cc0917ba0b2c552492b95e60b2c57f46ab92f626141dd896c84a3094499b867d0d5602342c680c300ce042403281a31ef62f144ed825e84a31aac9c180c304a203f4084858d0d5a030c34b91b3011a15bc2b986a50a3e24ac34f8bc5123619fc12f81bf0f9212aa48dc5d31236350259dcb17162a0eb458542518d561ab406180fd0212163434b9383236602342b78573240e1a7c5e28b3b037e09443e484ab0cfd2cee352851f12564c8412f8d410cfa3852355c0c30d56080c9619303237a03f495c46aba7061a5c8d986ab0d4a4e0c28f892b018637cc8c2857323564bc480d46aba7061a5c8d980c3053e4e0c08485730a3e0a1c34f80c30d2e1aac3ef82090d4a24ac2bb935704064d249678b3b203638bc9c481c317514e260cf93889be7013c6f95389a3564e1e29c933aa70b1f3c76c83ed07a63ba29c1c11501854e062888322a6ff0134719537d88f21214664537b80ea115c0a0536f94ce070c527534b86e639229a1c3651c9d4b4609d82c697b72f6c9b78eaa97b70f7c1fb8ea2960b06a408c40c3841a030c1018ea926064b0c58292d095d30a445744b0597b62c12702ce0502963c1a5edc29f17b6030c89682031d524bbc96982090d3e44249a1934a960b030c7548b04a6970b1c9b692cf179a0b2c5ff8bf507462fca5e6cbcd17960e8c5e952cf951e2a641d18a8c9d5306c48414b05818644b49af4a69828a3aa2061c0c30ade080c582851f2696386486e937a8187080c06181a9265e2f1484280a502324c0c96740c3821a10842b981a9053e2f6c2b782ab256e0a1c1018b0504121a7c8849343210a02941638783010e02bc534867d0186097a534d34926da1a7c34b867f1c76118c2df8a6920352f6e1019378958f0b2c5ed4a69833e2b1c5348bde9c7738ec710537b8b1a1a940de8e3326f2350402a92aca6f314a40e85377a3aa0bba99dd33b26794ae60d1816124aa4c2495c537595fa2c641488ae6a6e7086c7a04b05a10a4d5a524ca4916094dc67598b14a66f1a7c34b9336a687068c9979109014a420c92a816101164b0c9819342a6771ef499a522da67630e27bec071245906be0d782fc9e0f394c0ee8e429c773d740ee8f049c733aec76283df1d79217e05583e11ef920964128875033e217a061c233017e030a70cce391c4638640ed8e1a9c7338e40ef81d91e0d38e677d81dd1e5138ce29481d28f8300b43e04e179c2e0fdc1f08fac9c2f3e8c1f18f9a9c27)) (q (ReplayFast.packedGroup 6 0x4ae465747578ea60d3c25e87570eba10cc624475d897a12dc3a9834f18891d5e3a9834f004200042808dab0eae10d425e84b70626329a3adc3f707ea37323abc753096e12f41a784350c0636ac3ab8cb90ad2152a3abc4b7069e12f42e08ca68eab4574364865302fa15a49514753876e10ba3a4c4b918c51b8e046839c8627380c1f883f51b9e47b46b440219b5612e425d84b700420c4c3718cdb0942330466f85c125723372371c4bd097612dc24a834f195d18766518cb10b8232ca189c021097212ec248831318b1124625d84b718b50c4e01084bd0976310401083130892140418e84911b56113c26684970c3a160c95c92b68c3b12d425d839d031e1abc30e8c4d18c2170462f4493945217045134491800236ac25d8df51b9e0f7c6264313804212ec25b849118b611442278449004200042808dab096a133c266831d09260e441c786e324de48640c98cfb062600b467746e3896a148c2958d010d5d124e25a8337275e148c6804491804210be25c84bb18b110ae25c84b718c50ef6352838f083d008601083b7897212dc21a8c628633313c63485c118cd008621a80208627141c18c8cfc804300846d585010002155c1de837d089e112419483df1bea33f418684b5096e34ec1b98943076e166c2ba867b0d5e0e3c8a540219b5614040008557077a0df42278449061a12f425a84b706ba0c4c01083731a8e33c469d83b707be166c2ba8497194d0ef61be8501063a36021dbc5210bee13fa194c4b718a10c4e25e84b718f6125c2198c771902170463f400186520c4c6c08dab00023632189c42b06521d4c1b18dab0a0612e425b837d076e1b8c18987450e9600143cc921d077a375c69a8493029636ea1decdab0a060d8c18987450ed60ef43a3876706fa12443aa842f1be112461b184b71b56140c189874b0f3212e424886631a620d8c28183130e8a1dac1de8749013e343c2178dbc8dc736ac3a9832908560edc1be8363097a12ec6998dcd0eae37043ad8d110f0a1d943b583bd1b8e102437193d68eaf12e425b921d0eae1e643ae84928eb70df46e68363097212dc2178dc7077a1dbc3cb8493028e4f52217c4b909761024926834f19810ede1b1837d085e37341ed8dc707ea355405c8d33097a12ec25b8787076e1d94002921d1b8210248fa83c909da0d3c90d8a11195e06c40528053067d10be28183f107ee350c6b28031062e1d1c3b3810b0ea910ae194875306c636ac217837d0ed210ac6e583f11bf510ae281842b07ce3732217c3630a0612ec25b875b0c0a10ac6998dc3279e10bc3af47699b321d4c1be832906c636ac281842b246e34cc6e687890f2e3a443aec14b1b711d6e6e58d3f194a3782194c75306c614043b4837f06f60ca469f8de1279e1d6c3b3878506463462194c5011b560ca43b687650dba1e6c9e78d4307ea1d723cdcde507ea47b46ad476d8a020ca41918dab0eaa0fd43ae87850f351d768f68d208eab350c3c28d1a865314046d583230eaa0ef43b6876f0ece1d741948785279e344a3aac4bb1a0e34ec9e88d35243a1d543ae83289a0f0c8c25d8d07279e377468987850eca00148fc93d11ba1341e191875f0eb61e643b387851a360c8c25c84b70926051c3cdd1ed1a0d1e1625e84b70f351da63a9836306fe0dec2808dab097a12dc3b483e71a8637949e7875b0ece0edc04f83231a351da62808dab097a12dc91b87850f121b743b483b706524f3c04f83231a250ca61948d369a4f1b3c2694d039aca0fbc6fd4c9187ce0fd46b14c8f8aae13fa3cdc09f076d1d4e3a9850106391d4e6c0875306e6349a3a9c7530062349a3a9cdab0a0610ac0008d8d0aae140425e84b706320c5c3a28747000a1d9c90e83b50b2215d46c38d991b26102425c84bb096e323c648865308921b2433f40018a060d94652842b097a12e469583170f36412c189800107be0d1c69d875b1a061d4c90e4d2b8e8a1b74194c3291a5532960188ca5279d4f662cb86ae9a074f6469a8d0309da486c69f4329897a12e4038855106514f4e36491b2885f1e2c2174e91897212dc7485237897612dc91b4e9187ce124a6d2c03726c5140628885009b3f12e425b849d0946318a3c3c09f02163442280cd811b5636943c385008dc70d3c65145018a020dc46cf45018a023a443a28005243a1b8a748c31307e2367a371cd870a0210ac9ed8d3f27a63a446c983bd0dc60c4a9edc501085600c418c8d9927a6364a3c3cda51b5613942808d2706e600c42158319062e1d1400286dd243a4f3c6c98d871b1a36642248409078d10ae25d84b707d61814189878708554f3e25e84b9279d4f6669d8d211a6a47d469f53d78972313a18cc3df063136962848da486330c6437183bd897212ec2d183bc8e9312f425b83b70e920c4a9eac10b1aa94f4e27284e108120cf400c853ca43b12f425d921ca7a3102462653cf80de0d1a9e6c0b900514f2e25b84bd18894ed622683cd079217dc8c25311886e4ed25c1c3b307562e0a64ed311193a30dc1d48c2ea793173c2ea8d40a78f0ba42fa86aea24b157c892454180b24f1a29fc5410a7e13fa9e3c52f06754a7e2fd841ca5333a741208f12933f1c1c116496fa53e4a645b585c318a922c64b78973133e1714458496fa53225bc2e188a0a533170494c53c58b6e16cc3574f538bee1abc2db841e9d23) (ReplayFast.packedGroup 6 0x12421c7c2510ead0c66291921884a30c6425c84b718c609440bd9326863309440bd932704a2063c25a800106324c6c25b838f07260e5c18683c30816248c2808c8087870c64128838f0be61a740c784b500024c6c0c1923b08c10ede61b89fb076231aa1c9c69d082628a21c7c18f031212d4357838f06160cc425b89230a020f121c7c41f08aa0e5a1abc50f0bb50c6612881890d4a0e5420e84370d4a09440c48395083e00042d7839324761e1a128c3190f320edc25b825106ae1c2a128c251076e1e6418c83c30666103c2048001096e194461b858325f21a7c1c78465027204f40bb876f0f0a47dc2c6830b096e126c2ef875b0052036c3af91bb022a284683882108ebf10843a8919f244a246c9b693528ca310dc12843c3896e0e641abc34f186d0c66328800101da0c641ab8399073a0ef42d783c286af00041db835704a21024206875f071e19f43c2475f8ca6000425a86af0cfa061423043198f320c623adc4e909f6176a1abc251086e0d8c000875b06ae160c0dd4357876e0d8c3af8357061a1e641288001096a0e7420483330a1e176c27d85ad2636061467e8cfb08c20f84259911719e51e6621a82508ebf1c2c3aec5010b064c5a3adc51306391d562899039002613fa1dbc3b704a11a3e28585da8ca31624198839c8c3b16bc852425184a212e425b908918c511261be876887870c342878c8e84a3000425a84b704a21c2c1ce830d06aa0cc428083c309fe248c26984490f3248ea1e1d31b0b5e16ac0c5841a84a300042878001078616bc35292b10b0a162412884fe8a03143c00043c38d4a31dc50842518b0609441b1831909a6125c98b4319896e248a128c4b7122634f4491402182e21a143aa400184a2008484482510042441c010831904a20f0c36486d3210e000434784bd02d6126430e8c0d195a32a42808aaa8c3b12f46d582510d9e1b241e186d30ca2008484380010c3a304c65f8b230d1e05ac14d933a8c3b12f46d582510d9e1b241e183190da6194424c8021210e000430e4651997a170465d461d8d1e12f40b585c118222ac4280c2d91a99124e27684f1066232021e1c50104a21b4c18c8d3d0d9248246d585010002008418c84930d2e094436786d31a7a0f0c1cb8331063a150c3af8c30878719441cb8331063a150c1e1449384a20c6428084bd0976124c30e86970d9e1b4c3648cb119ca34f464983b1144e48241cd461d80424224128449384a20c6401085011b5612f425d861d0eb6170424984d32082125c0bd8cb30ca21c2a249cdab0eb6170430e82510632008428084bd09761b4c3648cb31a7a3254249839b0ca33114328475b8976313230ec60304a20c640108dab09761a5c26991b3092a125c3ad861d0b061d74249c6030b82124c1d88ce6988b0d3c19280391922340c2248c4507de0f8c6f64c459ac60f546af4753827200a2328c65107d60f9c1ea8dcd0892371a328cdcb07be0fc46f684491bf5118e155811c87871d4c6ff4251897a12dc6228319004200042808dab0d1e12d40b584b718920c3c24883c3124631446a08c8108260cc41e284ff06aa1c2c0c1818f011a118c35789fb0ca231ac1d88c371b3e440463785c118da1b445fe82511a99194625a84b70ca21b3463785c118d932066a08397073a0d540c4929f09fd31fe2c192d2989312ec25b8c5b063200845088c490d4a31de34f838f2392106a624c0ed00422844198830b0632140425b841b0d3a17dc514870b06aa248c27f4a2983060e442324a118832105c0c486a507391e6e0d684da8f334ab42f992c68f1344dc179476da29e0bca3b4cdb109fd1d9636490888eab0b6403c8d84863312e46d580210856422436786c906311d4e1f58dce80431d4c25c84b70042318a22bc39707321a940c4841e80431db4010875308ae1d541878501096e124449187648eab12ec25b83970812316a22bc7690eda1d4c0108501096e124422b830b0f121c2c3aa818313261e5e32984648f131db401087530ed21e140008501096e160c637849b063a30dc969875e8ed31d4c25d84b718b636ac3b485c10ea612dc21b8c6c8f0f0e5c1cc869f22dd1e1622e845f0d3e45d23b7c13f224d1db63a993ca8ed31d4c1944765878635023a9d2b90ea5187625e84bb0c391d7e6f483651b9d1d7650e83b119891d4e21a84bb0ea610bc24b8c4d0ebe36ac2e0875c8ebf12ec62f475d897631823adcc93192a17046414753886a12e425d8c5900421d4c8bb8d2e8ea710d43a94755872e1c2c204833103060f142324457a53a0e5a1e2c6570cb613fa189c5830e1500863aa84350626140418e8313096e1d740108dab0ebe1d9425e84b7062631ec25c8c9706ae250c3aa8021061a14046d584b508120f1422b83c3190e35043ad83f1073a359467f8d4302f60234846916b1a351d9664383df07e237c23afcdab00420c4c3aa875d1b9a12dc25e8c7b0972325c6dc8663193e194c33f86971a66052c55190352042362a3aec3130eba0dc41ba910f1a651d761898501063a00846e683731a851d5624884bb189a00846d584bb0eaa1d5e25d92b918bd1d562e081ad09b21b246304753897a12ec6204313804200042808dab097a12ec3a9834f0eae1d541898ca28eab12f425d87570ea60d3c3ae8cb1096e32bc2808dab096a1d5465985c119451d7625d84b7097a)))) (q (q (q (ReplayFast.packedGroup 6 0x29e45ac4dab891a2a8a6cfc2cd24d936666cc8eab047e3a5a6ccc23d04923c6a6c9c67b0cea1aba6c8c37d0e1536367618fa107c23eaa6c5ca3f251a2c826c3c52b0bfe48626c2c1c31ed936061518e0c9ad32bc43428b1a9acb0e9c5864d63886a421a6b0c2cd239d2ad6235848508fa2ad26afd2991e89356e0d892ac9aab121c93e82d925221ce22a9c5530aaa1aba6a3c37106ea39da6a1c50f0b5e178a615c5710ac613fa5f7cab91836333c9468cd694eb1b1431f49db9856276c53a82d917dd276e16589da9a7f138c8a34d3b8d9e41fa69bcf3f1ea20f847524d358b5e0f32699c6a50d2e18fa698c5cf0baa13fa4e8cb93075e2742652c6d1194934be0ce91d687df45a41f78ec707d63b421f7c3ed07de3eea047c2eb011e01d40c94d2b85b62f22690cf9b07aa3e8a5decbbd1d0e0f7c7474d1f8be6106a68dcedd07de3fca68cc2b31ed1344e11e8f189a23347c12b4d0f86e639aa683c3731c8d340e01885050a3214ea680c3651a0131166228e70936726d414889b29a030dcc7404cff86fa482267ec0ed0be610dc20d4b4985262d2267dd10b233533e6075927a99ef17fc94a4cf3a78a0f322a1c4ed09ca150a599c235166533c67e683f71f7133be14f825684d717d41354ce7884a184a672d3bb0436431a671c2cb21ed338609482d302a1103e368840e934b26948284a6d89c613cc2f14a5194a229e43948a6c99bf00cc8d44cdd8986450a66dc4e50ae9257648288690536257265fc035279932ee0be818b023132ce0c082c499631adc095847b1b090af616590f702520af2134c4670f7507c62bd81c304d207c2657c4e109da178a342c2d10d0932a609a849f02c109a638c8268994b0a94651c5f50c7d325622583c69927385c71c4c91a1622c2a647c589243132062dd90569203240447f802898ef0d8c5564c499cb60d9472e4c4586d23efa611c36906e63cea610c6a526fe0a0a609c55706bd30466088e6506ca399a608c37306d23e62607d3b1070130263ad825897d316ec8f48258977b0f4c1f58e8a96471424591857497633e747d483e11d7d2c8e27584e30a892afe27884e90a892ac627b84e90ae92ab627a84e70ae92aae8e590190946434c0d390410d3612fc0518aad0aea13d427b8aaa955b139c2748aab835e1e3c6044a29a30e4534935424b852e0b5c2e1824a81df0ba4077928b0bea0a02513d14902b5283e17382e9049e08aa3ccc62921dd1e3e01a91e502ae41323bec0eb05d21abc0e48285053e0afc6b04773953e32342438c8682d7130c262816a8ebb14942a347538b3a151a3a4c2c725011a3628892088d0b0a3410a864b0d62170c34287d10ccd1a2e0d6811a8d0b1c9439790c28a03121c0cc9182892704d40d3849902bd124623987c2885f11d48b844158f1e1df20b8c2eb0b161aba0b5c523066d008636490fc800305c40008435097612f40108c408003008425e84b9188614040b8868d0922421c01080010d1612f40b58685097610bc20a8c0f09262ab2346c4992031124e6598ca30b7e123416c92b90bbe32c4341872105222ec220ac415000110be0b88001035a10ba248c6c9092e134a217d04109aa4ab433c85da827b04f43a9442b8556178a20ac5af0b5642921dbc0ed0727068408c4329826a06840ae4251a2e619a20b8d3cb00430004287842f00421a5424892b108560e4c1948697096e124c0b88251124613fc1aa870b011a0eda128c02106521a34000417180421244215839306521a5c3498001096e45f41a7912f0cf20e5c38582510bb6178c20a818302f61b443138c5118de12dc2158021152e1a4c00085bf0d1605c40b586850e92031c129911b058a246a3a4c42f02351a3636686c70bb512462158490885f10ac1c9832900421a5c34980010d1a12ec25b84210c4a10bc8be834f225e19e42ef83970e1609442ed817b0312024420491f509c2330c5608ce119c614f490d8011141e467c14387a5184510be00080210c4a0ca421786c706ad10be00080210c4a0ca421786790a02176a217c393004200048bb850f0cee4822215c3931a7a008436486d30d9e06ec0004393897212dc63180010a1e008436483930c060ca42ed8000872712e421592b918cd0ca601080010b7e16c419483930d9e1b2436b842f084210d434a868d097205ac34284bb19be308466e87491b2212ec25c875d184110be01083930dae1b243678329000216c434a85bf0d1612e40b58685097610bc66f8c2119ba441c23387490e421d761438291223e2ef23a4c4b909760b641668abf204a2fa2390c669226a4c02217c021000216bc34a90a4872712dc3a4832980421a4c34b80010b5e09441a784f30cee167c1c74251872e28a4385402180420944194438f8a1e15d2010c4bb04a2313421a907f210e0e3c87e846704a212e45488c4f17ee34f424b8c310042315a1c7c251086a46cc4fa4251872643f41c9838f04a212e425d849718b10e3e25d838f04a231821c7c39304a212ec21790f3071e2a4a2d0c7d707831f1c95a438f80020e3c30185010bb616ac2d785ad0b42347c2ef8235097212d425d875d0d5e33f467b80b107821dcc390821905a633e23aec393085e34f43ae478585221e92217c251085d1d7e14e90928eaf04fc328c65f0589103e156826488171f6c1e1c74105e90e3e1c7839384a2) (ReplayFast.packedGroup 6 0x2024496827711fa065c1658dfb123e0f0e35e87c307861e5213bc309061a421c84981b30412206c43c90dd00f231240e182a3119d06ce84981b305ca12fc27c801d004613bc6f4820f0b2e02646c9819304ee10443004883885e119c2b988090c9a12e416f892d12da24e44468de9129e44a439a8205110e15f43d583a50d7a41fc406442f88ce15cc404892d06160c3435c842f111a220c2bb8579072e253a446c92d06160c3c6de488392720b7c185830d0f5a1fde4a78b6307622032217c92d0d72119c35f857321a6202432684b905be0c2c186830f085e20e46f687f30f561eb439a883b0f86115c42147f386160c342bb8579072e20ea217c5910d7e2024496888d11fa10bc1048e010fe60b3c1d887f68fe70c341d887f30a723112217c5730c9a12e416f842f0d720c2c18788830f5617a42f58997127910be39a8e6f085d223616584671012193427c8309061e48ec87b873f0dfe1cd486b842f018e0f8c7ba48098ad626142b9894106160c344048b630746254a404c9410762204a35fc6bf101208344c088131bd20ea44a94809911a1afc4048b5920723a047bc879d0f1a39748948de91f7d397681c892d1d020c2c18789390dd224f482b8e5d117940e6234846b12713efe4968e81129e1ba483e488d90121afc4a28fbf125a1af46f48957226e15f4102888c9f7f251447e90391f7d20262b486be8fef43ac3fb46bf9252202435f8981074e254c72d83b310251afe35f89249e330eec94946bf925a3a041d98f191cb61afc2bc857b129e22143748469100641f645f8e5d8522287a35fc6bf07663c641d38e5c9b7b17a42f58dbc9cbb396c16f892d1d02253c37488bf0bd641f472e883a9e3324b4185830d061e2034374880f074e115c4054809a2863c644a289490766202278cc92d06160c34187912f224e3c644b6898d130a1ba422b897a9e330eb478c5157875a2602897c3a3225d451e77288fca287396c89391430406451c8a7c5790afa223a8a3c6bf226e0e844c04fd986160c3c2f485eb1fb1450e4a283a7129144de1d082df125a37d498f8968a25f0e844c6512792ae256c1d68934a2030c341878465241a1172770c38506120c2c77083df1da543ce40383a9076624646f48928a1871a540e4425b89f2009c40188fd21ba06ac154907104b61a540e48232a11b0a6c946507f841e23f281ccde91bc137d6185830f0bd217ac6fa502f897612e44ba5027841615d2807c20b18ed22fe185830f117e415c4a847fb86160c3c3fd5009841223f2802c76f11f137b6185830f0bd217ac6f64fd992ea415c46349ed93da1e7a7dfc20f102d0a2e14592d49f7b0f5c7f14fad87a23b5a690c30b061a0e9c5b1891899630b6465845a99a420fac1e98fac843316a410c4fa98342056c7b4c18102353a067b48e8112493e7616e82e3100622327ccc5790af6255c6e6888c9d033a04211891c9ed33a0448e8425257224b2740c4211d02247a78cc3b1102d3bc615490929ddf25b41d9880c9dbb487c9cd4ec792f6083c4074e918af6256a0a7c1970256053a745c6490d6e19a2740c30b061e454a398c73123711c760c386ae843302c415982190e3a427a73bc133058139be7018dfb0942409a680cd011fb20da473b4b59841623f253ccb5914f11be635a86f8996710fc1c0894089fb0c2c1868f4b1e8e0e1448c8b631bd20e5c1cc880712521a5c0bd83b32082249213fc21b04fe09f434e8cb2854b0a9474084fd1c3e3a2c27384ef0a92387c1558e6e9d173d644318e8783ba3c0a740ce1f054a0a7c737cf2510c6139c277830b061a077c7a58f471eb2151c6f4933e854b226c27c8027054a22e41178f15042a23647998f15047e377c7378f5a854b387c44d82a51d020a544314e81a0c623f2152cf25061e3d441868f4b11363ccc43182a505923a0421f8920854b139c277880311fa43741528f030a9207747ac4e8191360bb416b8a1f25ce24c48da89249ce3081486e826a9cdf13e401384e7002a178c65080de910715ec2bc88831b9a24d2733ceef07c2401a72ec49b00460c242538c0e8937126c6f24e5b86160c345b14797861a0c3c3cb4e3988424e1270bc4a3070137ee0768dfa9bd30c2c1868dc69007080c4014ddd9bba37a44294e03892e37926ffc27503a937ee185830f086a1062490c30d061e23643b789209beb232c82b8976932f415c45e47fb8ff6415c407499182ee41c235fcdf513221afc4cb4df58d721aec4c64df1834a0bf2401c201100537a66f489949bdb20b482b88429bd311bc4c44de5861a0c3c91a4de1875e0e944ab4ddd9bba11ec24389809bbb212c23688469baf375c246848712d1375e41f847f1095338603c8ce0900708144014dd18196172488d4dcf89322392487c1ad275124162f984332561200e6e68905121e0eac4014dcd8b1a0c2c1868097073d372e184830f12e5370680483e11de125ce8028fe907be403a472c1352301228641f88a112d245b4450896921a60c241868381155922860b19157026a259409988e51b9625cc6e082d101b222826e5c5730ad624e41d6896c9b8f160c1cb4dc3812e40ba0afc1a101b2057a6e0c309061a11b47378fb91f7a0db41c089389b7b230482b89629b77192486686b10b821e3495e4db9854e45926c5cd8b163d36c60d08cea96b30b645284a7994a2)) (q (ReplayFast.packedGroup 6 0xc342f090db26e6231c1488fa71cd106e603690b502ee060c0c08027077606e4159c6c909b1096e36582fd21b619fa0dcc30b061a0c3c1d68977083e1a941cf83a312ad01b66f2802311d6009c238806d03670c24186830f1ffa3f8c1b68e8880db009c2388023061a0eec4738f4d06160c34187834308ae2382013c06d1bd2253c106802680db25b4185830d07461fda013c3a51019008e0d983c3004e01b40dc8023107e373c4b2847706c6139c27a8575056637a447e9103129d06e601183c3125a1ac40d9802712d2120c1b189691d0206e415988fc837335848478f78804f24b41e181b30912009c0dc825b11fa008c807425b84b637d43588e8104b64aac46587d705220f02159c4e709ea409a0dcc92d004601b41e181b3004e0acc6e784f909ce176c16f81b9201e23f216fc4890b821ac4325830906160c3418785e90bd63f64461812d060e169c22b88be837312242e086b11d024aac3eb87c7256a0a444638dfb0372230a159c4890d623a046f6882d201e23f414885a12555009e03682b3004e239441a4027885e0acc185830f20ae06cc1e18489125a1ac4325806d05be009c6e7884309760fec3d4857706160c341cb87f31076213c2be8205104d009e159830b061e415c0d983c3091224b42e083630d62008c7408027096644041c588fd04b64aac4bb87d70f8e469c14d8874885f0acc18783c3125a01b4013830d1bda373c8fb8df504b623f41c5c6930cc90ace13181b30786122449685c106c61ac432584f909ce008c2ed8309061a0acc2f48fd9025a0c1c7ef8343117e37a4556430786ca10bc88242b3861e06cc1e18489125a17041b184f909ce008c2ed8309061a0acc8018ff106da0c1a159c30b061e415c1e1892d03660d8c01184a918ee40bc24486b10c960b7c6f482b312a625d41fd87a90afa222c4018207059a204c0cd838b053621c21fdc5c10d623a043e287d1234e4aac143909311f90ace24485c10d620b7c0dc895122521eb42be878d11121f449558802837312243258490836724b41e186b10c960c2c18781b90566373c1fd89391282170423981b320ae24f4248c491085f1e3425c41b387f624e41e181b9056624b47408dcf128222f42f5840703650fee0dc83fb05650e2e2e086b11d020bcc390873b08e61f1c7ec92b4856701b441a41b9837201b449683c3109620fc12d88fd0416082442783b30fdd06e649281b900da2284472892d078613e427380230bb60ac401385c108fe0e2c1198f891f0a0acc7e641b9861a0c3c01181b9095247dc349892d078624e44a2825b11fa009c217866581d6332c151918a885f0c341878023037212a48fb8693125a0f0c49c894504b623f445e86851996227a0dcc91d08ce12740dc892d07860c2c1878925085e179c8a5442f88ce10bc25b85c10d62192c16f87a909731f44332442f84b6200c185830d061e10bc22b849ba29e3a44442442f96b2096e325819f1b3d06e61c583c3125a3a040dc825b12ee37d44c088cb080f3c6420a849084b70e2c12d81b9a05e24b41e186b10c960b7c740888d12d225944b188c1085e04b44a784070e7e1eac2be888710060b340dc438b925a0f0c358864b05be3a04185830f20ae40bc1c5888d12d225944b1812d085e253c20387ab0afa221c40182cd1d65101e3d187810e6a132c8828169070a101a217ce5b1bd23bba1c5c30b061e415c817892d07861ac432584f909ce008c2ed82df061a170421789771bea260424883bb0e6a3ffc7fc87ab07163e644ab8de9131910be185830f20ae096e21783c30c9613e427380230bb624b412d926d033a067c804880e84b70ac416682d104b62292217d02f078613e427380230bb60ac449686e9085e0b3416888a904b7036412d442f8dd217a42e086b10c9649b4334819d033e1f44409880323ba396c445857d12a50fee184830d1c2d0f0e011893085ff0e044a641b985221d0a058cdfb12fd01b6011893102860c34187806d08ce375c23d848d12ca460422e81770d261362036c91d09f2139c01185db125a0b4c2e08309061e3dd427c84e70046176c094864b125a1ac416985c115da19a43e8872f23721f6437f87d70eee3a04063911b07f60fe40a9819501623a04036810b09f901b6018806d03720bfc1858e251e92010436f805e8713115c4af4277832e44ea011c92d1d02008c7018de508ce09dc1c483c3041a082447e819705960a6c7598df5131a104629c9272878709dc0118de508ce0c3c8188e0305623a0410488248713008c3cb8183061e40c424d8e03109620e4185830d07420e6441d427780460c3c818849b1c0609dc4258839075e1fba13bc023093637942338e03125a3a0413b8389128a1aec0cc885b0f3e1bf484b889f21d6451a1c4c0230f2e060c701830b061a0e646f088170742202a13bc0230936380c4b48939075e2032011c6bf0d9243f435f90d30ae620244968467085e220c011894910722d640cb82cb078606ce6fd893c804710bc23386bf1012193425c82df125a0c2c186830f0046373440186bd0366256c6fd8343225225ec35587350bd20e247fa41b3840a008e21780230ad6223a011c42f08ce008c15880270d7e434c0a0880905be24b413b884f1bda37a441d857d0f5a0e9435e87ef11fa06cc8e54277910610bc23380230562009c35f90d30282) (ReplayFast.packedGroup 6 0x190c329865f0b3a14c42b383c524420e2c1c385bf0c6e108408a936d10d50e2e3f68849106220bc4148851105634bc4204387870e250c4858993032e123c89d4387870e0e2647f83af10010e1e0cc8d55061f252c1d7881e861b0c341878cc3164e28845a38b8918322edc0ca82d526ee0a2a187c387061e26fc1d78b44870f2c741d789ba861f0e1c1878c83075e28721c3cc05075e27a2187d0670e761c9c18792d516990c3e1458baf075e2762186cab7149e2acc5338a4114b229fc14591d506990c2e232845f0ca612ca184c0150312024404a811f197e046a16fc2df05ae0b5455e42df971a0b6452c42a5964e2904580928d1659081e56f8b1d16422c7c8358afe804714242ba40159d0213f40118439124a005469090f2803b4dac7084015925200544318309003a0b7c011830b1172201c707820712322204042857d038607d438b87150e4e1cdc136834d123e2414492401d91fa083c40340159d02005400e809b00d20a94011843921e62492184c9291ce2008a17fc43919c90bf62f68f1885bf008c95c82df0046007400a806910c6249417e840f11f90bf60118e81123a0a1c14a828f113622e486380eb04364c3c46c8ee510690b7e16f886311720a3c80442df850e008c27384ef0bea0b7c36792d70872151c31f42df8046249413590dd1b9a246410383a712510a363629330829b027c0a6425b8d6a132a0dcc5c5052e4952058c1ab05460bf2011c0230ae60f0a036c5eb051a4ad2013c3bb080a05b484a4023923a02c416f802705fe008c03684ac8163096c01382ff037213e427385db00460c2c186830f1ff20e1405884ad0ede23bc4708de916c60e2a058c92d12621ac4185825b09f2139c2ed830f1ff206e41c28df705fe008c1868dfb1242246441a891f072e17a42bb92ba804f009c4968309061a0e2417f84f909ce176c1cf8387061e02c4805438780460c341878ddd1bae4012058c0b1037213e427385db070e0e141cf8e8107b2372c185830d061e10bc21d439f89f2139c2ed8023061e37ec12d893112424e4448f425b84b624b21c3c30b061e0e1c1f883df1fed0e1e185830f07f50bfe05881b909f2139c2ed830b061a0c3c1cf83c105fe069c26c8697072e0e1c1c283fb9ff20f647fd4387804642cc47042ff804e0e7c17f83c111ca06e427c84e70bb624b4185830d061e0fec7ce898108e64e448058977070e10be22b891887f7009c1cf82ff078223940dc84f909ce176c011830b061a0c3c23f8ffb20160e1448c8de916c60e6422b86ab02f60ecc85987fe85ff0c2418682fe87830f041cfc023125a0e7c2e088b111f204cc0d080d902b50e7e27c84e70bb60e7c1878f54873f0e7c1e184a3037213e427385db125a10fc21783bb07f510fe251846706160e146ec838713020e9c2b68984870f0e1c22083bb12620004740830b061e1ac485e87d90fa21e8c3d485eb1bea0ea41d38f790ff623f41078ec720ae233a1e1c02712290e7e0138023061a0c3c1cf40b1804e008c186830f01620f0c1cf83c3016206e427c84e70bb6009c496830906160c3c21f85c1116225344c484a3132a12447e8838512be396c6f488210766266a248c5c106160c3418783e3077625fc22b80d91dc2257a21fc3c3016213e427385db004e0c24185830d061e169c7f3842f077610fc49a8457127910fe27c84e70bb60c241878fe701620f0c186830b0b4e10bc1dd84a307f70fec6f4891887f72464185830d061e396c22b880f07f625da217c02706160c34187894112a6128c72d8de908ae260440983fb87661aaa1e1c0b1037213e427385db004e0c24186830f11ca0f047f88cb31fcd0f06013892d06120c341c4c5c105fd02c60dc84f909ce176c496830906160c3418780b107820f0c1fd85c110a64b7423a8fe31fa60eec1c2838912fd0fee184830f1fe23f9c21f8847091a4b721e1c4f909ce176c011892d061223e447585c108e63fc21e0c4f909ce176c011892d06120c2c186830f0ede1e1c47c88e10b82169a058c4f909ce176c4968309061e02c412d8fe6816313e427385db00460c24185830d061e02c42d382df095a1dbc47088ef1cb637a41c5c7ff076623ca16fc023071502c6011892d061a0c3c2e088f90ede262425683bb016106e627c84e70bb6008c4968309061a0c3c0dc8fd71fbe17041ed88b107c623e416f8ed50ede26241dd897f01b237ec256439f893a1dbc46e41b989f2139c2ed830d1e9e06e4186830f11620f7c1fb80d91dc506e6496825b037213e427385db00460c341878fff07b20b7c256838b9bf6247c1dd89208373008c03640278046009c036c43d1241009e01384f909ce06e42ed892d061a01b41c583731d0a0c3418783df1cfd0e2e184830d1fbe096e2e0893080db06e4013806d09f2139c2ed8de9125a0c241b2836904b6170473e4307a1523a0c1b28e7885bf0c24186830f1fb63ff41ef900284b726241a1895e837315ac03641b38bd60a44307406d925231dc0368023125a0c2c18681b907460ec40d98b630412080c41d88fd093625744348197270d06ce185830d036642d40c18399101506e62529145075a23ba0d9c3b10ffd01b61b18aad004e01b412d8471037206ca12dc6551bca096c33f86c922ad096e01391451bca211c24584e70caa3d0485a817704b623f449684f90612))) (q (q (ReplayFast.packedGroup 6 0x17743218693024605dc0998449122221f4469898710a20a3c0cb81c3000610cc03d844688671e443ca87270e8209b483382f7267a25f44c986bd1332136c219899c80f7119c23784d91325000e224887d0bba234c32d81c3037a3bf4224887d0bba234c32d81c3037a3bdc2248545122206fc160813310a20b54457887d0bba234c32d81c3051e000c0de8e431df63c240a282551d25000e158909f0e221c7c38986f3089215140df82c10266214443e85dd11a60d0432d81c3078606f477c8e430006052c03d84b1101111262a281bf058204cc3de87c30bba201c40588310cb60f0c42281c302ee048c874869305621eb41a0844909b22124236834d02ce44123d6c1bd1c861eb40de8ef7213e3c023d6c845037a203440787ad1e09203638986f3037a3bdc780880d1dfd203e00987b2901b0db401892009017196c2a281bf058204cc3de87c30bba201c0e183c3056206f416c880b08923bdc7808e43213e2004389837f0de63bfc018807a900313a427b88ff0aea01e4106880080f7196c0f581bd06c615b4108809b246601ec0378f628893005427d84e909ee13c4224480b85b20f0c484847b0cb606fc16081330f86177440381c3101306f4782442b8856095a403c8b505b220aa3e1c85d05b2208a3dec5450cb61ef43fb81c30f851ef60df82c1026643a432185dd078622d446287bd10551fde0de8efc8f8706fc160813321d2190c1e1885d10de208c3dec19708f644ea3d6c4731079151610485448dd708547b345dd837e06f487482c10d3a1baa0bcc17920e115162a287ad0416177440f83b3133117763fb85dd04161f0c27484f10f7a06fc3cb87cf115a0b4416d88f11cee21323e1c7f70bba15143d683b3100e1e5c3e787c2900f082c402c4e909e21ef23fbc20b0a8a1eb43f883b310ed1e06233846d10de04d40b045dd841615143d684fb09d2103c3c08803157e1774402887d10f621542e187f71e71201627484fb0bba06fc402823b100e04244ce928f1331201640287f4900f196c0df81bd047604246cc8f390b861fcc4684805876622b2401c1bf037a36023f9c1c31df91516497886104161fcc84984e909e2006c3cb85450fff18d484347fb876221923fbc1bf05a20b6c42c8e7710451fce207878111320b6c105883309d213dc3f7d1590ae91f0e0df87f505a20b6c3fe8e770fd91eb64c987ad0f8622ac3e7c40f0f011f0e0df82d105b623b473b88488f5b21cc0de820b13161eb4207898f157e14e47bb47bd881e15123d6c8730cb606fc0de81c31b0223223d5c28f1c1a23223cfd2c31e491e5e0de936c8f0306fc15490eb18111d0e14f86fd837e06f470646e990aa0a3c44946df81da4c42332cd61227219921d0c3a113151afe42482cb11d91aae99a87bd24b1196e43f82030cb51a1621991b48cdf066c99e465b90fe196c1028917100a0eac493466d837a19a67838e06885710ac12f466590220f0c3fe465d859a4e6a32dc0970b1a4e8220ac4150f85101e2f684068caf125487e46518ca619fa307c2411e71169e23d8e8a8b432afc084936c841f10dc10743c3827e0f0a215c4e909f610ac3ad45878b0e07fa2bec2ad0552177a2bbc0150352035c8df80a4841f17cc8c280ed0356083c1569077023600d49b1453f8cde1a0433644fd8332121c71744f98d3a1a544c882c489eb1aec93044ef8b1a4ba2273c6190c4a1aba18bd055062d12e66378a9708f6318a24dd10b0923361c0e4445f97120ecc4e644578d4a1a5c31b44418be214c21e0ced90f9e38e47334207840e15b41e043fb806e01a21e8c6b724ae0bc21e0c0152572023404a809102f6060c0ad9117100a248c1d78912871700548924207802a081c2c18189098a1b340c78cfd278a4c4419882a70556416c2f986af030615ac1c583c122490e2e2af82c10cc10e2600a86590cba14fa103c56b0ada081a1c3c3eb07aa3f8a18fc3e707ca0f447f3430d88ea12342408ce8840f005495c82070122159c2af835f061a0e2c9df430d8b06024436682ad011a025c2af835f072e159c95c84af054e02541558287031e060c26286af063e1964160822f20b61794008832518160c3218fc6af21320cf2103c56d002a0e1c1e083fb07121a7432d86570a7e0aac36682070c6e12cc18f443f85a62d9218fc1831a86117a103c015070e0f041fd83890cb6195c29f82ab055a197c04b82a7012a073c143808d0306108408a862d021a12cc185853d00220c7c1868441087e29449b6932b040d1106259891b22f64db49958d8a887f120471d8a1f040e0ebc4da4389870e160c366818f098a1abc2f88388885f06640cb819513d50fee00a85830d9a063c0c184c50ca6119435793c50be243821e0c38707820e2a1e1c1bf0ca10f060128013055602340c4817b086e4c449b180df238d0e2e27883898b06025419e8396870f00542c186cd012e0a9c04a82ad05560a1c0468091031e0624262834f06aa0e4495c9311070e1abc2f885ef0ace15ac27f924524420e2c1e0819907860e241fd83af103e192c3fe43fb804a004c44e89011276236c4a591d711750f0e43283af0fe10f064a1881500f239221c4c3890d86419c39d87390e4e1efc1cf8891115e234c145897c873f121c3354387802a06241c8931125720d3c2c186cd012e0a9c04a81cf055a0aac143808d0d3a) (ReplayFast.packedGroup 6 0x70c47180df01963a4a064c1bf00063d040648125024e23b40a18848824f049410480c9037e000c7a0812707661ff43f682cf21d61fd2093c125005e03240df80031e8223c442682cf038904960178125121a049c4854125805e03240df80031e821afc2b98175024a21320bac2cb11e20eb446d41258ae60492064c00302ea06dc064856b000623341d685731175071687588ac81931fdc0db865b0386000c2b9856b019106de0ba88c9036e196c0de8e59038621ca0dbc0030cb613a40de80130ae6250c43981c306e60c947b7417589d2004c40181751216212403d8943038a2054106898b0d8206dc03d8943037e000c7a088ed268e122c4b341c582ea01ec4a180030ad60ec44c5412780f6049a0bac8030006196c0f58175000608342b99359122506d6001865b03d605d62b58210815312dc32d82e3037e06f436190f10e7e1cdc0ba80a90f51050e16790eb115504a641582cf1125049e1d688fe819321dc1d6886480f715cc001402f8ad6000a005c1bf00063d0446b40038016000c2a2865b036a00bc1b1807b0192217443e885903c61adc106864b10ee15ec094910d032e050c39b87391a9a000439791dd0f7e14543338503024d04a643e854510ba07144398129033e44ea0a1c47b061d032603d802f0016000c2a280c902864884497820d11f60d8c0e388f1061e12344b541c7a21a1ce43df87370e5e065c35b865b036a15ec6a685370a6a235c187847b024f0c1432591b92282199c2d285510dce0d2a064c92f000615140df80c92442049c46a82d1112e03642154127859a235a064c02f00f6002c1a080030a8a20cc06481e5024e235447488ed0c92067c0e3913a824f192c00988fb024e44ec23393aa824f067c491407b8a8a196c0f582110ada00be0058003125e151401788d7059a23ea017c91306d23922005c0030a8a196c0f5800b005e01ec42e883103ca084400d856d03d223fa03dc1270a8a48840f281e30cb607ac108801b0ada01ec0f4c0150ada13ec27484f709e2004c8b1859d0ed219b41b983251e75079627484f7041a1fba093c127038b13a427b820d0fde20ca0afc4e909e2151a093c5450cb607ac1088833002a13ec27484f709e215b485787691e6102a62f392de805f000c05481c5005e264c16688ec805f07142a292210cb607ac017846702be08448e28135038e0b3409341c791ee11b4474415f88ce1514910856d00f611ac24188f7130e0b2409a815f115d01ee4a582cd11b500be0e281c7041a15b403d82cd005d071e0e281e30a8a196c0f582110a8a488427484f70aea032446b82cd0592261c0e388ae83c721f41668858838f0b3432691190f2a1d041a6874311a507162a288fa819304d424e91c48153002c00185450152244441888d51216071432d81eb08ce11b4241890911fe04d42b680c8838b151448886b50c96473c3ec8735223224247248f350a8a13a4009849d11fe06de19283731e5902a600580a910a2264c0db8f3500f611220dbc87d08ce06dc8e28135024f261c23489708153002c35b81270e721efc05481c5109211fc41e41c58a8a002c35b81270e721efc054812908ce06fc0de902d02c606dc10691c5038a09f414285f50b41071609a865b037a1fcc464846d118906de0b185450cb607ac27d81bf09d213dc0de82110ada16749b681a1273204240b085e31c1a408c11d86e91f1904a632d81eb104621cc241878110ca068c3764127837e06f417890f1050e1eac43940a98d6e002c00180a90cd504961d688368153151432d81eb0c92192c47488ed105e04d4054856d093a03268e282108153067c35b88db15620ebc1068664805f236c1d787fc8017000c2a2865b036a050c910892f036e00bc0b78129024e049446a88590fd223b488684870e761cdc391871504ee1a24323864503ea07cc0e181c7038a07a445987130e1e1bf43a1800b09be0a1c44a85c701920932017c5450006050c910892f036e00bc39f87d9015100be2a280030286488449781b7005e1cbc39b87d10153443446a890b0c961ad41cf402f8e6a1bfc2a280030286488449781b70cb607ac27484f7036a06f40f287eb10ba235448591b92282121c8d881e30a3a1e4c219802f015224241088575121a026c1b183a72466240c378834f0db607147b841e58dfe06fc88687390f7e079447684870a3a031c92585bf04be225415ec60f1e2107961878487091a259a0dbc92f0a8a000c0a192210cb60f0c2ee81b715623cd423d81e511d223544788d3d032e15ec6a688df075614e43fe924111e90796246890708f604a432d8197221a1cfc39b873d0e5e1ee48a087f7038607bc0f682bd03ca34f44c142bd8ec61adc32d81bf037a070c0f781ed03ca23344ac8cf7097a48ac1c68979080247720f2c65b0d6e0b8c0f581bf037a164c000853923ba1b9410885e701c2490414288d0836f196c3f3885d10b221dc35b8197221a192c094857b057a0c3c39f87370e720794247847b0ec61c5439787bf10ca21bc8dc8d3d10ce12f4042922b071a3dec6a6866723ba011428181b68bbb0f0c2a28143244211262748cff1e610f0e2a2814324420f0c42c820d037a006c2ce936c87870f0c72484338a8a15b440043c38da60c3c23390fc861f443439c87bf0d6e358203dc20d0ada0c3a001c5450cb606fc1e190e90582)) (q (ReplayFast.packedGroup 6 0x35f2120c2411d69188e6bc8d4b048635f2067c0330c46033a36dc3ff20b10dbe26084c306de42046ca46bf884e31822d2c5a30b4a1aae6ca925f1ae90a7614e8a9c8cd7337c82543fd85360ff2307c66b0ae6183a348cab3084e2aea335c66b0d561a4493346ab897e130418686ab08d211cc56746ab898212fc1868ac908fe2b12348c66b097e13043489247156d1a4625f84c10e111a361d48c0c8d1318a47584685897e130c5ee4449833e109c2f484488cdb109c66c460f8c1e19ae233817f030e058215dc5ed0512085415d82f28ccb0704135465f98f60eac64d465d9b3648c46a5464d8c8a2aa42368aa08c8b11bc2438c9886df352c1b78dac8c1f1914260860f0c8f191c2408c848c8f2a842348a9e8c8b49441b383751a71183e25f84c10c1e2adc55184711589183e25f84c11b8a009464345ef8d4a1a5c2c485850bb218ea27cc29b0a721aaa14ed2fd14f5009e3ec87350fae1dfc0134179853a13e497082810d2605e22eec59f27b117662ec85d103d1171e8a691868b4f491411945a19dd6405c76d44fb88f613ea2c9c195091e33822bfc079196115de28585e28a8b2db45b8842316d5015e02b8dee87370234754839b191e0e6229bc6b30b860a5c333913524b114d609f865f2581149e0d090c502b514767c98f8f07b23e2a28ac095005113fe14f916489f704ac84a8167250513de8a6903b0a8113a60bd804920e9137e27885250a46016c01444bd8d4a1a5c31c449f81a215da225c5272759105620a82fc88930a5c4ee91de802b00546984433802a30aa215c0152625100600a8bf0879f005465f43c5802a1d521e1c015078904f600a813c87430054513439f802a45221c6c01526650e1e00a93bc869b00549df40d5802a0352192c01527290c3e00a93c8860b00549a741af802a06ba15cc01526450ade00a92ca856b00546a042b3802a1f2213bc0151bf109b600a91ba84cf00548de424d802a46fa10bc015222d07ce00a90ac83e300542bf4121802a04820b2c01502c907be00a907281e3005407841ed802a40ca014c015005107a600a84fe83cb0b6494191350a7d078e1be924e838f16dc22583ce838b1bf445b41b7807a368c0ed8d76836b061438e41a58d6e19720bac2d90b4d050e1f38386825f0bb453c412d811a3642071c0e3042d04a62db8c94824f0dec346412588724eea064c5ef276d02a605b8a0e812700540f5865b012501ee23d929a805f1adc955402589164df200dc2c90e51004e09793088017065c96c4003800615ac01281bd1dfa006c093807b005e00947248f3100160da445d400b804a3c2c00581bf1e220ae415b865b03da07bc00d81271e62004c724807b0192000c869812506d2250c0cf80a8805f196c01281bd0fe601ec43b802f10c90326104801b8036000c00981291be2002c012865b037e06f443b82a9115a032409688cc8193200c094401b8252200c0018013025201ec6f8801b10ae22ec1d688c9236a0ab401281bd157e04549b6401b8026000c09486cb00f6050c0ba8ccb0006004c6f8801b050e002c01280130006196c0df81bd042a41847b3873303861c9c97283b310da032443941758026000c09481a5195237c400580250cb606fc0de886f0552070c37588a68287002c0098003025237c4012865b037e06f43f882a910061fd43fc812d83861baa012c025024e000c0098573041a08240df8f4121a604940a182c9025a030c0b4817512b20e844a3417592aa250c1d3893282d30234385414391e2236c1d688ec825b22b445583ad1139049e00a8003002615cc27d84e909ee13c48118769093e4712092c90d11fe0eb4485402f8026000c1d6802e819310d48da402fa1a621ca012c02f004a06fc0018f410ffa23c42b983b111b50096001801302521b2c6658129004a032443b814310062332064c129004a196c0df81bd01921fc440187f9042a049a064c013000604a40d28ca9004a15cc0648803076222ea064c65b0102000c0098df1050e0b8c10a80c9024a050c43d886f10ca04b41d6872b10e61a144364143842a196c0df81bd024f070c77c41258cb6020400180131be20a1c0b48125038641b438c8266824b103c43d40c98bd6049400080c8824b196c32682b503e221ba064c5eb0d72196c2bd82e30d221cb438d87d30ff500963fa88ad000615cc00dc3b11139004e41980c9037e000c7a0865b037a009400987fd02862064092812700361fc43cb82cf0fea1d7c20787f9103a070c29c8d191ec9049e32d8013024e050e009820b0369049632d801303d620141084013841a08240648003225a06fc7a080130286119c24b87b30cfa049447f894711b624fc49b8ce305961cfc7968f390dfe0fdc0a7414383620acc0014125802a03241048003225a1b240df8f4109f613a427b84f10ed2050c09290ed0192000c36481bf0cfa096412f810d2365050e00186c9002643b472487b31845009606481432126009404d84f1041605d400d87970ffe41a20bac003028615cc10587fb10ed050e04d81b4804b026c01281b48253196c093c1eb0421049609288d505aa2252092c2cb059e225a012c65b0102032484982870f9e082c01282cf115a21544018129038641b438b872704da358c4514025800606fc7a087cf004a200c4594025800606fc7a08859112a196c01281bd0026) (ReplayFast.packedGroup 6 0x156e2ad80cc8d770ebc50b46098d721aec63546078e2e181c7e786091f8d181e303860b1f911c7e0d0815a8e3b405c7e283f31d951c6e1a686388e3303ec083807c8e2f3e5c7ca86051f211c4e2968dfe84f7070401e830304f613740f447118d3a1a4c31c445f88be2e2a387c22100511c360d087708e1319dc1bb453b8a0a14ea030c0fd00f900fe01f851900c11c1e07f811100f9091e1238f38862f0c5c02346fda48618f4287834c8df70e7c03e46f9816e00a2128c12b0c920942379c1ed20a51bc6354869b0c7505ae0b58b748ddf2fd41d58bfe8d4f17ac35346ed860608ba2a4c1c904d614842a4445b88b61bb22ccc59925a51bb62ad836088b311640da46eb83861adc1478af305ed1ba64db83a91619078614781c303c11b9e32981408dcb243c2a54353827a0d4c03b46dd96e62da41d38b708db7121c2368a948d5f04ec09b80288d5701d41af46a783860a4c82246a1849a0292344c17b22551a1617480eb00f9197692285ba8c9b034c06d8092811706a4045807c857b0af474d41e183c21c3483346418dc64e22317cb17136e2c543718d648c470a7c9874179843605e230bc6c9092e135a037c48d00dd183e0d680ed263117760f985cd812607fa02ac05500a201f22e5d26b079501ae17582e900d600f22d2c5f3086e18ea2d1c5a30b4a3ba41f88ed68b4b0f641ed8ede8b473b9c779459b8caa19fa2a9c64b05a61402148d38d0bb5015e5728ad916ea0a4456d4005800a015a225c0050895145e00285dc89cf001427344fd800a267a047c005011d13760028552898b001467944c3800a36c2260c0051b2512fe002862e896b00149144171800a05c2218c0050ef910b6002878e81df001407743ff800a4d021efc0051ea50efe0028d5c876b00149514325800a0c921c1c00527890dde002931a86df00149d7436b800a43421a4c005278d0d1e00291e4865b0014826432b800a36fa190c00522b50c6e002859a862b00143204303800a1c1a180c00519d502f600280bc8097001402541fd800a07f2120c005216d078e00287de83270014845418d800a185a067c005207d02ce00280b2819b0014357407d800a064a037c6b12551017e0cb82cb0eda435a022c19705aa4f040054043853610a450f4041869a18ea019c00500ae0cea004d1a30c99001e27685b322220a12002c0330656131402080071a5201f491f832106e600c43078da10982078c0048d891b3609046c7831507fe01bc1c28745000a1b7418184dd069100ce0038d4a8013001c190824107a6366a003c18d00860c841f08009098a0104003923f006637ac6b88dda80670c84019837306ca34e2019c0450642010c1f0803300be0c543a786fb019e03346f140cf80be0c84019804307c20c543a786fb019a0c8402183e100660c543a286dd008a001c2628041247e37541c28f7d1b5d01163448006808700246ab8dac80130c8407186ab0642141c00440078c1e368493f80068013017c42f40079b1e0c840198da706de0c6c3a280050082001c0238376800f33d419080331b4e0dbc18d87470ece1d2c3db87450dba0014282843106d6017c691830114260e146d6832d0b4a001c00480450086172c4ea85cd068e033c29c86f907690dbe190837306ca063469c436b897e131458a8b0d074e0ea458b820d136d0cae0858040864301043078da11b0600dc3d94191841a32720c6c60f24fe36820c3cb7116d20e9c1d48b73041a271a0bfc4ed09ca151a0b5cb71084e2db2035cba703862cfa020c041050e06340bf811f00820a1c0c6817f20ca05ac3018d0d00be352c120806b1b4e18a48f78dad1b0616941ef87c082d712fc35381871b4e05ac0c88d4b24a64d720c8c041050e145a0c3c041050e06340bf811700d714cc63c40419af2064469480411b0601ac03e80c7065501066948d0d032235e43078da1097e05fc0c384c1021a0c846d3816b1b1201041b585071b5a19f46a74321821a352c188832086d7027c1b987dc8657183c5168da08643017c6c1850510be365485c925f1b5a038c6ba41918322366a120cd9524a6352a0c8cd7900be12fc2618bdd05561512071c507048102b627685e08107448427e406b897e130c31a843a80bf01ac02f82350c1e368433e836b1b6616c45dc406b80be1b94374405f9b5a35f4124836b0dd606446c182491a961a146ba86e90dce020c3a2800500d635b4292826f2176017a041c6e923ce0424686406b84921b9c37584c500be48fc36d8d8880bf343437581911b0600b41ef82490d0a35d467a85a306de1ba431184bf098612d4694865d23ce1d143a7874b000a1dac377878b0642348c6b686a1008210b4137896117660efc1958cc300d6017c2f580ad01c6020c0ce8382832309246a586e90c4634a4084865d00fa0f540c846eb9b2a0dbe1dc90b924a60dba374c6231af11a163118d7d047e08f46d68d790d0a04346a5468586d618ac3428d9a864300fc04f805e83233434694860f1b4206440bf84c506420de40b580a51b1e362404f923c8dcf188c32e46e5846a18ac8f9915e8d4336541ff8d228c471b9c37483010d120a1c35080c70c451a8614386a7031a1b9414086a1030e1d246a546e5850e06340bf86e502351ba61438623050e1a9c0c681c105061b94373cdad048a35f206fc03501bd1b963ac8d75046e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23363c183768ab715642ad48cb957226a41d98ab6918b26c457183b315c1197e462865e91932c9c59483b31375231e69f838e918b280c50483a918f9230e6898f3691832e145c189cb074e273a45fcb8117120e9c5c548bda49a48642c48168917729b41c741fd82e228ac0fe48b986921d3a064c0c903e620b245bd139189d22d643083b3074e274c4f348b396fe27241d98b7c868b13841a243dfa1f20f7a011c4e3004522c63258788915f3bd46e983f3202522b6362871a91571b1433f476385d21d8a454c56f1059229e2b085f9114b030c26048a38a7a0f022fec5fd2221228658d8af1162a154c51e44e389d6138c2a343f79fd63bb41fb9010913f120423f8a9c8cbf197c503489da6724364447489b8d3a1a4c31b4897873a1a9434f85bd056922569168c3687b30f64803489395ea2c041668b2c91232c0459682d91481223e7e58a96911b0b645df488b990e28141d98c88905b1b14416488994e22af41668a7e910f2abc4d683a91595221615a839c91072c2c61d853918711a66018869891033fcc1fa8fee90ff4264120487da50a10ca43dc4f319b521b65ef8aa50a7224aa1a5c26f060621b20f3c1e7206e0d2a426c48d254906e621281b8804f11cc013430982f60c221d0c00307410c960d08324835f000c0d746cb890a2132322c4850c8906ce35e81b28803000c20042238cb2088a045c2eb0115188e07586228b371b2c2cd47ff8b721ffa43cc5650aba000c0f442418382090225dc4bb202921de0ca8edc90eb0b6c6e8487388ea36ea438c1991aa921be06093b48bff17fc93b486d8ace000c1c581f10a6112262448ace90d720dc4268ab690d3343c7d04867a0a20734957486390c63aec1eb8f9a86cb0d9478643fd87fa2e6c1498c1c90c70f4c1f68ebc90c3218443182d705b2296a1bac23f1e2d0dc600182170e3d0d9e1ba83711cd90c1e1b383068e970f743a58fe690cb341c78f486396c20b6c5424861959e30a416a8b9490ab0b7c60f82db14fd1c8635887208f871f0c42a83751cc9217e5958ae91601217605f807c8447088c874485b8006093242cca3d16360b6457e48578d9a18e2428c0d30235213e428884e90ab1f0c7cf485390a621545b082cf178521566a282d516a9214e5428d4514e5214656882d905962bea427ca4b178a28ea426c48b091e334a3c4c1970d6e1e22425ca9718da2ff45e8805f8d7a017a424cd471d1a0dcc7f4406b80d62c5221fc43f169d211e00d8d2a905f20bc852484585962f5a421cafd166e070c5cc48419682070c5d54749a1361d2486a85a2906f131c8d08836907f2c3c2148b18907b131c5ee483b94aa2d6c16c8b76907302f426248378ee611fc2408aa8906b17cc53a47458e8a0332419d305045520c667c81a900aa022c0e9482f8d3a1d12416c34d0f0a19c4066435b80ea0d6a415c05503a520a62d7825e8efb04d43be4827904a44240d4806500ce042c1d042f7832e0bda412c1a90d0a028c24f871e90470ddc8af4821852a0a6c5ba446381b2118a003c5bb000e0f3240fce1f1d0e3d623bec185036a04cc3be47cb83460292178c5e90d7a0bc43e58ce6903b3c7479b81df1c39206e78e8efd03b63cda40cc6bd05e1205e06d80d30051205605e83cc826f04dc13648138d0a01d413646af85ce1aba408c3870be20a32407c1c103a2090601e8240901735fc1b98d2484cf37f440540618352028c1338060901b112c3b5480ba29a46dc19b45c780724eaa281c5c719ed00fe281803e90132c6c58a848714791abe3578706900f000c0b08163006a0e7a078d1af148101de0c0807701e1201612f880387960f02400d32f02311ffe15f80bf04651ff617480f1005201f405f82848ff7143c3ef47f9827a1aaa3fbc23304ad021604292048f93308c3e48e4a8feb097c87382328fe3121c54847efa35a4a3466647ed9c760dd41b88e4a867f442483c9083067d0d9e1ba836706e239d23aac21b0ea91fae3238c97190e11d45514647956a191a3f4c7e9147e11f452047e989024b8a3f3cc1116151f7e1bb85da83db2c2c0f68b3887bf0f7c94f81e88e7b1cf460e47dd8bf614c23e7c1db1dfd1f2661193428f870dc41b98e688f8332341528c05153e322c8468c868db70b9c03e405795ca015a25cc4b90db64bec54e47b188d22b222a8d1f10c7100fe0ee803e870b138427685da86cb3c0c7a380471e9501c61b280478aa201c41c287b1008d1ef622984ac83db070c5d040b383da00a4059811a8f732c2c5f9828f04d62e823dbcb0b16722fcc61b81e117411eb65be8a1f16b91eae83384f58f9613d2144cadd15fa0a2457347a996222c3c2118b1480af015c5ba829b16911e5e1bb830304bd11266198c3d16ce2fcc61d8449186d1e4e2fc911e8cd70fdc33546138d72184a15bc0db056d1e3e35286970c751e2e291929e8f0b0d3431b4781890e2a0a3bec4dd0cc11dc61bb9190867f001419f476d870614f21a8c3510e151dae002833c8ed301540e747678bd61e123b1c5f901991d7e00283388eab0a7c88f474f848207523a5c3f30b451d262d183f721351d1e2aa865903d11d1666e85fb03d11cf655d8cd1251a3362399c0bd0a791cb639683f307ea3e8a396cf9f07ee3ec2395c3f11d811ca66688cd9090e2aea38bcad308fe2b322fcc5fd0bf207a235dca030d75) (ReplayFast.packedGroup 6 0x43c07e800304220bac3f987df0a1e06ec2e9867d080219c42b0867708561d140f1844b17ba023c18383648fbf084417585730ae21b643ef88878b1a474a3f9c25f0cba0f049c5919b20f624ea064c109110e03f408781150192019c10180a300ca47841d087f3116a22ee5b98b67075a2dc245ac3a1000622d445d867d0ac223044c0880b860e1fe4405807c93032fcc61b8a8d09020b5479a48c198a631441d68c30916b0af459d905b216221c61e08c53075a31423f9c2870ae61cb43f98b6b16e22d6c5bb8a5507de16fc43847f38e5a1fcc1f78d43177216c446088b48fe72cf45d187f3161d03264438115055e000c10882eb130215bc2b9856101920d343158599215625f43ea84c1060e2d9a4c0c115130225f44c1cb7316e20ecc4e34981995e42ec480c93b23a5221e104820124f20ab48f08115130215cc4438209040226042b0856f05f60b94001897d23fe178486d867102c616bc30e890117ba21224c0c57d12de25f44688b4b15ba2cd40e18f8092fb0af482d83c112f3314c4fa83b318a125ae47c8f5887b70f6c7f0465d8cba482a4b2c0251cc113be33f859b0b7208b2047c5570faa023c27748b3889607a2443c887116524ce79a8e9b028e3922336ccc70cda334a480c2a9041224040b582bd0afa47fc2b983e9111524067998d371196240472848298b7620a41e648c191de3cb245acddf1e65221e49989d090bf217446088b505b6221a192c1cb0649204610d87550d3a43a2373cc07158e2a8a192c0eb064a417a232c1d1048219540e0803d03a2073c3b48241002e006437341df83be3d72144c2371ae500b62ce820b08ca00b44be826b1c320a22232c97d000616742af86fd087225e44088421041600b4135828912ca25aa1e1c3c308c900b62ce856d00590ff61fe885e92ff1d1421d497d8ada1674001820b0abe159c4b69357005925ee57f8b1f164228fc58e82d921b125e62ce8e1892ef20dc6d58c9e92eb2c6c4398b1292e329ec5fd8bf910e6300a019c1ad271d0016002807d00660244014496d8bf207223b3cafd16322b9c58d8a3d0ece2c3a4b5cafd10b220249b8496997e630ec02fca8d00be2f2a4b3cbf3186227c461d8c3303722d9a4b2c0d90a4d1dae2408a1e82830cf43b580170281258e19b833909d640f24b0ca7f182e11ec60f495f8a7a324a12dc19d0d6a27b412d495d8eae12a241dc19d04b51cb648c883a8e571cb475d872b1d8914ee039835e805b3864432820d0b2200b44dc4077831201da016c95d005a027c7148d031c4d00b67048e65005a14ec72b495d9c56027c735495b80e601f229dc5191cd614ec73248798e1219c4225887892b332dc922932092af2c0450f8b268e1f4b4438790e892ab4b448748221058e00a40c0818300b5254e102914c921324245b545a98b523eba4a8c383078d253e3da891b085223a2031c25900c609824a6cbfd053631b24a5c82115fa2b7414b8b188edb12ac3b6830a91d329dc4744949936e2c341d58b16928f2c6c88e8b12928b0904415427fa21609fa417c745105e193c32990be8c3b03b43a283df0d4a187458446d583561b5483846e98dd22c524a1c17b212125064d989bc90432084600829916b524fe19081e8850717e4141493b8b1a24ea49ecb0b136e0ebc58a493b812e07fa49cc017028201520ecce2103b23c1249bc3eb07da3b12071cec31f423ecc0718f86926b1d2c118493387620eb44e7492f925e12ca498c2b5072d24be872816280e324bc49881451d3a3a8474f80711d2924c67278e4b1c8a01c4726492f9c860514749492d909e276c481853911d124ae55b8c1905962f8a3d8c30d08fe1ec248ecb55059a2e52474c8e9178e0b4c6164919923a300c16d8a7a8d33246462845079afe1a642838da88d3335fc69286991add24a616b8cd28b430fb41eb8f3c87d3405c2d083e91f59168680b8fbd0b411c7638e8fb6924f0f941f38f44924b07e41424923987a2fcc16c8a8c91fb300429c8bfe911330dc50f8bf28f6b23f444487b5183d248661f8c55161e314c5fb857909f1247e58d8afd059a2bc248ec2d705aa2a72471c8e30679246650f8bf6922f21c45484915a6720b5444745a79826169c90442d197860b446144911a48a12b2486d1d9272e2dda485cb6716e60e8c5b4490996de2ddc5ad8b6d14aa13ee1dd84fa920f2fdc62b82d915212416287856b0b2e167c3ef4903909e276c29c8a7692030514752401b803604bc5e048ff876232d247ed217111123ee5ed93688d1b27a43468c1890bb217447d8a2f075632e247dc3a70766286a47cc73d17de14e415248f7804a2ada47acf2f1e163cb477e80711e6123ce7a2823f1e2522a62b088a891e33d1479f83d51e790af66cc82bc91df0fb41e98ec891db1df40ad48eb9f6a0da473648e791ce39e40a48e4091d329dc54448e78296051476d48e58d2e07fa471d0990895238633b86710ec5237e663846d198123761cc86e30b0a34722d3c4e50b4d236e354869b0c6d21765198ced075232f23a5c0bb10b91d26354869b0c7d168e5738d6916310fd63a485a307ea1d2a46cc6cf0d92177a46bc6cf1945235632a83208c731aa434d863891a70734220445988b220e236dd2eb0b6202fe05f80bb0db608b2468cb7515ba14e45b948cf8ab60d7a457c6c50c71220677a88af1101)) (q (ReplayFast.packedGroup 6 0x1da20e1c2310386191c50f8c1b075a30120e1cc87176e2adc5a381c312c908c68849042804b49140124229803601840608573053e043412f865d0202044c114821105d6222c1188b9d03ee12d43ff867f0d2a4d72118c08f060d08865938b29075a2c72060c229003610840308287021a4e6412f80c1164608c2060c28708420a94003810d00761b640aa829f0226030410882212472043a110c29f00064db43da82e704460884219824d096a1ffc2258954818315c4086829f00060bac19781f903ee1e5c25a80c108650cbe001936d0f6a088c11085dc846323e41128f5c84530aac00d422590d61dca09cc7ef2491006e2108061000e0a1c19782af021a00ec0b1801b0ae6169c15e86f5044a055409c4225964e1fa44ab41398fc6169c0868163022603ac001936d1c7608942188647248a410c09c845d0462023c11482108863306416a8ab68453044c11486a0844b1954329864710a5006e086816308420a1c152873d00362d7c5c48b8d211a296200dc287021a058c210873d0db22fbc15282af05d2000c15e86f504e2168428490cf256e0c842188643096a006c108893b0a0d006e842824d044a006c32783a7181a14dc656464f983214dc669432f8842018400382870c6618d408982a7021a058c5b582bd065e19fc27ec69f0d46195427e432f854a0af42d0832f021e07e40fb874b0dd9169e5c48b8b075a2de22d0d36d1c760b7e00d886105be49143c08c1e80c30aa4030459b8d3a1a943a24459849e19741fa4375a29a07443b493790a5a06040c18459083d0186104806113050d9623e8471171d08b608683f480c3103c030820105f6082417c82e5000e000c151836506ea15bc2b0867f0b361a7c327822d057a21744178bdc86eb0d9415182e510f62c8c38784ef057a03e41ba885d01064d421bac003119216849b683750b4e05848108131042e016c19991d286eb0dd433644ef8bca08bc073811886cb0a8c086836509de0af230bc1632166359a030c20105f6082417c82e5000e15cc151840f0c2e117c030870f118a152c041c663103d0186151840f16ea117c210810d118a058c1fa905b00c2020c29c81551101020e5c98a5d172e020c5ab4617881e0a8c2b9820105f6082417c82e5000e0d9430b870f0a9615cc3be8b3326a23d6a3bec6630b411c3e0e88769039e4de429684ed21461df43f04663924e38ea30bc209081e23242a5800705ca0be410482fb040215cc151840f06ca168430b914d03a214b48c28bdc8c2f15cc001936d0b4e058c0b08135205a4084098821700b62f741998c0e8b4f38ec4658729029618122d0c85d021e207a1b2c10d02c60af432e83f511960d9416d8932894b2ccc7ad43759c764db4331804686cb334c51283b319ad07761ba8f34821f07443b480c18ffe090205ed245231901c6060937a80c343a4160810d0cb24a1c1fa40479c4a3d840ee8f08800f001c030810f022a011c33e867709ad011e0038061021e045425282ab1de20a7c084850f03760e142ed921106c6456485d85ab2142429405e921909aa33fc1b280710b42011a038c8ef00e20a72252c8d9211106be51b8a43148a105451c4007822a043c07e810900c2000c003829f0556097c32e83c1017a12940519041220e4f4c34d82b3035e12c2252cef1053e0454087904f04220bac9c5809703c61d2c60986170b4d02f6778800322b215cc05e820300ce01948f09041220e1a54349837d214a1c3c45e87b511e902f677882110f6e466c9c54007822a043c084806110e2001c1758203017a1c7c0b191a521ce04d42529159030621ec49a83cd057a0f045af89cd171a2de45a98b8703360b348ce40bd80c221c40038203022a042400180bd11c222d495c854b055e23445ba83f711021ff4212867b0ade158433a8b6d26521d8a470c57316d61ff639683ee817b042408a806110e2001c15e87e30782080c95c86f512764e2a003c115021e03f408480030422028c033806515564ae4820910727a60abc34a86970d36119c34282b3096204b43fe88c1078202f400348c196be29645c68b87032e0b7c89c47fd855e000c15e85bb04de0f043fe813b272e24823f1c5bb248a1f8a45acb79139a0ec45c54871822a421c03042199ea23c347a582191e29181672a86051ca5011e7568eb71daa011c769485f86da3d3a1bac3751ebd2176799823f9eb608fc78a480ba14a1f7e34e86a50d521d12355c5570d5502fe05f822e8f6f0bac0018b9d26c624ec008924d1c1617ec27084eb214a20a432e825f070a19dc329861c8f4f466c346cb9d127503268cd910b1275018606482a3021e0a9c07e8109053e0ba400185c300ce028c03280610d0a0acc091868d0ae6158445d88c109561fe41838c3b17e630dc54682d50f4d1a364b785df0e5a12e42568fcc8b87000c108868d0ade15cc2b085f91176170c86d892511c11a3610885df1306170e15e86f51201141e2ef885d14321a3442f88cb0b86079476881471ce5078e49d8b9d1b85032608480c905524ee41558115021e03f402e8003050e078c0338203014601948f085070fbe06ec33e85611016220c3db47df84be19744388c908a0f06bc05185730ae2141c2ed92110b5642945ee8d3712d5141e1b181af00ce026c001825f0a0e1d2c159807d04da12b403a93aa83c7032415482ab022a) (ReplayFast.packedGroup 6 0x3f52030c01b0f760184078813901821f8c0a1c2d10285030612784590436201415080c120de461a09cc1390fc608b209cc24f046103c6030801b01e2441c08683f5057a0a94486822916ee123452a40f18036097c0d6810d09a9030607881dd125a03041f283e71fe503c6110892d201a404c1f58fee818340441f88fea817b4db44a440b9853a1234054c8451805020e0ea8e3b109e3cd2030c01b0d9219fc34f86a30ca606b426b810d086a25441fa402583c6084200dc00700c2006c05c8083047e03c43f1802502c640b481080c7016e02a405e80c1050a117c2db84c323120d9c153826f0a864db47b984a48183412481a40bd84260a1c60c8ccf1712334c29b92590e761c8c393824b19a2347c661917f06c902a60b180a9016e408481687e30006451409c91891ace1bd482384ed0b72068406b867f02c21a5c1cf81ff00b60cfc1084025810603c43f18213047e02e400d8061050e0c3401282df0182117c0f780bd12c2237c833873b0e4e45fc5da846d177507be15384f51e65030616f8214804b020c07887e3047e02e400d8061000e15cc01287e90c8e4914329918d208622ac174826f208e05dc0c189350a8620f440f4025956e03040128c8681e308fc04180b90036018418f8e770342058409a81ef01e20a14264885c850b2e342368b8681e30a1c60c8ccf171203c46698be31992496432587370c9e1cbc668906106c907be001831f02c6035c0d08161073e04d409880d1204240b411f80830172006c03080070ade15cc2b0902307b20f6c42e8285069a22ac68b84df03dd0a1615785f9050a072c2818bdc87b72e1c2358b7887b32e24218932d190d0d9e9ce8c1f05922f9a18fc23f010602e400d8061061a217418f82df099208561438c19199e334c55b925908f61cdc664872f248a2f8c32591b90c9e08546688365854e2eda18fc0b9010608fc186801b10ba01842b98f4109920302186cb8914b212142438b790ae62e3211fc0830172006c030823f0fc60b4618f82d107e20f6a168c31f07b23fb211fc1dd047e0c3473b81a102c204d4168857301e211a423f8b9085a30d945bd846916f908fe493823e82731b1445591450d3e0efa078c4b505a20b5c1648bec810702e400d8061000e000c143829f05564e6404180f1049e197465d90a306ce089439485710ac6109c2ee84f502710d9e2b990b52086191c06040f181064e64155829f0172006c030800700060a1c12f80f906ce089407886d90e5215c42b18427027213d423e87b505ce0a942ee44f58cda121c348447d9af6000c2cd841d065e41bc9b6442781e2089460c8ccf0a0e2adc27c91ad0af215ec6648ca7168e0d3c0f143678ae63d0406084c91a8e2a7c6028bd905963cca060c92b06ce321a041d39905560a7c05c801b00c2001c143823103ba116407c80830182120423f87b115161c5c53592451206419c21484f481070774001856f0ae615847a08aa7010611f4240842914fa21b43d58a6481072a9c58186e70106122c56084251a8d04e679987b5248a04e44b040f181e22c9a1efc64711ee1faa0eec1dd07ca0f9c7dd41dd9f920fc47db40b98036018400380b907be109c0ee84fd0b423cd230bc5b9196d168642a8163205a40842db84c32312224c153826f0a8638ea27ec42703ba1f8c22f84fd0dea3d5c7b98e3b0a8616dc79a85a1086116de0d0861689fb0a9c36284fd115516867ab869105aa16da22fccfd208e0aba218cc1908620b248a28be2884f117c84288be87bf02e400d8061000e0a1c14f82ab27323cd42d0824f0cba32ec85184270f6a141c16383df0d3a4294336869105b216da213d399000615bc2b98561216a2f9449583df084e177464183ad19891776076841b0b4f1a542cd45a1800e006c05c8f3527320aac03085a10f6a141c15290e905821a748528f570cda169c2dbcc1d084e30522d3c2d92212232a2d0c25f000e006c05c8f3527320aac03080030ade15847a08be512563d5c21385a1156630541658be08b4303e414f832f05564ee471d883e8a6f24a460c450798322adc16c8cd287bf3a3450f8eeb028a29fa05cc01b0006050c1ef8163017206849cc80d702c21f8c09a839f03ba42fc1e485b3230a0ccc36e44b5923a2d821efc01b02860a94110806107be12d43f18a51025e077421f44b5854a0aac4a78f5687bf006c0a18061000e15bc2b9856107be12d43f181dd117512d60a182a50442000c14f82ab046203e47ab842308522f7c25a808317d62b0c1658c24896b0eb452443df8036050c152822100c20a1c42982ab0462031c4254083865e020c3c590ce865f07045ce803d083a1a541ef42a5a48a16ec152414392e6050c7f883d3201508867e28fcd07d63ee200dc01b021a058c1fa82310fc60af4110830d861a11f4240847f14ae15cc52f430d94b612342458b950ae62df2110c01b021a0fd411887e3054a0af40b1842100c20a1c1148221150e287c5298b4f05a60eb45b2857316b90a9687482c10b6e4a1a110c22110c108c614f845904bd08a66788ecc844304341108633115610dc34f86a30ca62542110c2210cba097c1574221853e1f8c7a088531e69070e3f5847109162b12060c91b248a0c3456784731589006e2108061000e0a1c00d80c10ae60884089829f021a4e6412f865d0452080c0e192392212))) (q (q (ReplayFast.packedGroup 6 0x41416788db1136115c10888a922121da41639189121a4db456e8b0f1e7221741f58f2c825b000c2b785730ac219ec0968bdd10ba07bc9649188825b1f7c20d401d8086035400d84670842043400e8201055e10e415f410f889a0ffa00ec273087210d400d84cd022604340aa84210086035400382d105ca0824150812d057a1f8c08781e521f6125400e8b1915aa2b9c5878b17162228f45898b1b05c615ec2f586b9257504b64688add16ea2dcc59a8b4b025a2db2150c57321a6119415042d184e610e4167c04301aa0aba152c2a50fc6243415e8e7323fa38c215fc287063e1f8c15e832e84e709cc003810d0076044c02180d50036000c15f82e504120bec207892f0876260c2b885630fbe0af43f191d326ba0cc4199843307420c0c2568395248a20ca15fc273022604340aa84210086035400d8467000e0844052874d2212476c3b482bf063d09ce00d867b0ae6044c08681550842010c06a8467000e0a1c16782e50412103c21d898306ea09ca167c69911760af43f188fa857f0a943f182bd15ba47449b6401d821a00720f2c1e5067d0a8619f8273857a1f8c0f2cc9103ca26dc1d88b1683cb4db4334837303c907ee186811883cf0f4c1f58f54836323cc796413d8a1237ca021c2a70362080409e82e901aa006c00380eb008606b408c81e7035a410433d8364808706c410080d501d6080c09e82e900360a1c2e180c70086079e06b80d101260c32021c20103d6010c259896f0e5a12b41b1837d1f823e0c21e81e68087080c1008467000615bc2b985610cea19ec15084ab248a010a0d8c2a303f604f406a801b000e08440d882a704e64f4c1b24273857e03ac0ab811883f707ec153854a83f7001c10881fb22120afa0fdc0d5027a0b44108801b08ce001c14382a7210a2f7436e869910ba1bd440f8b15122a227209ec0d5059e080416f84350036133c101813d09461264869887b04420f1c153896f021a3dd4873890c827b0354167820105be10d400d84cf040605541748007021a00ec1b3862103f61cb409e80bd927602f209ec2e900060a1c0fb826f039609cc15e807d027a24220fdc573092e13040fd858d07fe493c47d87c918610d9e06a810d059e08041b282cf05be10d400d84cd099e080c17480030ade158433a84970bf203340fd858d07fe23ec9c542df854e0b7a186c15902ae01f216fc2cf04060b7c07a820101aa04342e142cf861a0b7c8aa82a700360c3416f84cd01aa001c001810d042244247548827059e0d964b7872d1e710b3e17480030ade15cc2b08675092e42d42fc80cd12161e0c1e392cf179a23ec1678920861b10d4186401da6da00745b58c5705b62a4219fcb73138e0ec45b3430d8546035400d800706190c7e143831e865f2d6c50f8b70861b08442108467050e0434842830d08120c7e47d8698861b415c3f182bd0db90b7e153843a85a317fc1529046857f000c412821084630b5c1e841e59e8a092474e41938482163a06ac2a901a904b635c86a681ab006c06a819306fa04b4108903b2715068e61f83ab13e904b69dc801b0326001c00181a30ac615c42b981e501aa08c415f84571ab604b49b342bf800e442499782d123663aa434982c7057d0b4636c84ad17ba4d4414f92450f6a11f20c9c19301aa0882150c21105d6119c255869917ba17749a687448327079406a801b000e000c14381a320f20b442b786750cf6030c150819307690b4625984b11ab63aa492282bf8f6a2482150c4670ade158433a867b01864f4c3a2878517ba1a62142c9e913520b2c4f041e581aa006c003842103ca15cc1be80030462128c0d1824b842240ec8e94231850e119c5488bf70d32315c4838197092a22da0f2c0d5000e000c0f281a30441079606a801b08ce0a1c0f284b1248a1ed45488bf718ae22c45e741e581aa0794110cc5318620ec44fa41e5803619ec33a85610ade001c001820303ca41e488480c3042a18843ef843b021a044c842832b092e493c4a887c919210856174856f114d035615580d48347068c1c680a483cb41e445240d583ca085400d800700060a1c14f8231049e036406d80d301f2041411086a104220bac32685cd00fa1a9434b869f0b16422406a84ad086611342de422181b2031c23385730cf63d04844804392d2212c59d9349075a010c63841e5842a006c14f824b044215c42b1837d046203640f2423184be19741e041e5853e2e740e0803d08ce000c14380c7049e034c07c8105065e08c484484950d261a5c87483971272073c10181dd146217047ad92f3084a0794549423188ce12b45ee92451eb63ccc118884a84430a1c00d8215053e1f945ce824b038200f42338345145607540e8801700a2080c8cd87f3015e031c06c8105096201f4922886f12d20a14475892d04410a161b98bbc84972e7433a867b048242240e88203047f466c8e94231943e23a42e08c0281ab12cc906815901aa01f2116c85f1ca903561c680d5042108a604f8d0a84433f741b48e7a842b0a7c086825f0cba23ea0f7d1890c2e17920f1c07d057e24d20eeca0118e60eac625402194020ec4639401b803600840ee901883a721fc0e941dda726008600d910702aa006c3dd802080c3381471d402180c2006c010890f120e04e662a8c53161e14e479b40218042006a078cc57152211ec62740c18706) (ReplayFast.packedGroup 6 0x2c4c2378a3c86d31dfc1b444878b824952242c4dd1165031626e80c488fb1b448384171802a0d340b8401d8cee19c42b0850f0f2625b42d8801c88ef182c37042b987a63a8a00dc6950035002615c800915462b3c23b8ac484f709ec3c94479869a215a238c17b0312193408d446d93b6246c1d983e688d7344413041df83be3882232c59d0df909167938f35048a3d7a1c7ccab14460eac66a41bb83760e3c312861909b908b6116812e88bb465412342b98c8a0ae2171c1bd05c50a261448d7688b7162c469445980ea116a0dfc1bf0df10b260d4881284a311ec128427b837e09ea15dc2c90575115e17084ba889b219c935443f8bee42fa218c24724c608ea0a5cc931fca076c75741498802052c0a48e3e884f0e7c0b044019d723e4c0a38e62850302dc9318617045501de03b828087e31b2424b865084931aac4ad8c12848f09241f882471d350fc612282431d55092678e8f2b04923a621f7c6950fbd0f7688881c886cf359c1b343d9833a4a9a1dec747058d0d9e11d812f0c0e2dd215cd2ed06cd0a961ec82a522b20f7a152c3d925720f7c2b9800706fe0dec1ec851107ca43f4191869305721cb44b782a51f9a3f0c768845d07ba03c215cc00707be0dfc2b9837b053e009415c938b077a07742468f34857315cc1de81dd04320ae416c83e987562fd21f3d3251346278c16589ae87cb001c1ef837f06f6171a1efd10f000d0f6e0c786ad0e150f660038511063a0dec12543d18e160e642c4833c8787060c3fc8398859f40ec8a682ce877b269c54c83ab151d0ed66ce81471a910eb6061839c872b12b41c043518052030c1a8438d98a614e462a43759ab21d7a1b7c6c921d90da6530912315010d9e64f847919d10d963388677076907960f2901d07620eb44fd4337866e2a34618847518690cde19b8c4f08f22a4219bc47109162a52197c72d121a069c25190b2849f093c3ab432b87de0af45b5431f921a25bc7ba40c18796030412f42fba03622541d6935485f3491405442e38ce219dc2e9801c85bf2d445ad82cb14a9070e32381c307bd0b465bb8b5b16e24a3452a42cf87320e5c04a8e3281ab197c35d80d4857f429435485dc853b01cc057426785d20cdc133836f1bfa0ce4276805303c508b6850919081530a74054822d11190ae64f282d9134d08b615882d3053908665ff8c7305b22a620f7c22d1e89064e63a82db153505669a58f2c825f0564528812f108d0566097843f14a104e64db8b1707662c5206ac8ff142a0e8c50b401380261fd2062c1930199030e0488514817b0b245374043856a010a05cc39d0122304a041cbf305aa2a3200dc6970a61001e05c840f000e006c05c80c30c5a18ac30d86270a1e16fc0418cff017a32bc6a18bb90b5a428495c80c50076000c09c81a101a904e600184ad21460f0a062c90d0f5e03140ab81591e660a9c852832b26da1ea2062c7e1054e42940ea936d0f52228205ec2ab0171020e003801b0172030c31685bf050e349c1558d4317724284486808302c602f41f4871c817b31445fb891718ad020e850890d195e18b469386270c561ebc1bb808320421f2c10881f90179020e48687e1054e0754041936d1011030e00d80b90c5a001c3158003018619f46938573186e22546f3830f13e241e445440c3803619c405c86270006158400a82410cfa15cc31580070fda18b46938b3a8173006c00380c3018a06ec2b1857d0a1e176c850838520d2177c12a82352422436c0f78003017233fc10c90890271086610c8f3283df1b6401d8003017233fc26880d585720462062c0c30036143c00185730ac219f43388677018a0b9410484d301aa21240f2d01f1871035630e8bdc818b006c28790db000e0354062413990162f7206ac5ab0ba613b43d7870903ca07ba062c01b0cee030c33e850f0ce215cc00380030bc210ac12a81630482134c2a58b3b103e4db471d806109922a5a061c01b0186177c154801b0186001c28790db0bbe48441c281bb04aa41a42ed90a101aa1ebc1bb813921f600ec00180b9099e031410881f9017a2bbc14e892d14d219a209cc03b0006044c06288870421035636c84cd0173058c09c87b5017224b46e080d48273302c09c40d591ce0a72062d32f2212031435040c3803619dc33e85610ae6143c86d800700061ebc06185e102ca13b42d7870903ca07bc06a87bb0876040408683bd060e302c44541ef842207e409641e584124424418812c818719dc338867d0ac2143c00180c321fa10ec154874508020842061d0ed018625fa096d2ff055d035617282011199011e1f48d3680870cc43ee401d848210aa00dc1e5081e00740f2908704020bec10482f905ca010c06a801b000e152c4c1897d025a25bc38781ef008e4d4442e412d808603540f2801d210e0824100898312fa03e42a582fb05f20b9400d80070ae604b43f1885d1676282c5ee83750c0a011c0d885c506e630c20f2c04301aa079410182af25720a863d391d283df07bc488918883cb007402180d503ca08446ad82ae84e72a6c2128a9283cb007402180d50036119c0038003050e0794284854b02fe16642a386310c3e1d3410885230642130499781a921061b7c321811909de3f5424f872d0dba21747969339111e079c3c48c5683cb007400381e504224cbc58241e581aa010c00e80070006)) (q (ReplayFast.packedGroup 6 0x63c032806701fe06a4051807d097608341318c21038a1abc159884f0dc604ea0d7c209086a063c032806701fe06a4051807d09760dbc46e8451035e4d5c13181c5045b08544a541afa2ce1f9a0c7c1a9014a420c9978117010e0224038800316160adc4a580ee82970004030843b01da01c4283808c81df0a74608408d8352029484184f880e3488c8b390ca8003018410683630406000417286a90d361ab483c810b00e2023421b843901de35fc0db862906321b8c99c8d77052a35246d487030cd50236101800100e20184106854b036d01c6101800120f20b9c356818f05d20b94210820d0136023421b8439161e18bc0388b07249903be8f58550811b080c00082e905ca1084046912d0ecd023610680610406000483c810b00ce1ab404d843b161e18bc2048d531afe00e46a883e11b6900e617482e526ad000610680010072019403380ff0146000c35782b3011a05fc25f408d8352000421b8039014603fc046800305660ffc03380650d5e1c1c085843900c208b40d781bf029603bc8f0414b800608240a58573095a0e042ab807506c215c440d88850ba204ba0d7d219035e1384191422d8072028c07f808d00060acc03380650d5e000421c806103520a2c16e822d01df03bc1648573072908b610491e104590b7621c820d23e212f437193668517028c001806700ca1abc21b820900c2442c116c5730f6a206a0d7d10b029618942b988e2811b00e405180ff000210e421b820900c202340018b0f01fe019c03284210d5e0acc038408d841a026c24d8c210c5d01c620a846f035e2bbc28a4039800210e421b820900c210840d4820d210a029403f808701121a2499c888f0072000c15b86dd122a065c14a82ef0e6e1c5439d872726ce43646358c5b167e0a2c2bd81f50cca2e9a01cc1a9014a1a240448087265e0dd4106809b0c5e4c0c15b808d122a2b72000c20900c206a4106854b0072019403380ff0216028c0388435225a000400186af05660ffc11683f5037e3f946c68385222202a49ab84df0392300454d8c7118ea2d0462f8c670bce15ec16e44df853625c216ec2dd0d824aea1fad12d045a019c03280a300061abc085820d0a960824030808b11fa24b426f81d30b7e177c1fa93570d060d5a1fac19705de1ce43df83f508ea3a2c9d143f598ce14e463241d387ea052c26681d289bf018419184e12222206a116c06700ca028c00186af041a152c1048061071a1ed47ca810f98aa0a6c5fb400180e244b421a8039014603fc0338065041a0824281800109ee043c3ad86af0566213c26f410f886a028c383810b041a152c0d4822d1fca043c440422d81460824001820d011610d407f806700ca1abc159884f045913de0018b2b16022b5c5208b251652224459686af0d72065c2bd85e921ea4b1457a422d963225d45884071807203fc10480610876107c2679357041a108403082090072042c05180ff000610ec20f84cf0a06141c2a58071045a13dc6c685af09f913de04588fd0ed6127a116c54b071a3b0c7358f6d26de05147ca4071841a108403082090072042c05180ff00060acc21d841f099e140c283806700ca1abc383854b06c613dc64984090b7601c412e8b63045a1b7227bc20d0a9608241c68ec31cd63db49b7814709ed141e03080ff0876107c26780a30006019c03286af02160824210820d0a0e4d5c587854b1b1a022c577852d962a145686c8afc8a0f019c03286af0e0e03fc106809b081201c427e862f16c61e0a281c039037f019c6a94039841a152c104836300c210840d4809b210a4424052932f010e022434484f9086a44b41ba803900060adc2ef894b12de38b47d98fa31f4a14147094039841a152c01c91ed037e13844188e0d1c321d9a27cc0610d120224043820d041210840d48003056e252c9b39339111e46ac36e819705aa171428186108243189430c84dd024206ec2c4867109cd12fe2b9851f0866426425f44f78d322e8c1478bf6820313848f640618406018415682ab054e18d421c8115084206a4106908522121ebc3b4820d2672223c36e82d526da02364479339161e436458a408381062d9a030c4f9041a152c086820900c2001c88791fb0ae643b434982c7011a02a479b408d841a022c4968932811728f454d853915310186104810109f2022c106854b021a045421081a9000e13dc887837f031e02342b98507122a4ce444786dd05b20a7c0308b1a8a0f152c99c888f0a063b3a252c1a90949140e1c690d9093d13e608a910889ef06a405244df96222c4c58c84df14790e361c68b0e883f028c8f181bd00ca0acc27b81d5173a13b429684fd083d13de8f181bd0352414427c874b059213da27ec1a90566205227ccc8120a106d633c8673036913d656e8afd147a2c3c0228b1289bf21cc58d43bd80060ef220acb2f148e2bac5988af708ea105226bd2ef25a51346314854a83bf077c79344cfa4d609ac21d40ad89c202b2264d30714f505ae5ba88d116962db456e8b3502d6182435344bba43222f427584f10ff108b61238f1d1e5208b42b9886c894b0834252449f893e2c52055cfa11f663eac76180ab0cd51146228835a896b442c0ff893b25ed0dd6884907906e9129684182fa80c3083484191090ed24db4030888e82772c3458b8a3d128e2c2a09bc13b026d127e9b28c6a88df) (ReplayFast.packedGroup 6 0x5ec0c4815e842f27d461883af18a102e605c924e842b169c20b420382f6062408d41e78f362f720f0c54b1cbe00b20e9c00126c507461bd831c80d3000403441c58ada001a0dfc8cf003e13120b2c0cd09ce45840b241afa4d645344d241a9805a08420c7c573221d062e000856b21a606062b981e482df00040f240a1833602820b5c50d0eb905460618718813b05bc04e815082bf00d408d40dd9e4e38547ae403b81ba00ea09bc67d0ff5047e08f83ed0571047e79e83d71d390466363850b0ce215742ca8709127d043e09590c881cb12dc0878c2713de2a2c5cf8bc9033a0b8489180e50e09043e08787b507ce11fc12d410f8d6a199c28083690fad03f66378bfd0d6e02a433387db0e8243c49cd89fa81c71bbc4f240bd98d6287c5ff40b38e624432055c50b052102962e5865c814730e44f88089875630ba00cc011003201a2043c56b000d01ae198841c80cf09d40e8406380aa1c4a023c511000d00e654d8c0118ce32c463a4001841a0004023808701b20344033806b00ba042408591f11b2e35fc04485330a1600e40bf8df30aee1b7c8da851b00c502266cb8749036e177c8da935080cf011c1748001010e0364172806b0212042c37880571aed019610b811a8047152c271815f0a12147c011834d0981011e035806700ca00040d4808701ee03440238806810f01ac0338065000206a41d0406b800206a40528087221202241b8405f99422572023c85b061900060d4820d0002011c34d818b1b2e410402f8533023201748f5817f0a9635fc0df86f10236142c6f986df1faa018e3d4803d05d20bac172806b108602f421183d3174a0a3c6da405f83520004023869b2082365c106811900ba018c3a4805e80c704640008047041a018c46d91f1000d018e02380011b2e06a434d90410232083402e805fa6a200f417482eb05ca01ac420842903cd011e101805f000206a402391eb23de2002023c05f000206a410680b300ca019c889817f09c6057c2a5826b01c6082405180e704da09340c7804701ee0cb4159813700ea0f4426b80630bb2175c84c818c808f02cc071820d00be152c10480a3035205fc033815f0002039c126818f0e660c6413680651ab6098428585d7110a02ac023936681cf039c42840a380be02cc889820d0a9609ac0008d5b02be05fc03385330352028c1a3818f06321ccc07e850b0aee22142b982fa81fb01741e080bd161d038e02f80b3222608342a5826b0002356c0af817f00ba14cc143810901fa4ee493c862b01460acc27e83c109ea02f66288b3d174607845fb40b3800206a40d7811e80c31a1c306405f840606fc03082090232019c03280010352038c02f8d5b214e18f42eb800301664b4405480bd01ee0acc25c84ad1e6902f6000863d003e429c96885d1035236e43fb40ab895a0d4c259405f8232019c6a980010232019c0df8061041a08240718065035202ac00180b3003e02f406380f7065a094c159813700ea2fa40c091e126ae143c608805f0ae6158c1c280a90bba0cf447a40bd823613fc07691e126ae146c05e8863176102f65878b3d071a36145d140ab8002046403381bf00c2083410480e301560cb40b58a290d061d0c7ea8137038a02f40878b0e817b050c10a80a9017a3cca0e2c5a9071a3ca20c0c27d0bfa447a0b5c061023201940df80ab0002019c106820901c60cb407b80c700ba06a49ab800301660acc09b80751822017c2b98be90b52074a02fcbf318760cdc02f40ab841208d400081a9041a046c27f80ed26ae09741e58803071a21a405540e3835206240e2811a80c3082408c81bf0002038c31e81a900ce08b41a3811b01d61b6c85391e103020b140df8001035204640338347023603b46ad8061103628f458787a90a59038e10481bf03520464033822d068e038c00081a9023603ac02b80ed00ba08342ef93d303ce05ac5ee8f291d7e032c04540e3800206a408d80eb01da039c0c0806700ba08346a9805701c608ac40190b503a5038e07188d1071a3c9449b8d5e845b028c08c41bf823206fc0d741e7961e2fdc59e838d18a207845d141d3961e2fdc59e8a91071a315c5d181970dd5046600081a90232047e997811e823306bc00081a9265e49a408c41c581a6216a0d7c20d000d063e07684fd1a3d052e31e8a750bc504ee3968ea700c102f60f388f0811b4734437915280e3112c19e4009801238ea030c2df09920b5405e40398a86457a000c061000202340c5807120f2019c356820d007210dc21c8b3b05f6190418c81b68073152c01c8db71a5a220a046c0010276019c032808d087210dc10680a30e0e12ec00182fb07861614320413b811a10e400084a4822f083459d408d8406045c21a80610412000409d808d22ce042c07f806700ca08342a581a90146000c03e86af05660ffc0a5835b031e043c9ab81af0962074c87683850d2a0f720d7c061041a0004085843500ca019c0a5835b031e0824116836e831f459c2a58c111862220c6c6414b89760e6c32085590785045e10480610276023407f843b083e133c00091670006028c15984ab03864cdc7b587c303d90236106800100c206a40529083265e082408b808d0006021c0448071086a0adc4a580ef18762fcc6188c330106220c178413b800201840a58209084206bc3b380610002052c0d78209086a)))) (q (q (q (ReplayFast.packedGroup 6 0x462b8b3d1522314c040857b032a068c69e80f1189e04ac324803d17ee241c89c403da57231543588d63189a115c8aa8ba2806300044fa402b806200ac8f8803124ea05f40c28d2523f60ed40ae90790452269a015c02b1aa600c2015c283006200f40158037013616446928d0b1b5200fc6d1409b806200dc3d740319afe00c46bb81c5007a0ba41758d2506e607b2018c2831b460a0c14381b71afe0a1404d81a90276349401e85190062056c0858d9706e611da0adc28705d20b940ad825700ad056e14382e905ca015c17382e90466098209dc285050e026c0d4828305ce05f40c282e90c721d24085815b0466042c143818505ca095c09d8d7a850b0a141418287036e05f40c282e905ca00040d482890216056c4a082e705d20b9431c92030bae0f9c6bd428585060a1c0db82e905ca00040d482890842042c12b89c108720a146bd4289850e1a6c17486a905ca18fc4a041a9807a070417582e503510a1614482e702fa0614172825702b6214c14289c3138a3b944d042338b62006411942838b3a0ada0f8c50f08ca07c427342718d820bda136c5391635094e38a87250fa5083e5d4817917a507d62bd81f480c31a04030420780022dd495c898283c713b434181d480e701cc061835c821f11d408740638d52018a046c4350119069635181a4810715cc041406b8bf601aa023c567008d067e0cf800107b1070e138834a80ef4afc03b41a58b72078a0c5c3b1074a311a0c3c6490e4105fe5b88001138e0ebc5b384a716ee12745b781871306160c0d08467113205fc5a8813302b6034406b80c306a203a4180417f96e21ad45b58001138e06744c1818702fe0c4c1a091930f2a1e343a0879d034a132c3e68b5b0a8a083c5ba417f8306024404a837082e3000c0d084268293168c56e41458b060642090c6b90d6631d2053c149080239a40a28ec08107094c585817b17e615ac09080831876152c14d8f288107094c103817b122615ac2b785610d8a05c4456818b0a8e05fc12d8083014e23520b8c6c502f6244c2b5856f0ac219c40b8829c824315ac0bd8253040e2c2c489856f0ac214cc44181b7069a22b4136828d0386048444a42098d8a05c44564207800205ec5f9856b18721b041038a8d032e0bd439f86ff03ca1b240bd8bf321fa4ae43b28467092e10d461a8967029e031c97842078ad6434c0b741c38566434c041417b841608241ef909303c905a620d84190a560cea07ecbfd01cb0ecc5ff407f89c20c8c16f83170b121c2c0c183970662148c0b484f109da13ac27081c3000e081c1a2838100fe18f438d84cd0e220e042568019254101fe16f92b903860b7c2c483970e1602440038207066a06240bd84f109da2ee440b811b05be070c27084eb0b120f6c0b483970a561c2c18b8007040e0d142978381095a13c42df846703120a0c0bd847d00fe0cc4193842109ce1894321905d08da03f475980e4840f16241cb852b0a460f6c27888a90ae6048445741c38ada0f6c2c482df072e0cc4291859f09e21384275870b02d2081c18b831b030614bc27692b90632167c37e8479084221e410580190a7a25ec18581c301b90c662c4839706621c2c0c1816907b60c6218dc5890e16060c1cb83310a5605a41ed84e106c6481c18384c1068a167c18cc01925721db218bc589072e0cd4385809103060dc2178c97704490b7e16f85890e1606240bd8183072e0cc40b483db05e20dac01a843b02350bc616f85890e1602440c1839706620cd40b483db09da369404380191b4a04540848287000e07141b8820b120a228c5ee8d010f810b8640b826085bf0b7c2708323070213ac2708589072e14bc385818909e20cd419182df038a0a0c0bd915d1a7a02440c183310a4613b423384a3078e0b8434986d7099a0bc440b811a85e313b427085db05e20b1c1b342f1878210c446042e18b120b7c270870b02f605a419181c50ada40ec50842df8b121c2c0bd83970a5605a41ed903b09da13ac27082f105c20c5c1a284db05be042c2ed8260862f1b2426084d885e3082c3dd84c10ae90b862c4870b02f602b42708169072e0c8c0c4852f207613c427684eb05be0a0c2188b6700ae304216fc11509b6421c10842dd8ada459a16ac04d00d10b2e01b8068807f027c01f42c9863e2daa162c50f00b214bc19e840d0676489c0de862509ba07a42d68cdd0b1a453215cd10b12764e7c25a42b785d60b9414ec00104210a3e000801885170eb460741198a1e04641b2411f823e34da02fc291051e017c14580f901ae034409984c30126036414e8ca1058a19645dc889a856730f45f982d716cd0a7615382ad021203640d0800109de1d642da86370d9a0842147c28b01f2130c06b80d101260ab417380010006187c108838906350a2e06c828b02660a04160428b81ae034402f8133034209ac81586850126444c8538cb680bf04cc1738003087210dc145829101a2035c38c80c3051e017c4ac83cb0ede451425442918342439a145c1a121ce0a3c25380d702660b9c38c80d10126036408681a1196e39dc349828104d60a2c415428f834242ca145ccaf21c509d63e78f1e84db34cc41642639e3e00c47948f211df63c8c2828316848300041e683c7217e00648e340678d3a1a54120806684b72a345e582cb17e5094e2b583de849b429c69988b8845b) (ReplayFast.packedGroup 6 0x24408a91590026434c0dd930c8123004c8ac910f00a6001c29340898316022461c4077815e09d2029c005021a014c8498001026a055c8ac922301f6036421a8439034201244b34053800a043406880d70002000c17380c322b2488c21c843501b2424c077404984920c1a002c0050092014c0db8006809300140d080770312012408d80d700d101de0029107012201dc7d440918006003400b80e9061a1bca03bc00301ae03dc0c240658342000c0c4804901220192029c00522b2459a002d0190932001495c807702d2014c176849908ce434c8ac81a10002000c141896f030e03ac4a5839303f608c406880d70186109462089f7074a30ca0c3c2ed12de015c118842518c227dc5b68c5903360b5c0c3423196ea319c4ff8c7505ae066c35b82f3226a3a2a03bc05305da126423390d30002315c62689f5189e066c324807718aa0a245e7823107fa0a4406c896f06362daa118cc5705da188c4a5896f04622daa144c07718aa434c62b8499189e1924029800113ea066c1768467059a0a24311894b12de1c82144d0d318ae1264627864900a600044fa819b0d6e2e8c15d8b6b05070364141407780a600044fa819b21a6315c02f8077179e2e8c8eb846316d505a60b48283a1461c7a0b4c05305da434c8ac81a10002000c06c80d101ae488c0b480f903f6030c95c896f0bbe259c7f68e8f1f920db44868959200105a602982ed0505014e24c90d300a6421c0b4811d076e0e4c14380eb17ee2fe46018bfb17320bf420385ed0ef62efc3e2805f256a30020b4c053210e03640b48283a05634ec02b8f2482d3034406b80010006068407c81fb01864564843879b13ca062c5f94053a10e014a002c1a1000a0caa029c49900a60ca4076841d22a610fc1db40538932434c0d0816925e61b3c02f8303009e03a402981fa82d30cd4141845f09320014994800102d21b3c00c828882d3104c24c800502d2382c8ac81a1066a0a0c2dd8001209e090409684f3229a0d7c81d41698932068400184e109d613b412082be800b03b400181a1072607ec06880d702ae014c061800502d213b485f433585060aac97980d9076e0cd419690a4866b03640008019093220a2196c69521110cae0768419083a17dc120428385060ca695c92f28507126400181a101da41d430780d901a2035c14184e9018605a485f84ed0bee4aca128c19504a10c862b983de863f1d049cd431d8be22be20afc0ed034206140af907486370b5c3904263800604620f8cbf713ea495462a414780fe48646e340af800204540f8831106361084827810b063a3a640bd831f015e051c3078c3107e62222057d19b015e098a18fc17b042206dc2b589231035051e085811503e20c6c9269219063e13ac03f80dd06be0fcc0a38329153d0c7618d831c863f493490c84eb00fe34741c882e4863b05ec3dc935a863704541b1916704ea0dcc0f8c1f11c8d09d613a8f4283e3394c0ed8e42805700ac0f84119805604620b2c02b02c908560158214849b00ac12641bf805606fa038c02b00e1031601580c4804700ac01141fb805607ea18cc02b090906ee01581ba849300ac12440c180560302186c02b06190c5e01588a8828300ac0a0400580560012185c02b12890c0e01588e2860300ac39942ff8056156a0e1c02b03850bee015874485ef00ac3cb42eb80562032174c02b0ee10b9e015871885cb00ac38342df80561d3a16ec02b0ed10b26015870c80ab00ac02a42b78056145a159c02b09cd0a3601584dc851300ac262428580561302141c02b0859097e01583fe848700ac1c1423380560dda0f7c02b06d507b60158302809700ac025418d80560632067c02b019d033601580cc80fb00ac03e41b183f24dfa0bfc6d30cad05f601586c70ca60c820aed1f30d1d05460008138826f00d43b0412597721c4203bd0c7054e17d436782ff0872049431d88d7044e15da009c02b041a159c2af856d041606840f6807702a2064418e92b9086a004c06c8157021a1c64077c94b01de259a009c02b0ada08342af81a103da01dc0a8819122c6167c2cb8435257204dc1ac8567063a06dc2b5820b02ba00ac0d0817d0f2e004a0aec96f03de259a0a8c00302a208cc38f41518056034406b815702a101de01581a103da06dc2cf8597040a15ac2b3855f0ada000c105908923f612a49068191248a1c7c06c80d101ae01dc1df817f121a030c0ae81b11c921c341b98448836f167c2cb820d0abe15b482781b7211206449c4800d006a0dc4119d1db20460c4a0dbc02b041a06840f682dd0032167c2cb856b0ace15b4105810b022a1c7c8ed90e7026a06dc2358839026e0efc15e82c880ef00ac0ab859f0b2e000c6848377095204dc6b5834d0076095428b802d089e01dc3b441ed83da0582114c5670ada0c720f6c56d0abe060c811831322da06420dbc439095106a647e8afc8323064417d41a3a3f6001a0c2c02b03421bea0bec1ad0ea105762b3855f0d9a16740018784806f00dc0e9415b8872176a09dc3eb07da3aaa078c25f0655026e0158822810301e451e403f846e090c74b403d8ada00c601e8201006100f68ac8a9121fe315c01e910d17ed00f6018803f18a600f469e8c4e807f1ce43df873f0e6a4ae4000812b08f644141a0903b071e1ac401e8c1b05b2463a01ec001034500c601890ff22b2)) (q (ReplayFast.packedGroup 6 0x4092c013042104665008c6f076631ca088c31f0fb5035688580ed01a2035c00180590a82030c0b4409d80060a2a031c0630139015e272805680cb01944a140cd8ad60c82021c4f10085029e14d8410813b07f418540998006205a043c42103cd016e0ca809c808713840214031837a0c92015c21b04f9007608a810b022200ac83886d70416007400082368057042c08a801d048e016c00e81150216098400e8115000600c42af8567010e208401540878b3a11e202dc26115b900c600e8115021600ac1308001046e10e44a5402ba702042c08a800100320074015856d00b610d401880870e55016e08a8001003a093a015d38102160454000801d10ca00ac02d872b042d016e08a810b0842119c02d402ba702042c08a801d00561cac618402b886a4e0400080190216045400e82490056324c4af81c70b660adc43d4087892a0f24649405b84c2091c3d6402b848e09845bc401d803a00ac08a850f021610e40c9402b8cfa19dc87e401d803a189401581150a1e042c0c9401d80b6045400e800104ca01de4808210805700742b9802a80b700742b682ba803b0134287811500b60a44088810b000247c400c801d0c4a186421c81b7019a23b403b84b31816085a03bc10b0222143c026811500b60a4400e86250c3203348bc82b3024a23b4146800108720b1482791f100ee0df4167816505ca02640b281f705c901de000904f009a0e0403b845905ca07dc04c4077869e466c3308755039d0076026850f003a0b5202dc1bd09da015c0ea401d8ae619c4026867705be000c8b380870039015e27985b10f2500ae33e802b0002016c08a93150216000c08c856b003a03542d885d300ae01dc74c80a70116230c51a40d5800615ac08c86770cfa143c2158003018a43f402180d48057000c338850f0c5a173c31482b300560ad40c2937f00ee4d7a16ac5df03c6176a15dc115013601dc106893c8553000426381e50ad60aa41d78c3d08fe30c2154c2a909062802154ca0d08fe28120a7c445029e0f8c0ba42558b8209520b3c16722190a460c28e32844b1b2c244822484ff08cc5dc421f843e10aa03ad29704fd00a6061802900ea1c2a144cc7f07390a0e95c81aa850311549ae42778336095203ac07500f9097e0f28dc71939095635b840b1d15093e0858236847345349bc839c82e34e0440d8f2d1c920dcc0e2817127023cb4799881b02123a6c1f68c30846f091c1308982835700048e9419388d6177a0becd33088105c608a881a8137026c26841499d363c7411c8f1081f3052407c8fa88293052479981ab20e21a54849840f02e105260d590710d2a052420786d502fa424c98a8bdd1e4a00040c9820f84be27fa0c9c0010326083c1d989b71402269c14982d313ae1d544ef420f98e62c5c54c82d30526083a0c9cb15152e31bc14982d3174e1d545e8417d881e4c540be81ab20e21a5436a9093262a00044c180010292064c16d8a9703b7269c1d98a9883272c6c63782990d7e3c920bec19316e903e60d590710d2a424c207931501b225bc2ef80f91f9205c65ee814981da05c420e40f9835641c434a80d701f20364140840f0daa152c0d590710d2a035c07c80d9262a177c4b790930002409478d814902fa41dc5ee8983046e3c920bec0d7000201a49b1804d230a2f747bf8f2503b640420aec6290f32057469a817d0a950416314920f0f32148c290838521fe4d72066c671019903e683182d503910126000827704aa0aa4152827724d20364154810d220e041407c80ff1e6a02a4127856d0092248a13bc10d220e0f9413b820b0e5a03fc79a427780260f9212fd19718e1092600085730ad609243b281e48493020c2b985610ad647ec6088d1d216a07942b085731a3a15bc001867b0cea19f41f881ad086a493c124853b05d603ac07d825f073a225c130883284c7067c2178a84847f15cc2b5816e84631f8405741fba572474a0f9cbf5074a27920f8c1f113e627e450089a706860b6468a41f1874a2a3c621857f189507468a68e3a837f1b2433e84d2837731fc1cb41b7886e14f2066c6770199008e00081b70b3a079401186e4836f00042b6813d0a96103c95c823f0421052e0a584b2836b068c3dd418d88aa06fa015c3870aba1594276802b1159061e1a6828482ef05dc7b441718002000c0769075214a046c027904f079d05960da87bc8297437c25640c5a1fa10ea056c1ad0d09026e8bc8115041a18a4285810b0f3247cc00c815d0b0214840568549062a1fda02dc67100b60adc869857302dd016e001867d00b616ac21593990159016e2ea86710006016c2ae834d056d016e00186710baa175c362805b0136059418b405b800619c433e85cf0baa175c36286a5030a0c3c13b8319018a0c840b1902d2042052c06b81710216016a0c2c1eb0cb607ca0bdce190271026e0c6809a82d3035c0c2405580aa075203bd16700ed03fe07f8c6f152e123462840ff913e1fc462b402b8ce200aa077c90d1cee1cb2048c59d012203bc001827681232ac41a2809081df098c338818c812309dc2859069012207a2074c51303a102be01a8068812315540c6405392de07c4626400580a6124c0029159086a10e400080af012205ec4b34091800a024408a909303424564002809101fe09248ac80050122459c21c80af022a252c60840af800a) (ReplayFast.packedGroup 6 0x460038257221e15cc28891fb0bbe058c89e8011001a0c8c00c8070807f001c9348149007e3a6411e8f0e819b000419f4071a18e047434490c500e210dc8fd890f00020a0c1ce910b02f501c621b91fb121e000434b869f097a01c428d846103f612f4001919b061e075c25c80dd0271014600081ee803f466c028400f803e003c2e640c18e164dd408086888157073413d409b97ba10ec792409587ee04ec68d409391ae17d400c91c080fb024c1cf807c811f134c26a869525b5019e07b8103006a042c000806926c6013409290eb042215cc047876504bd006628580190a461d4a00cc50b003216743ae406380024e24116839c80334854023850b00c6166400c8203073a019a00cc0010032142c2cc8003006a0eb4033d213000216740fd406380024854023850b023a250c93a802d00c60a248e94063808e4ae43b280aa80bb2ffc1d589e4808f011c04d86290a16001c0f04047a27a0414008815c802b0054877403380ba00ca004c18b0145001e066800900ce00140238007012a03042ef91fb23da0d5c2be82230152018a060c009000e019c04a91fb0c5a349a04ac00900ce00040da82a480ff248c05481f3248a07c2004c0670f360074004406780fe019c029407f808e00040e285730ada0dec1bf91d3027240ec070807f006e074407f91ed02c501fe8e982cf02720e643c38095204212e41fd8e3a80cf00040f2859d000207942af856b0322011c001820b00260304827806702e202a439692450446304c03f81e880cf00040f2856b028a06441058109022a004c03382050b3e014414f82a704de1cb417480f08183000400481e480cf019c000910f0ada0a92033c0e90002443c2b6824a80c7152c499808b1e6d014e08b893c8093012457c851f09c617c42928285262a08442b9818f0faa0c1c0414049a62a000c10885610ade22b433882088087434c0c08569008600c40b14043a1a606442c180030aca15740c340098b3a00242b580130416014c021829f055610843b340098b3a00242b68048808715b4004804300931e6c0c840438ada00242cf8053053e15ac009820b0226010c87e819080870814258924501524db4407845305b9002602982ab053e159c2b5856d0026012410580030b06167c10282f700a20e2c021800921fa42248fd842102b612c406092450ece4db447d87b4801315b4004405380a6167c03340538ada082c2cf8053025215b40c8820b054e157c00185670bf204b43698205035a422421a82670b2e070a029c20b0092004c2b6856b00ce04a4153828700021504137819121fa422409985df23f610842588757121a014c4b78f750b2e090c0314129855e4ae40c840678ada082c03382af25720022033c5830ace157c2b5856d0026082c0008003054e03ac3b185f900ce04b40e181ed0716010c00481ad21fa42240d28129084212c41c8876f025e4db49c140678ad6160c15382e90abe159c00187630ada004c024820b050e0b3c4a9826f073a02e415e9115089e108487e82d08013160c102856b002601241058001127a0024396936d059e019c4a98051056e0e7405c82a705024452004c001127a0a7c028936d015249142578008809315ac0188049021a1e6c2b684b280a3073c028823881c304f40dd40dfa29a2e74885844d208d0106368804081974ae42a540c58062037a053c6950bea0312042cc0105b22a6a036d2b9010a09a4036408582664ae421e8085180631845eb8c75153a17a421280a70e5a032c63980e104e2043e14d8b1a81c30eec39d873f0e6e1dfc39a871505fa10140878bad02e60384321829f043600ac16181c103ea2d0a065c1ad0195029e60192b918ea000450081ad087a029c63980cba27e15b425840a7884a17a40cd80a71635021609992b9000211cc04292f304e60b6406589f718be170413b40cb82ce4332042c6490002032c4d38a7b15362a4c53786b70b824c742f48a55010a298c17e8dc90365021600180eb053e1d5410d802b26161a7467782c30382036c0698a4d010a0eb454740cb8002032c86681310f2a30044ff87410d6e0b649cd4133886a0cb49324131a19a1e443bf82fd0f1a1f443bb83bb0b8221cc0ba83f90e5a02a45cc80c7043633ba065cbf918be065c16c825480db00048438d630842032c324806d13ee317c54981951de21ac4095887516d901b61dd813102da04ac54d85e91de2101452a877b22aa1f140368a6282630eec84a87910efe0bf4098915514c504c61dd90950f221dfc17e8777109a3bc48aa8b4a81972a74778896f16ee177c0658eab021a424a092c0310461036629190ce81af18f45ba40d58d8a175c2d240d1906e089417840ada13a250c05640cf8062149a031c113086a133409483010306018a05fc00517f90276247928305b2454203bc0310416058c0d1803101f200742934031800a000406c80d7017e00c4207820b1aa6001c6f8820101f2177c21d81af08ba260a018c013053a035c6a9807701aa00c40688005034200040b08131026a07e404e81e4806300c403bc001000a004c03b40318002068406b815703de1ecc00280130422001c01882a0817f033c00080bf0249033e000800301a2035c0998165019e030c002820b23a5059605f8133034205948149070817f04cc06880d701b206840498cb705821a1432c80be82cb))) (q (q (ReplayFast.packedGroup 6 0x4e9a070c001041d010600180408093000402440578006015a06ec001023100a6001802881af000413140d5800225e2039c00300e5028e00080a281a3000c17040c380060852060c001130502fe00183ac817b00040ee40b98006030a010c001004102ce00183ee814f00044b340a1800625b204ec001209d02660018792812f000c2fc408f80061762043c001085d02160018432810300049c5407f80060c1203ec001146101ee00089c680f300044f240778002280203ac00113ad01c600089f880df00044f9406b800227ea033c00113ed019600089fe80bf00044d540598002269a022c03d0441010e0008058807f30f461d89f1186630c4212848680732064177819b13fd00560ce80bf0171002600492b90012001c629800318d6017c000806f17fe474c01c8c730d8a010c54c876b0842108c62e80ed106a01ac2d284e3002900e602f8c6b00de2ffc83387390f7e1cfc39a87a3000200248e981e513fa314c1d78007000611fc41d84210846317436f8333007e2a6401c804516e6172429f405f98d600240038c530002019c02f803100862f4c639847f00de2ffc16691d31d661084211806502ee0b2462e40678012103c033406f881e0022033cc6b18a62a64240800113fa06745ff86c303ca474c1d780391d660bd421084230e7e317439a804516e60a5458b40458006001c0048cfd06120ee406a85ef18e62c1c2228c648073020c10c400998a631c401c8a9900de2ffc0048c6b085212043b58ee525124d5c5e9881116e500260378001008a2dcc00480330421002601c8a9900de2ffc0048c39032e31c435e8c5300e2031c03384a1092a31cc10c8c650b8201ea033c06f00722a640038c5300ce31cc10c848d1f25019e01c8a9900de2ffc004806680e300e454c806f17fe002461c8c71000e314c3078c5d0bd210943d290ff18e5011601c8a9900de2ffc0048c39000227f40d68c7118a60a5c0dc804518ba319421a849509a901be0298c5318e200e454c8c6b085201c403a8b7321d631cc2e0855317a605e4037407598e201c414c8b1680e3001c038931518e501c60298c7118a6170401c8a9918d610a40cc854f0f42154c93885e716e62f4c3aa8ba8807331c46298001000a27f463584290752311c01c807718d6314c05e847f08d20aa4639913118c901be5d48293162d00e603b803917fd019e87f8c388077000401d8013000e0844849813880b3004c0038211003a03e201dc0070002000c10081f703f2016401d804d209e078c17082e30a1e0e74297843300dd016600081f703f2004c033935e8077466c0338007000601642978b9d221601d407a821f20a208740378511123e00ec4db8b0b0102392201dc013007601f40d3813880df004c90482ce80cf001c00185710ac6019c1ce852f173a037c937887c80cf004c4a440638002001c70c8013000e04e484982111276252202ec00700620074860401180260004008402584b2181c06b400980020d8c0f2800113fa0d8c0048b17035a4bd463882ed05360a7404b80250246466c342868c804b00044fe807906c6065c176809d18e6314c24592cd268e2dcc5e99245216a2044355802480b7103c2a54053800e424a01cc01318e20a6c58b402b80560502019c03300a60a1c89980010026152c0178afd00ba386467d8bf4806700cc0008013005e038a019c001209e4d5c01981cb01320a1c04b858d00a6183c01c405380a60004009802f01ca2792029c94d162900e624d839c80674d5c0098287039212443528033233206aa019c00500264d5c1438e0d042603ac015854b0072019c0194039835a4d5c00e84fe806702a440d8a3d15e22c6c0598afc805f00bc0008013041e0a6c09c402f800a00040319357050e252c029803905362c6c51e8859221a1cfc37f86f7005e2c2c247807900b6054c05080c7006500be0028a3d221a1ce43df803d091a01bc017864915e22c4c3aa929704361254053808e8073066c0028c75010a2a6c35b82f50e7e1ce437f87350f7e00e461d803d091a01c40a78c6680e300040bf8d3d146100e663a86b70336001404282f50e7e1bfc54d80790b2600e429a8bd480c7000487f805300c630ec1d8801318e1018e14d8b0b0762004c58b4053936e0a6c4ff401380fe167c844820b0b2e001c03f856d0b3a01c40c88053010e004c031881c80ff167403f40138ad6004c17c407f8ada15ac106820b0182004c03f80a9248a021a060c56d221e001c00e881d02b22c2a05cc195033629ea043c0710b0602e46e3407180e200744a98007045200b2038c55f0ace001c06f856d00e2021c060814712860c4a060d24d067248bc01640878f361674009859f0b2e157c2b3800701be0834001856d0ad60afc12180d109660e2c06e83310dd101c62cf85970abe15b42b3800300e20afc1f7818d05f501c62af8567000e037c001879b0b3a004c232820b0ada15ac4b18391221e052c0688087109203744bd403f80ca057a008c011030243fc8874011824e000c2888007221e49a4008803f23a6158c11b83230b620f1415a89310662030201fc51124d20c8c01f8007023a10e4235403f8a2249a4008925d24d247ec003824700e1004611491fb0002001c008825d007e260c003801104ba00fc038c7bb02c6295439689328023004400382570b2e167c119856b1771) (ReplayFast.packedGroup 6 0x1cd439d87c700e231bc0028a9d00ea2d0c04083ab1896008481d8c3d06820d3c01e8c6908ea04ac22384430d0e01841ea8612810301f463a826d001101f603892b918dd01d603981eb003501ce0048b1b00e601d414382a3055a2eb463a81210bd614e44b7860d04021f141298b4280eb01c4637807316ee2c6c62b8075257231d203ac0090c060a6429c93b32426177c7d9407380e23bc46374071808201da029c02f00a600944a5406780ce2a5a020c3b30011004e009804080db004c051400180260002033c01301550026009800880cb004c1034063802605aa02fc013093d0176009808a80b7004c0d440218026008202cc0130101014600981548093004c03e4047802602f2022c01302a100fe155863c807301b4158861501521e543a08038807701e402c807700e213ec033402d8026032a008c007002600ac008802b005a43f4364802e805b00ac21092b9002e44cc063800508ce01140178497005a00ec00480cd07621714032403b801203341d8805900ce01c41dd83f90eea1de43bd870105fa002c03a80b100f100b684980a68057005c89981ad000a036c069802d087203ec01f84cd007601cc27584f305fe004c300804909d6156405f8355221600aa01dc013212600ec024403f805a10e401f8ef1002600cc14e403f805a10e40699223002e44cc3e180470792146c8998ef107e200fc5f94047a4461f0c61880051de2147412d91c3066e3c9a016c017001a02b49118047005a08140e74047802e003405690890eca1a5c02381d5035a005c06d807f2126003c14e4017835a00d4028810b211202d407b8035035a1a5c00b80bf009e00a200bc013009100360068017035a01fa02bc00725e100560cd801480a7001c124404780260d12021c053000500ee81d829c8007004c00185091be6016c021843700b6000c28480e30026010c2b180b3000e1d749358019008e4d72001c057047e03fc001805d00c6038c00980070076077c1be82cf0355010e02d80e30026010c07a85630ae2017c00c8047027a030a02fc00300b6010c07a80f30312004c03181d50a5e14a41ce81aa8087016c0718043253e10742fb80848087038c02180070ac615c406f40438086036400180628087004c0038043027a18f2023c23f0cba011a021c05b0be6000c02e80070032174431f86d100c6038c2a08043003d01760718573005d016e02e800700b603e202ec013053a004c06481aa80ab021c02a405b881e10ea02ac19f00be035a023c00704b200ba020c93b053900be0178053005e0104017801300b6004c060800702a2000c071805500223864167837d048a017407f4041881e177a017c011002600bc02080c1008e004c051800901060b5c0018007103a0542020c02f0082177a017c02f0112004c022408980260352017c055002600bc03d8b77018203345ad819b1a7a2dbc239832f227100be0088421005e022421c89190026002407f80a301ba3acc36085c90a7e04440354089805e010402bc00300ad020e63783b300ed015e00380ce805f00bc4b780130012048402a8c0300f203f400a83b117e634f45fd90bd0fb21bfc00289190a9a29ea017c96f005e015c003800500620684001934480af001c48c8f9680ab004c003805501ca015c03e85df010602f492d80008107004c02981aa80af004c1414055802615cc024c0890011010621c8010804b004c003804880230044009854b004a004428480130eba000c02a80070f1e138c020829d128607fa012c01100aa004c0038025063a4702012d2130023001c07c80110037004c14e401180aa0044003863d0036080411d802501de252c12487c30105015600380f900aa15cc0df80e280ab177c00c8013053a015c00980550139015e0038d330d9e09fa02ac013000e0154071887b118e024446b40558036001c28785630131006e04d80970036015c11784ed000e06b402a409b8036015c003822f000608ac84e84e509da0ef204bc01b00ae08bc2dc822b012e13942768007000642741de40978026421c0d6829d058e060c472904080ab42ec84e805480af02dc05d8007023a001c34580028037006c0d68007003602b404b82790036001c02b4097800e026c8618096813706b400d4097a082006a02bc00500ad010e00980430109015e09b811a8037038c00980070ac615c404b801b0eba072200dc0e30ae6006c00980070c7a015c04d8043010a089c486860701c1026e001906280af001c07185710ac6028200dc0e30026001c28780190b6215cc68290a71a660d246528085008649ac00d82b90539010e0e6829c80070074009800701f20a7400180130139000e001809b0032038c2b88563003a001c13580570086037c22d80848007007400380f901c615cc2b8856300261b6405280a10362000c02140a5803a001c07c8013053a02763d381aa811f05f4047409b81d2038c2b88563003a004c00380f9053a0274062826101a20964238832301ee013402780a503fe028420c81430f1e0ff404d40c5851e001c062824701d7004c06040e9803a001c07c80e306fa004c14e903b035500ee01d806281c7004c0b740a381fa01e200fcb9d003d01ce68e807305cd017e0cd805e8113022405183a300dd000600080e2808b0004022403f800200fa01cc001007102ae00081da8007000c05540e58002)) (q (ReplayFast.packedGroup 5 0x103c00180230025000e0038009000a006c0008003003206b421c809300fe1e3c00693c3001d002600080050036001c00181ad08721b3c03f8d33001a09340074001800a00c40039213000203e498a90930216002407f81df008900069098001003a3ca478e805d05b2002c0148002800b000c003802900220014000802b00324ae400e800b1e523c7416c805c80270054013400f801e004a00ec0130066009a00dc0db004d005e0018029046a00ba00ac109003600d4085864d007a074c01f8587011d004677880268013005401c810d0022042c00b8031020e036c06990eb081e12cc256907100161a5c1008009162a2a5c02f8f3705a62f440bc813f05ba3862004c00900820e9c03780b9160d0056004810d0022042c23380170842031c00d80010062193400a805505ce009409180331c36287c99e806b152e1cfc37f814c802b00243608467002e108406380310c9a12b41739245024602a40338eb310ee01aa008c439003a00a400b84210012002c09080311de204cc008801b000212548cd803300b200ec00a866f0e761f1c02485c1234e4d84588401d821a424c00d84350571005e0018029005d004e021801a800301b495c800900a601e400a8bf70052002c00486b3000a29ec00e8bfb0c9204ac43a80271802170400b809f0002094405480131022007a00ecd3d0001005e95c805b2426002401b828f00420c4400b802d003a013c5f98d3d17ee025469a811e802f00dc9098afd006a042400b810b00d2074c026804725e61e7a01bd21300b6388a016c3e900f1008601081ad255a06b4010921300b600b41658037009602349798f58805b001c010805b24263fac57e8275007a183c9794021803a0084014800b17ee12340028a7a8043008421c805a8043015c57e8051000200b471b83790041014671a8e3d00a2018c0ec8e1a80af0024029cbf3009f0ec403c4047886a06b4076841d239a454c2fb8495048100f602680ae8073103c909402b848e0984013c00900ca01ec07583b10d72180c0148039274a2d9c0058b6d1a7a17a45b7802b16b6421c2108b6b12de009c85e40398c064e941d88b671a7a2dbc0158d6316b500ae014800b05da00143968a5508f625bc13b4029800e4c5401486c900a643f2014c6c9000e15cc87e802b00ad008681d801a801701c463792b900e6300c005810f18e9002e0308073180601c46378005153a01dc004866f0e761cfc3bf86ff008e008495c8c3d18ea00f469e8c6908ea002c5bb802918c210941dd85e908060c9c01c4029835a10d407693292266183c09980e7009e00d4014406180fa31d40398c0300ee0024143866f0e7e) (ReplayFast.packedGroup 0 0xb80050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29265 : (runProg 6 (evenMask 217) (s29265,get4 s29265 0) p29265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h40 h76 h82 h84 h86 h88 h100 h104 h106 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u94 := (R u118 (R u88 (R u86 Z1117 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29265 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4006,Z7811,(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4867 u36 36) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2209,(R (R Z5715 u36 36) u100 100),Z2209,Z2209⟩,⟨Z3068,Z6688,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4332 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1390,Z5142,Z1390,Z1390⟩,⟨Z2361,Z5795,Z2361,Z2361⟩,⟨(R u63 Z3232 63),(R Z7011 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z601 76),Z4520,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5261 u84 84) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z5943,Z2541,Z2541⟩,⟨Z3458,(R (R Z7180 u18 18) u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z747 79),Z4696,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5559 u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z6195 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3722,Z7396,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4048,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1267,(R Z4885 u106 106),Z1267,Z1267⟩,⟨Z2242,Z5738,Z2242,Z2242⟩,⟨Z3107,(R (R Z6760 u18 18) u82 82),Z3107,Z3107⟩⟩,⟨⟨(R Z374 u24 24),(R Z4396 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1424,Z5160,Z1424,Z1424⟩,⟨Z2388,Z5814,Z2388,Z2388⟩,⟨(R u127 Z3255 127),(R (R Z7045 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z4572 u36 36) u100 100),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1761 u100 100),(R Z5284 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2622 113),(R Z6031 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3561,(R (R Z7229 u18 18) u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4754,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u40 Z2032 40),(R (R Z5608 u36 36) u100 100),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2912,(R (R Z6220 u18 18) u82 82),Z2912,Z2912⟩,⟨Z3760,Z7649,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4166,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1298,(R (R Z5066 u84 84) u106 106),Z1298,Z1298⟩,⟨Z2312,(R (R Z5762 u36 36) u100 100),Z2312,Z2312⟩,⟨Z3123,(R Z6891 u70 70),Z3123,Z3123⟩⟩,⟨⟨(R u65 Z450 65),(R Z4444 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5179,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5838 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),Z7114,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,Z4604,Z669,Z669⟩,⟨Z1871,(R (R Z5471 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2684,(R Z6084 u70 70),Z2684,Z2684⟩,⟨Z3619,(R (R Z7253 u18 18) u82 82),Z3619,Z3619⟩⟩,⟨⟨Z917,Z4813,Z917,Z917⟩,⟨Z2109,(R Z5656 u106 106),Z2109,Z2109⟩,⟨Z2977,Z6535,Z2977,Z2977⟩,⟨Z3848,(R Z7711 u94 94),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4214 u36 36) u84 84) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5116,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2344,(R (R Z5778 u36 36) u100 100),Z2344,Z2344⟩,⟨Z3175,(R Z6928 u70 70),Z3175,Z3175⟩⟩,⟨⟨Z512,Z4484,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5231 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z5858,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,Z7144,Z3320,Z3320⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4649 u106 106),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1923,Z5538,Z1923,Z1923⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6148,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3668,(R (R Z7291 u18 18) u82 82),Z3668,Z3668⟩⟩,⟨⟨(R Z995 u24 24),(R Z4842 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2145,(R Z5687 u106 106),Z2145,Z2145⟩,⟨(R Z3015 u106 106),Z6611,(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3882,Z7754,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4016,Z7837,(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4873,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2217,Z5722,Z2217,Z2217⟩,⟨Z3087,(R Z6719 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z331 79),Z4348,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1395,Z5146,Z1395,Z1395⟩,⟨Z2365,(R Z5799 u106 106),Z2365,Z2365⟩,⟨(R u63 Z3238 63),(R Z7023 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z605 76),Z4534,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5267 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5960,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3467,(R (R Z7187 u18 18) u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z751 79),Z4708,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1983 40),(R Z5568 u106 106),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2849 127),(R (R Z6200 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3727,Z7629,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4134,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1277,Z4893,Z1277,Z1277⟩,⟨Z2254,Z5749,Z2254,Z2254⟩,⟨Z3111,Z6819,Z3111,Z3111⟩⟩,⟨⟨(R u1 Z414 1),Z4404,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1432 76),Z5164,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2395 u106 106),(R Z5820 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3259 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4580 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1786 u36 36),(R (R Z5295 u84 84) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),(R (R (R Z6036 u18 18) u70 70) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3577,(R (R Z7235 u18 18) u82 82),Z3577,Z3577⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4761 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 Z2039 40),(R (R Z5614 u36 36) u100 100),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u49 Z2932 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3765,Z7673,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4174,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,(R Z5070 u84 84),Z1307,Z1307⟩,⟨Z2326,(R (R Z5766 u36 36) u100 100),Z2326,Z2326⟩,⟨(R u63 Z3127 63),(R (R (R (R Z6906 u18 18) u70 70) u82 82) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z476,Z4454,Z476,Z476⟩,⟨Z1501,Z5186,Z1501,Z1501⟩,⟨(R u40 Z2465 40),(R Z5843 u106 106),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3293 127),(R Z7122 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z690,Z4612,Z690,Z690⟩,⟨Z1894,Z5510,Z1894,Z1894⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6102 u18 18) u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3635,(R (R Z7264 u18 18) u82 82),Z3635,Z3635⟩⟩,⟨⟨Z941,Z4817,Z941,Z941⟩,⟨(R Z2131 u106 106),Z5662,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2984,Z6548,Z2984,Z2984⟩,⟨Z3861,(R Z7726 u94 94),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4224 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1363,Z5122,Z1363,Z1363⟩,⟨Z2349,(R (R Z5782 u36 36) u100 100),Z2349,Z2349⟩,⟨Z3200,(R Z6978 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4494,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5240 u84 84) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),Z5865,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,Z7162,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z727 15),(R Z4660 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1928 40),(R (R Z5543 u36 36) u100 100),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u118 Z2793 118),Z6159,(R u118 Z2793 118),(R u118 Z2793 118)⟩,⟨Z3691,Z7329,Z3691,Z3691⟩⟩,⟨⟨(R Z1048 u22 22),(R Z4852 u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2149,Z5693,Z2149,Z2149⟩,⟨(R u63 Z3024 63),Z6619,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3927,Z7759,Z3927,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4030,Z7847,(R u65 Z21 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4877,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2225,Z5730,Z2225,Z2225⟩,⟨Z3095,Z6738,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z341 79),Z4366,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1401,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1401,Z1401⟩,⟨Z2369,Z5803,Z2369,Z2369⟩,⟨(R u63 Z3247 63),(R Z7033 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4550,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1712,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1712,Z1712⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5991,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3522,(R (R (R Z7216 u18 18) u82 82) u94 94),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z755 79),Z4716,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2016,Z5580,Z2016,Z2016⟩,⟨Z2859,(R (R Z6210 u18 18) u82 82),Z2859,Z2859⟩,⟨Z3737,(R Z7638 u94 94),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4146,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1286,Z4901,Z1286,Z1286⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R (R Z5754 u36 36) u100 100) u106 106),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3115,(R Z6838 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z426 1),Z4420,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,Z5170,Z1447,Z1447⟩,⟨(R Z2399 u106 106),Z5826,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3265 63),Z7063,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4588 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,(R Z5303 u84 84),Z1808,Z1808⟩,⟨Z2645,(R (R Z6059 u70 70) u94 94),Z2645,Z2645⟩,⟨Z3591,(R (R (R Z7240 u18 18) u82 82) u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z793 79),(R Z4770 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z2046 40),Z5626,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2947 113),Z6454,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3793,Z7684,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4186,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1318,Z5103,Z1318,Z1318⟩,⟨Z2330,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2330,Z2330⟩,⟨(R u127 Z3152 127),(R (R (R Z6912 u18 18) u70 70) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4462,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1507,Z5191,Z1507,Z1507⟩,⟨Z2496,(R Z5848 u106 106),Z2496,Z2496⟩,⟨(R u127 Z3297 127),(R Z7127 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z695,Z4628,Z695,Z695⟩,⟨Z1901,(R (R Z5522 u36 36) u100 100),Z1901,Z1901⟩,⟨(R u49 Z2719 49),Z6122,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,(R (R Z7278 u18 18) u82 82),Z3642,Z3642⟩⟩,⟨⟨(R Z965 u84 84),Z4823,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2137,(R (R Z5668 u36 36) u100 100),Z2137,Z2137⟩,⟨Z2995,Z6571,Z2995,Z2995⟩,⟨Z3873,Z7735,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4236 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1371,(R Z5131 u106 106),Z1371,Z1371⟩,⟨Z2353,(R (R Z5786 u36 36) u100 100),Z2353,Z2353⟩,⟨(R u118 Z3208 118),(R (R Z6989 u70 70) u94 94),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4502,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2533 113),(R Z5879 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,Z7167,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z734 15),(R Z4670 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z1935 40),(R (R Z5547 u36 36) u100 100),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u118 (R u86 Z2798 86) 118),(R (R (R Z6176 u18 18) u82 82) u85 85),(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,⟨Z3703,(R Z7345 u94 94),Z3703,Z3703⟩⟩,⟨⟨(R Z1151 u24 24),(R (R Z4859 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2153,Z5707,Z2153,Z2153⟩,⟨(R u127 Z3049 127),Z6659,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z3982 u84 84),Z7765,(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1260,Z4881,Z1260,Z1260⟩,⟨Z2237,(R Z5734 u106 106),Z2237,Z2237⟩,⟨Z3100,(R (R Z6748 u18 18) u82 82),Z3100,Z3100⟩⟩,⟨⟨Z349,(R (R Z4382 u36 36) u100 100),Z349,Z349⟩,⟨Z1409,(R (R Z5154 u36 36) u100 100),Z1409,Z1409⟩,⟨Z2378,Z5810,Z2378,Z2378⟩,⟨(R u127 Z3251 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4560 u36 36) u100 100),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1736 u36 36),(R (R (R Z5275 u36 36) u84 84) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),Z6011,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3540,(R (R Z7224 u18 18) u82 82),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z762 15),Z4726,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2025 u104 104),(R (R Z5598 u36 36) u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2892 88),(R (R Z6215 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3746,Z7644,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4156,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1291,(R Z5061 u84 84),Z1291,Z1291⟩,⟨(R u76 Z2287 76),(R (R Z5758 u36 36) u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3119,Z6847,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4432 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,(R Z5175 u106 106),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5834,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7107 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4596 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1813 u100 100),(R (R Z5464 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,(R Z6072 u70 70),Z2665,Z2665⟩,⟨Z3615,(R (R (R Z7247 u18 18) u82 82) u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4775 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2083,(R Z5636 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6495 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3829,(R Z7693 u94 94),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4206 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5108 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2340,(R (R Z5774 u36 36) u100 100),Z2340,Z2340⟩,⟨(R u127 Z3163 127),(R (R Z6921 u70 70) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4476 u36 36) u100 100),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1516,(R Z5222 u84 84),Z1516,Z1516⟩,⟨(R Z2504 u104 104),(R Z5852 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3316,Z7132,Z3316,Z3316⟩⟩,⟨⟨Z710,Z4638,Z710,Z710⟩,⟨Z1918,Z5531,Z1918,Z1918⟩,⟨(R u113 Z2738 113),Z6136,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,(R (R Z7284 u18 18) u82 82),Z3661,Z3661⟩⟩,⟨⟨Z978,(R Z4831 u106 106),Z978,Z978⟩,⟨Z2141,(R Z5673 u106 106),Z2141,Z2141⟩,⟨Z3006,Z6597,Z3006,Z3006⟩,⟨Z3878,Z7743,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z262,(R Z4244 u84 84),Z262,Z262⟩,⟨Z1381,Z5137,Z1381,Z1381⟩,⟨Z2357,Z5790,Z2357,Z2357⟩,⟨Z3215,(R Z6997 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u76 Z594 76),Z4512,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u88 Z1649 88),(R Z5255 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2537 113),(R Z5911 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R (R Z7175 u18 18) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z743 79),Z4682,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1955,(R Z5552 u106 106),Z1955,Z1955⟩,⟨(R u63 Z2814 63),(R (R Z6188 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3715,Z7356,Z3715,Z3715⟩⟩,⟨⟨(R u88 Z1162 88),(R (R Z4863 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2159,(R (R Z5711 u36 36) u100 100),Z2159,Z2159⟩,⟨(R u127 Z3057 127),Z6672,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3998,Z7786,Z3998,Z3998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4008,Z7814,(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4868,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2210,(R (R Z5716 u36 36) u100 100),Z2210,Z2210⟩,⟨Z3071,Z6691,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z309 15),Z4336,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1392,Z5143,Z1392,Z1392⟩,⟨Z2362,(R Z5796 u106 106),Z2362,Z2362⟩,⟨(R u63 Z3233 63),(R Z7012 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z602 76),Z4522,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5264 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),(R Z5955 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R (R Z7183 u18 18) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z748 79),Z4698,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,Z5562,Z1977,Z1977⟩,⟨(R u127 Z2840 127),(R (R Z6196 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3724,(R (R Z7443 u85 85) u94 94),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4122 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1268,(R Z4887 u106 106),Z1268,Z1268⟩,⟨Z2243,Z5739,Z2243,Z2243⟩,⟨Z3108,(R (R Z6761 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u88 Z385 88),Z4398,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u76 Z1426 76),Z5161,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2389,(R Z5817 u106 106),Z2389,Z2389⟩,⟨(R u127 Z3256 127),(R (R Z7047 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,(R (R Z4574 u36 36) u100 100),Z618,Z618⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5291 u84 84),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2623 113),(R Z6032 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3566,(R (R Z7230 u18 18) u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z786 79),Z4756,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z2033 40),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u49 Z2920 49),(R (R Z6222 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3762,Z7651,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4168,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1300,(R Z5067 u84 84),Z1300,Z1300⟩,⟨Z2317,(R (R Z5763 u36 36) u100 100),Z2317,Z2317⟩,⟨Z3124,(R (R (R Z6901 u18 18) u70 70) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),Z4448,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5181,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5839 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),Z7115,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z671,Z4606,Z671,Z671⟩,⟨Z1873,(R (R Z5472 u36 36) u100 100),Z1873,Z1873⟩,⟨(R Z2694 u100 100),(R Z6087 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3620,(R (R Z7254 u18 18) u82 82),Z3620,Z3620⟩⟩,⟨⟨Z922,Z4814,Z922,Z922⟩,⟨Z2121,Z5659,Z2121,Z2121⟩,⟨Z2978,Z6539,Z2978,Z2978⟩,⟨Z3854,(R Z7722 u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z4216 u36 36) u84 84) u100 100),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1341,(R (R Z5117 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2345,(R (R Z5779 u36 36) u100 100),Z2345,Z2345⟩,⟨Z3196,(R (R Z6971 u70 70) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z524 15),(R Z4486 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5232 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z5859,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z7146,Z3324,Z3324⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4652 u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1924,Z5539,Z1924,Z1924⟩,⟨(R u118 (R u86 Z2789 86) 118),Z6151,(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,⟨Z3686,(R Z7299 u85 85),Z3686,Z3686⟩⟩,⟨⟨Z1037,Z4848,Z1037,Z1037⟩,⟨Z2146,(R Z5689 u106 106),Z2146,Z2146⟩,⟨(R Z3016 u106 106),Z6612,(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3885,Z7755,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4020,Z7839,(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4874,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2218,Z5723,Z2218,Z2218⟩,⟨Z3091,(R (R Z6720 u70 70) u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z334 79),Z4352,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1396,Z5147,Z1396,Z1396⟩,⟨Z2366,(R Z5800 u106 106),Z2366,Z2366⟩,⟨(R u63 Z3239 63),(R Z7026 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z606 76),Z4538,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5268 u36 36) u84 84) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),(R (R Z5962 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3506,(R (R (R (R Z7191 u18 18) u82 82) u85 85) u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z752 79),Z4710,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1989,(R Z5569 u106 106),Z1989,Z1989⟩,⟨(R u127 Z2850 127),(R (R Z6202 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3729,(R Z7633 u94 94),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z35,Z4138,Z35,Z35⟩,⟨Z1282,Z4898,Z1282,Z1282⟩,⟨(R Z2263 u36 36),Z5751,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3112,Z6826,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z415 1),Z4406,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1436 76),(R Z5165 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2396 u106 106),(R Z5821 u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3260 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4582 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1787 u36 36),(R (R Z5296 u84 84) u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),(R (R Z6043 u70 70) u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3578,(R (R Z7237 u18 18) u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4764,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u40 Z2040 40),(R (R Z5615 u36 36) u100 100),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2940 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3769,Z7675,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4176,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1311,(R Z5072 u84 84),Z1311,Z1311⟩,⟨Z2327,(R (R Z5767 u36 36) u100 100),Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R (R (R Z6907 u18 18) u70 70) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z478,Z4456,Z478,Z478⟩,⟨Z1503,Z5187,Z1503,Z1503⟩,⟨Z2477,(R Z5845 u106 106),Z2477,Z2477⟩,⟨(R u127 Z3294 127),(R Z7123 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z691,Z4618,Z691,Z691⟩,⟨Z1896,(R (R Z5511 u36 36) u100 100),Z1896,Z1896⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6104 u18 18) u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3637,(R (R Z7267 u18 18) u82 82),Z3637,Z3637⟩⟩,⟨⟨Z960,Z4818,Z960,Z960⟩,⟨(R Z2133 u106 106),(R (R Z5663 u36 36) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2989,Z6551,Z2989,Z2989⟩,⟨Z3864,(R Z7727 u94 94),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4226 u84 84) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1364,Z5126,Z1364,Z1364⟩,⟨Z2350,(R (R Z5783 u36 36) u100 100),Z2350,Z2350⟩,⟨(R Z3201 u54 54),(R Z6979 u70 70),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4496,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5243 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),Z5869,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,Z7163,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),(R Z4662 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1929,(R (R (R Z5544 u36 36) u100 100) u106 106),Z1929,Z1929⟩,⟨(R u118 (R u86 Z2794 86) 118),(R (R Z6170 u18 18) u82 82),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3697,Z7339,Z3697,Z3697⟩⟩,⟨⟨Z1129,Z4855,Z1129,Z1129⟩,⟨Z2150,Z5696,Z2150,Z2150⟩,⟨(R u63 Z3025 63),Z6628,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3931,Z7760,Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4032,Z7850,(R u65 Z22 65)⟩,⟨Z1235,Z4878,Z1235,Z1235⟩,⟨Z2229,Z5731,Z2229,Z2229⟩,⟨Z3096,Z6742,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z343 79),Z4370,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1403,(R (R Z5151 u36 36) u100 100),Z1403,Z1403⟩,⟨Z2370,Z5805,Z2370,Z2370⟩,⟨(R u127 Z3248 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4554 u36 36) u100 100),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1733 u36 36),(R (R (R Z5272 u36 36) u84 84) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2575 113),Z5999,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3524,(R (R Z7217 u18 18) u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z757 79),Z4718,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2019,Z5581,Z2019,Z2019⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z6211 u18 18) u82 82),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3739,(R Z7639 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4150 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1287,Z4902,Z1287,Z1287⟩,⟨Z2274,(R (R Z5755 u36 36) u100 100),Z2274,Z2274⟩,⟨Z3116,Z6842,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z434 65),Z4422,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,(R Z5172 u106 106),Z1452,Z1452⟩,⟨(R Z2400 u106 106),Z5827,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3266 63),Z7064,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4590,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1809,(R Z5312 u84 84),Z1809,Z1809⟩,⟨Z2647,(R Z6063 u70 70),Z2647,Z2647⟩,⟨Z3593,(R (R (R Z7243 u18 18) u82 82) u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z794 79),(R Z4771 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 Z2050 40),(R Z5632 u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u113 Z2952 113),Z6464,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3794,Z7686,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4188,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1324,Z5104,Z1324,Z1324⟩,⟨Z2331,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2331,Z2331⟩,⟨(R u127 Z3153 127),(R (R (R Z6914 u18 18) u70 70) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4466,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1510,Z5192,Z1510,Z1510⟩,⟨(R Z2501 u104 104),(R Z5849 u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3298 127),Z7128,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z696,Z4632,Z696,Z696⟩,⟨Z1906,(R Z5525 u106 106),Z1906,Z1906⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6128 u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3644,(R (R Z7279 u18 18) u82 82),Z3644,Z3644⟩⟩,⟨⟨(R Z966 u84 84),Z4825,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2138,(R (R Z5669 u36 36) u100 100),Z2138,Z2138⟩,⟨Z2998,Z6572,Z2998,Z2998⟩,⟨Z3874,Z7737,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4238 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1375,Z5134,Z1375,Z1375⟩,⟨Z2354,(R (R Z5787 u36 36) u100 100),Z2354,Z2354⟩,⟨Z3209,(R (R Z6991 u70 70) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),Z4504,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,(R Z5249 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2534 113),Z5883,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,Z7169,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z735 15),(R Z4672 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u40 Z1937 40),(R (R Z5548 u36 36) u100 100),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u118 (R u86 Z2799 86) 118),(R (R Z6182 u18 18) u82 82),(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,⟨Z3706,(R Z7348 u94 94),Z3706,Z3706⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z4860 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,(R (R Z5708 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u127 Z3050 127),Z6660,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R Z3984 u84 84),Z7767,(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1262,Z4882,Z1262,Z1262⟩,⟨Z2238,(R Z5735 u106 106),Z2238,Z2238⟩,⟨Z3101,(R (R Z6752 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨Z353,(R (R Z4384 u36 36) u100 100),Z353,Z353⟩,⟨Z1412,(R (R Z5155 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2382,Z5811,Z2382,Z2382⟩,⟨(R u127 Z3252 127),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z614 76),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1737,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1737,Z1737⟩,⟨(R u49 Z2609 49),Z6015,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3543,(R (R Z7226 u18 18) u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z766 15),Z4728,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2027 u104 104),(R Z5601 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u118 Z2896 118),(R (R Z6216 u18 18) u82 82),(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3756,Z7646,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4160,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1292,(R Z5062 u84 84),Z1292,Z1292⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R Z5759 u36 36) u100 100),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3120,Z6873,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z446 65),Z4434,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,(R Z5176 u106 106),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5835,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),Z7108,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4598,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1814 u100 100),(R (R Z5465 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2670 u36 36),(R Z6079 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3616,(R (R Z7249 u18 18) u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4777 u84 84) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2084,(R Z5637 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R Z6499 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3830,(R Z7696 u94 94),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z139,(R Z4208 u84 84),Z139,Z139⟩,⟨(R Z1337 u94 94),Z5111,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2341,(R (R Z5775 u36 36) u100 100),Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R Z6922 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4478,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1519,(R Z5224 u84 84),Z1519,Z1519⟩,⟨(R Z2505 u104 104),Z5853,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3317,Z7133,Z3317,Z3317⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4640,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1919,(R (R Z5532 u36 36) u100 100),Z1919,Z1919⟩,⟨(R u113 Z2743 113),Z6139,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3663,(R (R Z7286 u18 18) u82 82),Z3663,Z3663⟩⟩,⟨⟨Z979,Z4836,Z979,Z979⟩,⟨Z2142,Z5676,Z2142,Z2142⟩,⟨(R Z3012 u106 106),Z6600,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3879,Z7744,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4246 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1382,(R (R Z5138 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2358,Z5792,Z2358,Z2358⟩,⟨(R u118 Z3217 118),(R Z6998 u70 70),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4514 u36 36) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u88 Z1650 88),(R Z5257 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2538 113),Z5915,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,(R (R Z7176 u18 18) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z744 79),Z4684,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u118 Z1956 118),Z5554,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u63 Z2815 63),(R (R (R Z6190 u18 18) u82 82) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3716,Z7361,Z3716,Z3716⟩⟩,⟨⟨(R u88 Z1165 88),(R (R Z4864 u36 36) u100 100),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2162,(R (R Z5712 u36 36) u100 100),Z2162,Z2162⟩,⟨(R u127 Z3061 127),Z6675,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z4000,Z7793,Z4000,Z4000⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4010 u36 36) u100 100),Z7833,(R u1 Z6 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4869 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2212,(R Z5718 u106 106),Z2212,Z2212⟩,⟨Z3085,(R Z6713 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z320 15),Z4340,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1393,Z5144,Z1393,Z1393⟩,⟨Z2363,(R Z5797 u106 106),Z2363,Z2363⟩,⟨(R u63 Z3235 63),(R Z7015 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z603 76),Z4524,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5265 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),(R Z5956 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,(R (R Z7184 u18 18) u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z749 79),Z4700,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1978 40),Z5563,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2846 127),(R (R Z6198 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3725,(R Z7485 u85 85),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4124 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1273,(R Z4888 u106 106),Z1273,Z1273⟩,⟨Z2245,Z5741,Z2245,Z2245⟩,⟨Z3109,(R (R Z6763 u18 18) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4400,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1427,Z5162,Z1427,Z1427⟩,⟨Z2390,(R Z5818 u106 106),Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R (R Z7048 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4576 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1763 u106 106),(R (R Z5292 u84 84) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2624 113),(R (R (R Z6034 u18 18) u70 70) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,(R (R Z7233 u18 18) u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z787 79),Z4757,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z2034 40),(R (R Z5611 u36 36) u100 100),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u49 Z2921 49),(R (R Z6223 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3763,Z7659,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4170,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1301,(R Z5068 u84 84),Z1301,Z1301⟩,⟨Z2318,(R (R Z5764 u36 36) u100 100),Z2318,Z2318⟩,⟨(R u63 Z3125 63),(R (R (R (R Z6902 u18 18) u70 70) u82 82) u85 85),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z455,Z4450,Z455,Z455⟩,⟨(R Z1496 u94 94),Z5183,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),Z7117,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,Z4608,Z688,Z688⟩,⟨Z1874,(R Z5474 u106 106),Z1874,Z1874⟩,⟨(R Z2695 u84 84),(R Z6088 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3632,(R (R Z7256 u18 18) u82 82),Z3632,Z3632⟩⟩,⟨⟨Z923,Z4815,Z923,Z923⟩,⟨Z2122,Z5660,Z2122,Z2122⟩,⟨Z2981,Z6540,Z2981,Z2981⟩,⟨Z3858,(R Z7723 u94 94),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4218 u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1356,Z5118,Z1356,Z1356⟩,⟨Z2347,(R (R Z5780 u36 36) u100 100),Z2347,Z2347⟩,⟨(R Z3198 u54 54),(R Z6972 u70 70),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4488 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5236 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),Z5860,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,Z7158,Z3325,Z3325⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4656 u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u40 Z1925 40),Z5541,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u118 Z2790 118),Z6155,(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3689,(R Z7304 u85 85),Z3689,Z3689⟩⟩,⟨⟨Z1038,(R (R Z4849 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2147,(R Z5691 u106 106),Z2147,Z2147⟩,⟨(R Z3017 u106 106),Z6615,(R Z3017 u106 106),(R Z3017 u106 106)⟩,⟨Z3886,Z7756,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4024 u106 106),Z7843,(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4875,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2223,(R Z5725 u106 106),Z2223,Z2223⟩,⟨Z3093,(R Z6727 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z335 79),Z4356,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1398,(R (R Z5148 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2367,(R Z5801 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3242 63),(R Z7027 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u76 Z607 76),Z4542,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3510,(R (R (R Z7197 u18 18) u82 82) u85 85),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z753 79),Z4712,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2003,(R Z5571 u106 106),Z2003,Z2003⟩,⟨(R u127 Z2852 127),(R (R Z6203 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,(R Z7635 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4140,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1283,Z4899,Z1283,Z1283⟩,⟨(R (R Z2266 u12 12) u36 36),Z5752,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3113,Z6828,Z3113,Z3113⟩⟩,⟨⟨(R u1 Z421 1),Z4410,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u76 Z1439 76),Z5166,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2397 u106 106),(R Z5822 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3261 127),Z7058,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4584 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1788 u36 36),(R (R Z5297 u84 84) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6054 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,(R (R (R Z7238 u18 18) u82 82) u94 94),Z3579,Z3579⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4765,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u40 Z2044 40),(R (R Z5616 u36 36) u100 100),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u113 Z2943 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3773,Z7677,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4178,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1314 u18 18),(R (R Z5092 u36 36) u100 100),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2328,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2328,Z2328⟩,⟨(R u63 Z3140 63),(R (R (R Z6908 u18 18) u70 70) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4458,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1504,Z5188,Z1504,Z1504⟩,⟨Z2492,(R Z5846 u106 106),Z2492,Z2492⟩,⟨(R u127 Z3295 127),(R Z7124 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z693,Z4620,Z693,Z693⟩,⟨Z1897,(R Z5514 u106 106),Z1897,Z1897⟩,⟨(R (R Z2699 u84 84) u100 100),Z6108,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3639,(R (R Z7268 u18 18) u82 82),Z3639,Z3639⟩⟩,⟨⟨Z961,(R Z4819 u106 106),Z961,Z961⟩,⟨(R Z2134 u106 106),(R (R Z5664 u36 36) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2990,Z6555,Z2990,Z2990⟩,⟨Z3866,(R Z7729 u94 94),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4230 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1366,Z5127,Z1366,Z1366⟩,⟨Z2351,(R (R Z5784 u36 36) u100 100),Z2351,Z2351⟩,⟨(R Z3202 u54 54),(R (R Z6982 u70 70) u94 94),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4498,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1606,(R Z5245 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2531 113),Z5870,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,Z7164,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z731 15),(R Z4664 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1931,(R (R Z5545 u36 36) u100 100),Z1931,Z1931⟩,⟨(R u118 (R u86 Z2795 86) 118),(R (R Z6172 u18 18) u82 82),(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,⟨Z3699,Z7340,Z3699,Z3699⟩⟩,⟨⟨Z1141,Z4857,Z1141,Z1141⟩,⟨Z2151,Z5704,Z2151,Z2151⟩,⟨(R u63 Z3037 63),Z6655,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3978,Z7762,Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1236,Z4879,Z1236,Z1236⟩,⟨Z2230,(R Z5732 u106 106),Z2230,Z2230⟩,⟨Z3097,Z6744,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z344 79),Z4374,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1405,(R (R Z5152 u36 36) u100 100),Z1405,Z1405⟩,⟨Z2376,Z5806,Z2376,Z2376⟩,⟨(R u127 Z3249 127),(R (R (R Z7038 u18 18) u82 82) u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4556 u36 36) u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1734 u36 36),(R (R (R Z5273 u36 36) u84 84) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2596 49),Z6000,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3536,(R (R Z7222 u18 18) u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z760 15),Z4720,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2022,Z5583,Z2022,Z2022⟩,⟨(R u118 Z2886 118),(R (R Z6212 u18 18) u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3741,(R Z7640 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4152 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1288,(R Z5059 u84 84),Z1288,Z1288⟩,⟨(R u76 Z2275 76),(R (R Z5756 u36 36) u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3117,Z6844,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z437 65),Z4426,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1456,(R Z5173 u106 106),Z1456,Z1456⟩,⟨Z2401,Z5832,Z2401,Z2401⟩,⟨(R u63 Z3267 63),Z7067,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4592,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1810,(R (R Z5421 u36 36) u100 100),Z1810,Z1810⟩,⟨Z2654,(R Z6067 u70 70),Z2654,Z2654⟩,⟨Z3613,(R (R (R Z7244 u18 18) u82 82) u94 94),Z3613,Z3613⟩⟩,⟨⟨Z811,(R Z4773 u84 84),Z811,Z811⟩,⟨(R u40 (R Z2051 u36 36) 40),(R Z5633 u106 106),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨(R u113 Z2953 113),Z6470,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3799,(R Z7689 u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4198 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1330,(R (R Z5105 u36 36) u100 100),Z1330,Z1330⟩,⟨Z2338,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R (R (R Z6916 u18 18) u70 70) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z491,Z4470,Z491,Z491⟩,⟨Z1512,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1512,Z1512⟩,⟨(R Z2502 u104 104),(R Z5850 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3299 127),Z7129,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z697,Z4634,Z697,Z697⟩,⟨Z1911,Z5528,Z1911,Z1911⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6131,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3645,(R (R Z7282 u18 18) u82 82),Z3645,Z3645⟩⟩,⟨⟨(R Z967 u84 84),Z4827,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2139,(R (R Z5670 u36 36) u100 100),Z2139,Z2139⟩,⟨Z3002,Z6584,Z3002,Z3002⟩,⟨Z3875,Z7740,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4240 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1376,Z5135,Z1376,Z1376⟩,⟨Z2355,(R (R Z5788 u36 36) u100 100),Z2355,Z2355⟩,⟨(R u118 Z3211 118),(R Z6993 u70 70),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z557 79),Z4506,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),(R (R Z5251 u84 84) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2535 113),(R (R Z5886 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3380,Z7171,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z741 15),Z4676,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z1939 40),(R (R Z5549 u36 36) u100 100),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u118 Z2800 118),(R (R Z6184 u18 18) u82 82),(R u118 Z2800 118),(R u118 Z2800 118)⟩,⟨Z3707,(R Z7349 u94 94),Z3707,Z3707⟩⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z4861 u36 36) u100 100) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,(R (R Z5709 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z6663,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3994,Z7770,Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1264,(R Z4883 u106 106),Z1264,Z1264⟩,⟨Z2240,(R Z5736 u106 106),Z2240,Z2240⟩,⟨Z3105,(R (R (R Z6753 u18 18) u82 82) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u40 Z357 40),Z4386,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1421,(R (R Z5156 u36 36) u100 100),Z1421,Z1421⟩,⟨Z2383,Z5812,Z2383,Z2383⟩,⟨(R u127 Z3253 127),(R (R Z7043 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z615 76),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5278 u84 84) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2610 49),Z6016,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3557,(R (R (R Z7227 u18 18) u82 82) u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z767 15),Z4730,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2028 u104 104),Z5606,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u118 (R u88 Z2898 88) 118),(R (R Z6218 u18 18) u82 82),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,⟨Z3758,Z7647,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z88,(R Z4162 u106 106),Z88,Z88⟩,⟨Z1294,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1294,Z1294⟩,⟨Z2295,(R (R Z5760 u36 36) u100 100),Z2295,Z2295⟩,⟨Z3121,Z6878,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z447 65),Z4436,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R Z5177 u106 106),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5836,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3271 63),Z7112,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4600,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z5466 u36 36) u100 100) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2671 u36 36),(R Z6080 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3617,(R (R Z7251 u18 18) u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4782 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2104,Z5638,Z2104,Z2104⟩,⟨Z2961,(R Z6511 u94 94),Z2961,Z2961⟩,⟨Z3832,(R Z7708 u94 94),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z141,(R Z4210 u84 84),Z141,Z141⟩,⟨(R Z1338 u82 82),Z5112,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2342,(R (R Z5776 u36 36) u100 100),Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R Z6924 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z502,Z4480,Z502,Z502⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5225 u36 36) u84 84) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z5855,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7134,Z3318,Z3318⟩⟩,⟨⟨(R Z719 u70 70),Z4644,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1920,Z5533,Z1920,Z1920⟩,⟨(R u118 Z2781 118),Z6140,(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3665,(R (R Z7287 u18 18) u82 82),Z3665,Z3665⟩⟩,⟨⟨Z980,Z4838,Z980,Z980⟩,⟨Z2143,Z5677,Z2143,Z2143⟩,⟨Z3013,Z6607,Z3013,Z3013⟩,⟨Z3880,Z7745,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z4250 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1388,Z5139,Z1388,Z1388⟩,⟨Z2359,Z5793,Z2359,Z2359⟩,⟨(R u118 Z3220 118),(R Z7000 u70 70),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4516 u36 36) u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1655 u94 94),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2539 113),Z5931,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3452,(R (R (R Z7177 u18 18) u82 82) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),Z4690,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u118 Z1958 118),Z5555,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u63 Z2826 63),(R (R (R Z6192 u18 18) u82 82) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3718,Z7387,Z3718,Z3718⟩⟩,⟨⟨Z1174,(R (R Z4865 u36 36) u100 100),Z1174,Z1174⟩,⟨Z2189,(R (R Z5713 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6676,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4002,Z7804,Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4012 u36 36) u100 100),Z7836,(R u1 Z8 1)⟩,⟨(R u88 Z1218 88),Z4872,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2214,Z5721,Z2214,Z2214⟩,⟨Z3086,(R (R (R Z6714 u18 18) u70 70) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z328 79),(R Z4344 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1394,Z5145,Z1394,Z1394⟩,⟨Z2364,(R Z5798 u106 106),Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R Z7022 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4526 u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5266 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z5959,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,(R (R Z7185 u18 18) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z750 79),Z4706,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1980 40),(R Z5567 u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z2847 127),(R (R Z6199 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3726,Z7575,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4132,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1274,Z4892,Z1274,Z1274⟩,⟨Z2248,Z5742,Z2248,Z2248⟩,⟨Z3110,Z6767,Z3110,Z3110⟩⟩,⟨⟨Z406,Z4402,Z406,Z406⟩,⟨(R u76 Z1430 76),Z5163,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2394,(R Z5819 u106 106),Z2394,Z2394⟩,⟨(R u127 Z3258 127),(R (R Z7049 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4578 u36 36) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1765,(R (R Z5294 u84 84) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R (R (R Z6035 u18 18) u70 70) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R (R Z7234 u18 18) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4758 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z2038 40),(R (R Z5613 u36 36) u100 100),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u49 Z2927 49),(R (R Z6224 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3764,Z7663,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4172,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1304,(R Z5069 u84 84),Z1304,Z1304⟩,⟨Z2319,(R (R Z5765 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u63 Z3126 63),(R (R (R Z6905 u18 18) u70 70) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z459,Z4452,Z459,Z459⟩,⟨(R (R Z1497 u85 85) u94 94),Z5184,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2454,(R Z5842 u106 106),Z2454,Z2454⟩,⟨(R u127 Z3292 127),(R Z7118 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,Z4610,Z689,Z689⟩,⟨Z1893,(R Z5490 u106 106),Z1893,Z1893⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6091 u70 70),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3633,(R (R Z7260 u18 18) u82 82),Z3633,Z3633⟩⟩,⟨⟨Z924,(R (R Z4816 u36 36) u100 100),Z924,Z924⟩,⟨(R Z2130 u106 106),Z5661,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2983,Z6547,Z2983,Z2983⟩,⟨Z3860,(R Z7724 u94 94),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4222 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1362,(R Z5120 u106 106),Z1362,Z1362⟩,⟨Z2348,(R (R Z5781 u36 36) u100 100),Z2348,Z2348⟩,⟨(R Z3199 u54 54),(R Z6974 u70 70),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4492,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z5861,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,Z7159,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z726 15),(R Z4658 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u40 Z1926 40),(R (R Z5542 u36 36) u100 100),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6156,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3690,(R Z7321 u94 94),Z3690,Z3690⟩⟩,⟨⟨(R Z1046 u22 22),Z4851,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2148,(R Z5692 u106 106),Z2148,Z2148⟩,⟨Z3018,Z6616,Z3018,Z3018⟩,⟨(R Z3907 u84 84),Z7758,(R Z3907 u84 84),(R Z3907 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4028,Z7845,(R u65 Z20 65)⟩,⟨(R u88 Z1228 88),(R Z4876 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2224,Z5726,Z2224,Z2224⟩,⟨Z3094,(R Z6737 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z340 79),Z4360,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1399,(R (R Z5149 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2368,Z5802,Z2368,Z2368⟩,⟨(R u63 Z3244 63),(R Z7030 u70 70),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4544,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z5987 u94 94),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3521,(R (R Z7215 u18 18) u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z754 79),Z4714,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2015,Z5577,Z2015,Z2015⟩,⟨Z2855,(R (R Z6204 u18 18) u82 82),Z2855,Z2855⟩,⟨Z3735,(R Z7637 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4142,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1285,Z4900,Z1285,Z1285⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z5753 u36 36) u100 100),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3114,(R Z6835 u94 94),Z3114,Z3114⟩⟩,⟨⟨(R u1 Z424 1),Z4418,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1442 u84 84),Z5169,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2398,Z5824,Z2398,Z2398⟩,⟨(R u127 Z3263 127),Z7062,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4586 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1789 u36 36),(R Z5299 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6056 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,(R (R (R Z7239 u18 18) u82 82) u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z792 79),Z4767,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z2045 40),(R Z5618 u106 106),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u113 Z2946 113),(R Z6332 u85 85),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3774,Z7681,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4180,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1317,(R Z5095 u106 106),Z1317,Z1317⟩,⟨Z2329,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2329,Z2329⟩,⟨(R u127 Z3151 127),(R (R (R Z6909 u18 18) u70 70) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z484,Z4460,Z484,Z484⟩,⟨Z1506,Z5189,Z1506,Z1506⟩,⟨Z2493,(R Z5847 u106 106),Z2493,Z2493⟩,⟨(R u127 Z3296 127),(R Z7125 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z694,(R Z4624 u106 106),Z694,Z694⟩,⟨Z1899,Z5521,Z1899,Z1899⟩,⟨Z2700,(R Z6112 u85 85),Z2700,Z2700⟩,⟨Z3641,(R (R Z7271 u18 18) u82 82),Z3641,Z3641⟩⟩,⟨⟨(R Z964 u84 84),Z4822,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2135,(R (R (R Z5665 u36 36) u100 100) u106 106),Z2135,Z2135⟩,⟨Z2992,Z6559,Z2992,Z2992⟩,⟨Z3868,(R Z7731 u94 94),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4234 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1369,(R (R Z5128 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2352,(R (R Z5785 u36 36) u100 100),Z2352,Z2352⟩,⟨(R Z3203 u54 54),(R (R Z6988 u70 70) u94 94),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z550 79),Z4500,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),(R Z5247 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2532 113),Z5875,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,Z7166,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z732 15),(R Z4668 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1933,(R (R Z5546 u36 36) u100 100),Z1933,Z1933⟩,⟨(R u118 (R u86 Z2797 86) 118),(R (R (R Z6174 u18 18) u82 82) u85 85),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3701,(R Z7343 u94 94),Z3701,Z3701⟩⟩,⟨⟨Z1142,Z4858,Z1142,Z1142⟩,⟨Z2152,Z5706,Z2152,Z2152⟩,⟨(R u127 Z3045 127),Z6656,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3980,Z7763,Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4036,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1238,Z4880,Z1238,Z1238⟩,⟨Z2236,(R Z5733 u106 106),Z2236,Z2236⟩,⟨Z3099,Z6747,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z346 79),Z4378,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1407,(R (R Z5153 u36 36) u100 100),Z1407,Z1407⟩,⟨Z2377,Z5807,Z2377,Z2377⟩,⟨(R u127 Z3250 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4558 u36 36) u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1735 u36 36),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2597 49),Z6008,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3539,(R (R Z7223 u18 18) u82 82),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z761 15),Z4724,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2024 u104 104),Z5585,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z6214 u18 18) u82 82),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,⟨Z3745,(R Z7642 u94 94),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4154,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1289,(R Z5060 u84 84),Z1289,Z1289⟩,⟨(R u76 Z2278 76),(R (R Z5757 u36 36) u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3118,Z6845,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4430 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1464,(R Z5174 u106 106),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5833,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7072 u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4594 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1812 u100 100),(R (R Z5454 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2660,(R Z6071 u70 70),Z2660,Z2660⟩,⟨Z3614,(R (R (R Z7245 u18 18) u82 82) u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z5634 u106 106),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u113 Z2955 113),Z6482,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3823,(R Z7692 u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4202 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5106,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2339,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R Z6920 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4474 u36 36) u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1513,(R (R Z5215 u84 84) u106 106),Z1513,Z1513⟩,⟨Z2503,(R Z5851 u106 106),Z2503,Z2503⟩,⟨(R u127 Z3300 127),Z7131,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z704,Z4636,Z704,Z704⟩,⟨Z1912,Z5529,Z1912,Z1912⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6132,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3647,(R (R Z7283 u18 18) u82 82),Z3647,Z3647⟩⟩,⟨⟨Z969,(R (R Z4828 u36 36) u100 100),Z969,Z969⟩,⟨Z2140,(R (R Z5671 u36 36) u100 100),Z2140,Z2140⟩,⟨Z3004,Z6587,Z3004,Z3004⟩,⟨Z3876,Z7742,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4242 u84 84),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1377,Z5136,Z1377,Z1377⟩,⟨Z2356,(R Z5789 u106 106),Z2356,Z2356⟩,⟨(R u118 Z3214 118),(R Z6996 u70 70),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u76 Z593 76),Z4510,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1631 u24 24),(R Z5254 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2536 113),Z5903,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R (R (R Z7173 u18 18) u82 82) u85 85),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),Z4680,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1942,(R (R Z5550 u36 36) u100 100),Z1942,Z1942⟩,⟨Z2806,(R (R Z6186 u18 18) u82 82),Z2806,Z2806⟩,⟨Z3710,(R Z7350 u94 94),Z3710,Z3710⟩⟩,⟨⟨(R u88 Z1161 88),(R (R Z4862 u36 36) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2156,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z6669,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3996,Z7783,Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4046,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1265,(R Z4884 u106 106),Z1265,Z1265⟩,⟨Z2241,(R Z5737 u106 106),Z2241,Z2241⟩,⟨Z3106,(R (R Z6759 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u40 Z366 40),Z4388,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u76 Z1423 76),(R Z5158 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2384,Z5813,Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R (R Z7044 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4568 u36 36) u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5281 u84 84),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2621 113),Z6028,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3559,(R (R Z7228 u18 18) u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z768 15),Z4732,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2029,Z5607,Z2029,Z2029⟩,⟨(R u118 (R u88 Z2900 88) 118),(R (R Z6219 u18 18) u82 82),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,⟨Z3759,Z7648,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4164 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1295,(R Z5064 u84 84),Z1295,Z1295⟩,⟨Z2300,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2300,Z2300⟩,⟨Z3122,(R Z6889 u70 70),Z3122,Z3122⟩⟩,⟨⟨(R u65 Z449 65),Z4440,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,Z5178,Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5837,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),Z7113,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4602,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,(R (R Z5469 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2678,(R Z6083 u70 70),Z2678,Z2678⟩,⟨Z3618,(R (R Z7252 u18 18) u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4806 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,(R (R Z5653 u36 36) u100 100),Z2107,Z2107⟩,⟨Z2965,(R Z6520 u94 94),Z2965,Z2965⟩,⟨Z3847,(R Z7709 u94 94),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4212 u84 84),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5114,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2343,(R (R Z5777 u36 36) u100 100),Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z6927 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4482,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5226 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z5856,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,Z7136,Z3319,Z3319⟩⟩,⟨⟨(R Z720 u94 94),Z4648,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1922,(R Z5535 u106 106),Z1922,Z1922⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6147,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3666,(R (R Z7289 u18 18) u82 82),Z3666,Z3666⟩⟩,⟨⟨Z990,(R (R Z4839 u36 36) u100 100),Z990,Z990⟩,⟨Z2144,Z5678,Z2144,Z2144⟩,⟨(R Z3014 u106 106),Z6608,(R Z3014 u106 106),(R Z3014 u106 106)⟩,⟨Z3881,Z7747,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z300,(R (R Z4330 u36 36) u100 100),Z300,Z300⟩,⟨Z1389,(R Z5141 u106 106),Z1389,Z1389⟩,⟨Z2360,Z5794,Z2360,Z2360⟩,⟨(R Z3226 u94 94),(R Z7010 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u76 Z600 76),Z4518,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1659,(R Z5259 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2540 113),Z5939,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R (R Z7178 u18 18) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z746 79),Z4692,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u118 Z1967 118),Z5556,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u127 Z2834 127),(R (R Z6194 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,Z7391,Z3719,Z3719⟩⟩,⟨⟨(R Z1181 u85 85),(R (R Z4866 u36 36) u100 100),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2191,(R (R Z5714 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z6679,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4004,Z7807,Z4004,Z4004⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29265 ok29265)
