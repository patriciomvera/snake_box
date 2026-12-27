import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s40070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 8117369124431514189862) (lf 57349)) (node (lf 3825541159) (lf 1080987066810892384) (lf 3825541159) (lf 3825541159)) (node (lf 8634004080183119200394) (lf 7084360467899201519662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 122608834936902) (lf 16846250187) (lf 16846250187))) (node (node (lf 9740205152083120300036) (lf 3440975) (lf 8560118010396182773810) (lf 9740205152083120300036)) (node (lf 11363716797751741530132) (lf 12482723880) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134155184144532) (lf 9150503900445091135552) (lf 134155184144532) (lf 134155184144532)) (node (lf 68727329300533) (lf 7231871349203642138632) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10134659219) (lf 3187075) (lf 8560280143281303289912) (lf 10134659219)) (node (lf 16845856947) (lf 138552156323916) (lf 16845856947) (lf 16845856947)) (node (lf 14832853197) (lf 122609640030271) (lf 14832853197) (lf 14832853197)) (node (lf 1153058410315186360) (lf 990883183660941324) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 990879889489084564) (lf 89620666974236) (lf 14764703832) (lf 990879889489084564)) (node (lf 1630279) (lf 8265105201110486532124) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 122606687289382) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 91269397528596) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597575) (lf 3277107) (lf 11140792358) (lf 1597575)) (node (lf 25841409253391) (lf 131951059927056) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960038027460) (lf 9298167915131978907694) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211023) (lf 14764728412) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 3391835) (lf 9002902918560800620594) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 123156980039726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 9150666030031676768320) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 7305712368694143107080) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836931262867980292) (lf 9664225296) (lf 115461874925636) (lf 10182836931262867980292)) (node (lf 1482909) (lf 136354475212896) (lf 1482909) (lf 1482909)) (node (lf 1826911) (lf 122604674023432) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 891813885987192844) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 131952334995496) (lf 9003056064037875679324) (lf 1269911)) (node (lf 8486466157489772093634) (lf 864790088797028392) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927751) (lf 134155384815658) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 7453286327881157722132) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 882806686598234154) (lf 4630683653)) (node (lf 1974465) (lf 7084387473004291375120) (lf 1974465) (lf 1974465)) (node (lf 1071978770998018190) (lf 8855337974269622157364) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946281) (lf 122610311200856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301739535) (lf 3195235) (lf 1044932977333436466) (lf 5301739535)) (node (lf 35737953558581) (lf 109963377180726) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357895706) (lf 8855446071655795523656) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880279) (lf 8560172030501967134728) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 13087506460) (lf 1044942872938086468) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 7527082315773431414812) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 141302345474209) (lf 1826828) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050845) (lf 107759387836428) (lf 17249050845) (lf 17249050845))) (node (node (lf 6510092321) (lf 918841538850160698) (lf 6510092321) (lf 6510092321)) (node (lf 12101460469257547055112) (lf 963875879145439272) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66527500754985) (lf 1099000916571226162) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178765) (lf 9002893894868871446548) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 1098987168514752554) (lf 13355786375)) (node (lf 133603213631667) (lf 10469310492) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 7379562422871689527354) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 74774038544392) (lf 7718199347) (lf 7718199347))) (node (node (lf 18143082815497) (lf 3441009) (lf 111063023042616) (lf 18143082815497)) (node (lf 136901614297269) (lf 136352327729216) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 9298239989218691383372) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943288) (lf 990866692060708872) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698373275) (lf 13691543628) (lf 1098987168515063878) (lf 14698373275)) (node (lf 1663171) (lf 9298023790048298139676) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1004418175557320724) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 16375513100) (lf 2056431) (lf 2056431))) (node (node (lf 1368103) (lf 1080973872671359048) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1080976068271767592) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915977) (lf 13153894463) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326229) (lf 81371108933652) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3326247) (lf 101166210285606) (lf 155655)) (node (lf 57728185999399) (lf 9664004112) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458688581) (lf 7896071250339426730030) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930661) (lf 1004418179181199434) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 900799099506311300) (lf 3162451) (lf 7748515314347014651954) (lf 900799099506311300)) (node (lf 12148170901) (lf 13825065000) (lf 12148170901) (lf 12148170901)) (node (lf 48934106587159) (lf 9150512907644345892928) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724918087124272316468) (lf 747672312182259720) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013723795) (lf 3416479) (lf 9003056044246666379320) (lf 12013723795)) (node (lf 1581243) (lf 136353267253326) (lf 1581243) (lf 1581243)) (node (lf 121510733389981) (lf 666607515869544456) (lf 121510733389981) (lf 121510733389981)) (node (lf 8389615723) (lf 101158828195852) (lf 8389615723) (lf 8389615723))) (node (node (lf 516129) (lf 864776894858919964) (lf 127558113624156) (lf 516129)) (node (lf 47834057990151) (lf 9150593952646429409308) (lf 47834057990151) (lf 47834057990151)) (node (lf 893029) (lf 122607492284458) (lf 893029) (lf 893029)) (node (lf 8657838145) (lf 9002758786880050085908) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335443) (lf 3391797) (lf 134151559610406) (lf 1335443)) (node (lf 11142328850567594819598) (lf 7084252365015470014480) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120960038027460) (lf 7896026217641687826484) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449731119) (lf 15571083368) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559941) (lf 3178845) (lf 115460666966066) (lf 15944059559941)) (node (lf 135802102669491) (lf 100067638165556) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882121) (lf 8043699260418551283784) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023543) (lf 9002812823478508863496) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 819744752043212816) (lf 13154222148) (lf 10537312389)) (node (lf 1135012671697354908) (lf 138555109113976) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 778319) (lf 105012488142856) (lf 778319) (lf 778319)) (node (lf 68727732019293) (lf 101160975794188) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1237135) (lf 981891933230809140) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 963869282075574312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 1004411580500721714) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 8560090972305744085012) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 101160975794218) (lf 13221666949)) (node (lf 32439284441139) (lf 7600923328666862616592) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618214931) (lf 9298077846437966217268) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657386792662171752) (lf 1099000919389798492) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301985295) (lf 3178857) (lf 7453367412465659838520) (lf 5301985295)) (node (lf 66524816023607) (lf 136351656640566) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139083) (lf 8265069198701746569292) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577650871) (lf 891787500258377736) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 13087653934) (lf 9002920943954426413126) (lf 3959660571)) (node (lf 17248559289) (lf 8855247889082935050268) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564941984) (lf 134153237331980) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056887) (lf 1044943972181000204) (lf 1056887) (lf 1056887))) (node (node (lf 15100813457) (lf 900825489529700416) (lf 15100813457) (lf 15100813457)) (node (lf 110514274869385) (lf 1116998268757737512) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 1004413779926663224) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293453) (lf 891794097328144404) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 14764703786) (lf 13355901063)) (node (lf 8929061900174174208146) (lf 105563585773596) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443400389) (lf 9150666026733141884986) (lf 16443400389) (lf 16443400389)) (node (lf 16443662547) (lf 6567707497755597504520) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971768328) (lf 3539313) (lf 909828287046959160) (lf 1224996691971768328)) (node (lf 1116998273120780468) (lf 117661166649416) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718605901) (lf 9150666037728258162766) (lf 68725718605901) (lf 68725718605901)) (node (lf 113643749955257345633878072) (lf 801722100888010764) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 18143888187405) (lf 13826023502) (lf 13556875338) (lf 18143888187405)) (node (lf 11953832472922519257092) (lf 8043681221830785957916) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990887) (lf 105013293449236) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 127550328864780) (lf 2023647) (lf 2023647))) (node (node (lf 56628540153895) (lf 1008918479804039244) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410416455883) (lf 1117005965339246632) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803273) (lf 1004418178778546244) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490077) (lf 1044916484659019796) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 107763280150566) (lf 1106053)) (node (lf 7046766601) (lf 102264245534736) (lf 7046766601) (lf 7046766601)) (node (lf 51132458688525) (lf 8265042160611307880494) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408036) (lf 1099000918181838922) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 109960827576452) (lf 3293523) (lf 882803390747803698) (lf 109960827576452)) (node (lf 16443187381) (lf 16107044904) (lf 16443187381) (lf 16443187381)) (node (lf 103367511432038939215151126) (lf 9298122889031309770816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114419) (lf 891787497708011528) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161436819) (lf 3539325) (lf 891820485607211076) (lf 14161436819)) (node (lf 2072763) (lf 131955757547606) (lf 2072763) (lf 2072763)) (node (lf 15101304989) (lf 1004393985495842824) (lf 15101304989) (lf 15101304989)) (node (lf 16980599027) (lf 891810587452260364) (lf 16980599027) (lf 16980599027))) (node (node (lf 188431) (lf 981891931620196380) (lf 134155988795496) (lf 188431)) (node (lf 98531217821732469624815622) (lf 810743593928343592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 122609103093802) (lf 16443580645) (lf 16443580645)) (node (lf 17249018097) (lf 9932455956) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 872488965) (lf 3424567) (lf 1044926380263669798) (lf 872488965)) (node (lf 1071961176664227982) (lf 864770297587630096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879339945998) (lf 7600923348458071916596) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194287) (lf 1826924) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797105876965343236) (lf 3375457) (lf 11946262578) (lf 9887797105876965343236)) (node (lf 135801968418983) (lf 113261777895476) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549304248486510664) (lf 9298077857433082495048) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8121147447) (lf 828737104132898824) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 900809545336029200) (lf 945863681135755332) (lf 1237015)) (node (lf 516143) (lf 918820090991149084) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 122606686879756) (lf 1827023) (lf 1827023)) (node (lf 14020102025499227619436) (lf 1098979471933243404) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1826959) (lf 837769597188259894) (lf 1826959) (lf 1826959)) (node (lf 40136939708425) (lf 1135006070465789992) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 945860937054306354) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 8560117993903508357140) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1098979471933243434) (lf 1543577607)) (node (lf 11289920813158069854226) (lf 8855301925681393827856) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12470512451469747699730) (lf 9298167918430513791028) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175194345) (lf 134155384815724) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222795) (lf 3178861) (lf 8117450199120411656248) (lf 11745222795)) (node (lf 66524279119913) (lf 136351925076026) (lf 66524279119913) (lf 66524279119913)) (node (lf 120410684874907) (lf 9298122895628379537484) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440295513) (lf 120955406614536) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6107389979) (lf 13087719478) (lf 127556637229126) (lf 6107389979)) (node (lf 17248559289) (lf 7084387479601361141788) (lf 17248559289) (lf 17248559289)) (node (lf 942181) (lf 860285395295158292) (lf 942181) (lf 942181)) (node (lf 974959) (lf 945866977925742604) (lf 974959) (lf 974959))) (node (node (lf 1466531) (lf 927847087293972544) (lf 1466531) (lf 1466531)) (node (lf 110514207752328) (lf 981894675969933352) (lf 110514207752328) (lf 110514207752328)) (node (lf 108807751488355205487820872) (lf 105015709204536) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457297) (lf 909808495837659156) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541129293831) (lf 3162443) (lf 1098993765584617514) (lf 22541129293831)) (node (lf 31339638579221) (lf 119857237147676) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832672917) (lf 8265042170506912530496) (lf 14832672917) (lf 14832672917)) (node (lf 16846315731) (lf 7453151213295266594824) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 3277173) (lf 127555697705016) (lf 1204243)) (node (lf 136352328261812) (lf 136352864600136) (lf 136352328261812) (lf 136352328261812)) (node (lf 53332555702301) (lf 9298167937122211463254) (lf 53332555702301) (lf 53332555702301)) (node (lf 141303956283625) (lf 909808493555515404) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10478164982626875817996) (lf 14631329882) (lf 111057922883658) (lf 10478164982626875817996)) (node (lf 13758963909) (lf 7896125283639350624284) (lf 13758963909) (lf 13758963909)) (node (lf 1925315) (lf 1004400584578973734) (lf 1925315) (lf 1925315)) (node (lf 1827007) (lf 120953527566348) (lf 1827007) (lf 1827007))) (node (node (lf 10847144912192706764806) (lf 1008919577168183374) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 120410282221707) (lf 1008926169741606952) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117020816129425608) (lf 1099000917779185732) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473695) (lf 828753594659717158) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 882796793678037030) (lf 1597573)) (node (lf 1342104577880973322) (lf 113259361976336) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 59928551661581) (lf 9150512897748741242926) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314358860) (lf 720959) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 2885787659) (lf 3211609) (lf 7748524321546269409330) (lf 2885787659)) (node (lf 1499191) (lf 102266258800686) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 9298140903429819285568) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980582645) (lf 74774038790152) (lf 16980582645) (lf 16980582645))) (node (node (lf 29139004465157) (lf 3473791) (lf 909834882774548548) (lf 29139004465157)) (node (lf 16980123829) (lf 131956025983066) (lf 16980123829) (lf 16980123829)) (node (lf 16980353229) (lf 1004411577682149384) (lf 16980353229) (lf 16980353229)) (node (lf 16846315739) (lf 990889780730806284) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 1134996726765027356) (lf 120953527566424) (lf 1319063)) (node (lf 127008023060679) (lf 1008901980485435432) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 14965997610) (lf 1892455) (lf 1892455)) (node (lf 17248952513) (lf 1098959680723828756) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409392645) (lf 3211577) (lf 882803388063301674) (lf 1409392645)) (node (lf 12953444497) (lf 1134986279256391696) (lf 12953444497) (lf 12953444497)) (node (lf 131405532717199) (lf 9298023803242437673012) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 122609640079442) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 3490145) (lf 97863783350322) (lf 1171471)) (node (lf 9076653869361651925142) (lf 131953475846196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626072694859) (lf 9150548940839411433544) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130803) (lf 9002839845076273135624) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 1008895936393117712) (lf 1098986069003272260) (lf 12282159251)) (node (lf 1564847) (lf 8264925057125391384604) (lf 1564847) (lf 1564847)) (node (lf 12986944728738600517664) (lf 122608700391436) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16980599029) (lf 945863679390810124) (lf 16980599029) (lf 16980599029))) (node (node (lf 4362346525) (lf 1080963977066709046) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745221) (lf 1116994970222805032) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 1004423675128807474) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227913) (lf 7748515297854340235284) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79187223900077411688054791) (lf 3195205) (lf 107758045659178) (lf 79187223900077411688054791)) (node (lf 100617462112403) (lf 9298059812248247402512) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430134419) (lf 9150485880549023481910) (lf 14430134419) (lf 14430134419)) (node (lf 7852679251) (lf 882780298318807048) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 3342701) (lf 7453376419664914595896) (lf 13892968591)) (node (lf 11511308769138242404404) (lf 117660629778496) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 8191345281055680184474) (lf 9298140910026889052236) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077753) (lf 1044909887320686600) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 12885450816) (lf 108858899628102) (lf 12550627475)) (node (lf 614467) (lf 7896071240443822080028) (lf 614467) (lf 614467)) (node (lf 942187) (lf 1004413777510744084) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 720908) (lf 2105583) (lf 2105583))) (node (node (lf 160535408967720) (lf 1080969474624847936) (lf 160535408967720) (lf 160535408967720)) (node (lf 127556839309448) (lf 1135017065582231592) (lf 127556839309448) (lf 127556839309448)) (node (lf 108807751488355205487591464) (lf 1098979471933300792) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195157) (lf 127553281785876) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740205138888510980100) (lf 3342667) (lf 7305739413381651562546) (lf 9740205138888510980100)) (node (lf 64324987412501) (lf 138548935098396) (lf 64324987412501) (lf 64324987412501)) (node (lf 120960373522580) (lf 7600977398250670227520) (lf 120960373522580) (lf 120960373522580)) (node (lf 2007157) (lf 666607518889443336) (lf 2007157) (lf 2007157))) (node (node (lf 3422740499) (lf 3375481) (lf 990893079266000952) (lf 3422740499)) (node (lf 11585104751532957909034) (lf 119860458373196) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12839366271999406604316) (lf 9150666044325327929434) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1153058410315284712) (lf 801731996492808204) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805813397) (lf 16644333688) (lf 120960372670546) (lf 10805813397)) (node (lf 15369609413) (lf 9150503880653881835548) (lf 15369609413) (lf 15369609413)) (node (lf 8929278100447367282850) (lf 1004411579695415334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 134148204101644) (lf 8658067569) (lf 8658067569))) (node (node (lf 1035927981531652258) (lf 1008923977362178134) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129206509461643) (lf 1117015860944044072) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742795) (lf 14966898758) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 1044926379994726438) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 801732000385220646) (lf 90117)) (node (lf 2751782921) (lf 1135030262339436640) (lf 2751782921) (lf 2751782921)) (node (lf 8634058123378647646346) (lf 7527082325669036064814) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 137454927306954) (lf 1099000917913403462) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 110510650499207) (lf 3457359) (lf 828760195219259442) (lf 110510650499207)) (node (lf 12416622771) (lf 12885426216) (lf 12416622771) (lf 12416622771)) (node (lf 1761367) (lf 9298077853035035983936) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250681444) (lf 91268592222216) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 3219847) (lf 990893080339775544) (lf 10403094675)) (node (lf 16845856923) (lf 117661569302606) (lf 16845856923) (lf 16845856923)) (node (lf 16980353243) (lf 14965997631) (lf 16980353243) (lf 16980353243)) (node (lf 1153058410180968632) (lf 1044926379994693644) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 270363) (lf 878300893853155356) (lf 15570108504) (lf 270363)) (node (lf 47834058006599) (lf 8265123215508996046876) (lf 47834058006599) (lf 47834058006599)) (node (lf 860261) (lf 1004423674323501094) (lf 860261) (lf 860261)) (node (lf 8658034753) (lf 7748380189865518874644) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1204363) (lf 3309875) (lf 120957419880486) (lf 1204363)) (node (lf 61026049810471) (lf 136349106503696) (lf 61026049810471) (lf 61026049810471)) (node (lf 120960038027460) (lf 9150666020136072118318) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584210991) (lf 14967079004) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 3473755) (lf 7748542335944778924082) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 131953073193006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 9298239982621621616704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 97865662087176) (lf 16980549813) (lf 16980549813))) (node (node (lf 1243022086335799300) (lf 734172510832263184) (lf 13154058308) (lf 1243022086335799300)) (node (lf 2072757) (lf 138553498501216) (lf 2072757) (lf 2072757)) (node (lf 794719) (lf 990896930509520904) (lf 794719) (lf 794719)) (node (lf 9298289549712696230074) (lf 909828284765110284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269903) (lf 819754099167117364) (lf 1098999263142969436) (lf 1269903)) (node (lf 7896134315035445444742) (lf 900818886352863272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986798631) (lf 860288695843356722) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 97866467393556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 565253) (lf 3506491) (lf 891813885987192874) (lf 565253)) (node (lf 1974417) (lf 7379535378184181071888) (lf 1974417) (lf 1974417)) (node (lf 8781650092016033906830) (lf 9298059832039456702516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186217) (lf 14966161496) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301723147) (lf 3228003) (lf 9003056040948131495986) (lf 5301723147)) (node (lf 31339772813353) (lf 112162400469046) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733439179) (lf 9150593976835685220424) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880247) (lf 882780301003620360) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 1335336) (lf 9003056050843736145988) (lf 963870385950048390)) (node (lf 1441222253865320480) (lf 7600869292068403839004) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 140752589668572) (lf 122609640030220) (lf 140752589668572) (lf 140752589668572)) (node (lf 16980549853) (lf 1098986069003108364) (lf 16980549853) (lf 16980549853))) (node (node (lf 10805813393) (lf 927843788759089210) (lf 10805813393) (lf 10805813393)) (node (lf 12101532535098123534344) (lf 981890277923356712) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642341) (lf 1004410481391730744) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195149) (lf 7453376399873705295892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 13556596778) (lf 11208351879)) (node (lf 6863008549520194945170) (lf 95667980976156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832787653) (lf 9150449853951027707962) (lf 14832787653) (lf 14832787653)) (node (lf 111830139851395719213236274) (lf 1098953083653816328) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1224988445433233416) (lf 3457393) (lf 7748542339243313807416) (lf 1224988445433233416)) (node (lf 136902151184567) (lf 138551351017536) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555817037) (lf 9298276018015710412876) (lf 53332555817037) (lf 53332555817037)) (node (lf 113643749955258445950812216) (lf 1044909887589253128) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618171440365453450) (lf 13690830915) (lf 13556711498) (lf 8043618171440365453450)) (node (lf 1728707) (lf 7527172387765978988572) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 122605479329812) (lf 1876163) (lf 1876163)) (node (lf 2056415) (lf 1044950569250865164) (lf 2056415) (lf 2056415))) (node (node (lf 30239724216359) (lf 927853684363739212) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081278475) (lf 1117004865827602472) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803301) (lf 13154902084) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375389) (lf 1098959680724205588) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3424553) (lf 828753596807315494) (lf 155659)) (node (lf 57727112241161) (lf 95667175669776) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 8855301942174068244526) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722662989) (lf 122609103208522) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 900799099506311300) (lf 3195219) (lf 882803389405626418) (lf 900799099506311300)) (node (lf 16443154611) (lf 14362001448) (lf 16443154611) (lf 16443154611)) (node (lf 65426915254343) (lf 9298086860234290741312) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781798452) (lf 9002758780282980319240) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161207443) (lf 3441021) (lf 1098979471933669432) (lf 14161207443)) (node (lf 12953542813) (lf 138552290541646) (lf 12953542813) (lf 12953542813)) (node (lf 139103053766813) (lf 860268901815189512) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615707) (lf 344076) (lf 8389615707) (lf 8389615707))) (node (node (lf 221207) (lf 918841536836894748) (lf 14764834908) (lf 221207)) (node (lf 56630687883271) (lf 9298167905236374257692) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852564549) (lf 105015708942378) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 801722100888190996) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597587) (lf 3424565) (lf 9002956955159259398182) (lf 1597587)) (node (lf 11745419407) (lf 7379400270195359711248) (lf 11745419407) (lf 11745419407)) (node (lf 14765629636) (lf 7084387492795500675124) (lf 14765629636) (lf 14765629636)) (node (lf 16175194347) (lf 884799) (lf 16175194347) (lf 16175194347))) (node (node (lf 42333143965709) (lf 3244381) (lf 11946098738) (lf 42333143965709)) (node (lf 101717107859607) (lf 105565196386356) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 8265060189303468556360) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147507) (lf 7231952413996934955016) (lf 8121147507) (lf 8121147507))) (node (node (lf 12147990677) (lf 837759150552727568) (lf 134153572876356) (lf 12147990677)) (node (lf 532543) (lf 810733698323644444) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 122604674187272) (lf 1843423) (lf 1843423)) (node (lf 70926889558125) (lf 990893079265738764) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1564823) (lf 1008913530995081268) (lf 1564823) (lf 1564823)) (node (lf 1646665) (lf 981883680853491752) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 12819251250) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 801722104780570644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 107762072748165) (lf 3408193) (lf 990893079265738794) (lf 107762072748165)) (node (lf 63225610018867) (lf 7896071233846752313360) (lf 63225610018867) (lf 63225610018867)) (node (lf 63228026183699) (lf 9298086853637220974644) (lf 63228026183699) (lf 63228026183699)) (node (lf 1657395039200723052) (lf 127556167499880) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956875) (lf 3211625) (lf 107764488110136) (lf 9731956875)) (node (lf 66524279136297) (lf 105565599039546) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733373595) (lf 8043744298613848326220) (lf 121510733373595) (lf 121510733373595)) (node (lf 9150697582724241866934) (lf 9002902895471056437256) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107144219) (lf 12080930868) (lf 115462009143366) (lf 6107144219)) (node (lf 1581217) (lf 9297969746852769595420) (lf 1581217) (lf 1581217)) (node (lf 140752589668512) (lf 134155384815628) (lf 140752589668512) (lf 140752589668512)) (node (lf 1056879) (lf 108858899480588) (lf 1056879) (lf 1056879))) (node (node (lf 15101075617) (lf 900825483422752832) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147913) (lf 918844280247222312) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642281) (lf 12819300408) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326221) (lf 9002902902068126203924) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 15570108458) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 109961632350236) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14161584277) (lf 7527172407557188288576) (lf 14161584277) (lf 14161584277)) (node (lf 16443662515) (lf 6789068426640514777096) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956873) (lf 3539315) (lf 115461069619256) (lf 9731956873)) (node (lf 1116998273120780468) (lf 119860189937736) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 51133398229021) (lf 8265123247394833252438) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905775554793) (lf 828743699054886924) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237020685) (lf 14362632278) (lf 134153975529546) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 8265042150715703230492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 122605479493652) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 7248478220) (lf 2023615) (lf 2023615))) (node (node (lf 56627600613383) (lf 1080976071694614604) (lf 56627600613383) (lf 56627600613383)) (node (lf 129206509478091) (lf 1135020364117164072) (lf 129206509478091) (lf 129206509478091)) (node (lf 9150666052579048063176) (lf 122608700555332) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522845) (lf 9003056024455457079316) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3260715) (lf 7748515307749944885286) (lf 1138821)) (node (lf 57728185999369) (lf 105562780467216) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710733) (lf 7600977388355065577518) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429734148749317144652) (lf 14094426194) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1138699) (lf 3342675) (lf 9002893911361545863218) (lf 1138699)) (node (lf 134702591025301) (lf 16643981352) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215052822) (lf 8265123235300205346880) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641320629) (lf 9127149576) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 9002902928456405270596) (lf 7748434236364146507923)) (node (lf 16980074653) (lf 136353804124246) (lf 16980074653) (lf 16980074653)) (node (lf 139103322218701) (lf 1004400582565707784) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599019) (lf 11945787404) (lf 16980599019) (lf 16980599019))) (node (node (lf 778263) (lf 1008892084880957468) (lf 16375513196) (lf 778263)) (node (lf 118211393167559) (lf 864786790262095912) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 1564714) (lf 15638241477) (lf 15638241477)) (node (lf 17249018081) (lf 945837291111530516) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409359877) (lf 3473719) (lf 9003056034351061729318) (lf 1409359877)) (node (lf 1581231) (lf 900799095143464976) (lf 1581231) (lf 1581231)) (node (lf 12322920488879339913230) (lf 8043645206227906461748) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 16376127604) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474236461066) (lf 3408225) (lf 134152364916786) (lf 9887797112474236461066)) (node (lf 135801968320663) (lf 117659824472116) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549304248956297288) (lf 8043708267617806041160) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 7986896983) (lf 8117396129536604045320) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691175955) (lf 918823943845543952) (lf 9002956971651933814852) (lf 3691175955)) (node (lf 1581247) (lf 981870486713860124) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 105015306240012) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227619420) (lf 891820483057057804) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8191210140627507527822) (lf 864791194952532022) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333745223) (lf 864791188308672552) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 1004418177570586674) (lf 16577781959) (lf 16577781959)) (node (lf 3457287) (lf 828743702544842772) (lf 3457287) (lf 3457287)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 891820483057057834) (lf 2617319431)) (node (lf 11289920815357093109778) (lf 9150449830861283524624) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12470512453668770955282) (lf 7527109351664846848054) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17248952553) (lf 666607512983797768) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 3244397) (lf 8560172056890246201400) (lf 13892706443)) (node (lf 66524816023593) (lf 109964048269376) (lf 66524816023593) (lf 66524816023593)) (node (lf 138003407855771) (lf 8265123241897275113548) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528440295481) (lf 127552476479496) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537361555) (lf 12483584058) (lf 13288439878) (lf 10537361555)) (node (lf 1597507) (lf 7379562406379015110684) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 1004400583371014164) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 990902974870536204) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3557105669) (lf 981890282822516800) (lf 3557105669) (lf 3557105669)) (node (lf 1044945627757707400) (lf 1008916274136809512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751488355205487820840) (lf 122607895248952) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490065) (lf 115458653700116) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541129293829) (lf 3244363) (lf 127550328864810) (lf 22541129293829)) (node (lf 64325255864371) (lf 123155772080156) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443482261) (lf 8855337980866691924032) (lf 16443482261) (lf 16443482261)) (node (lf 16846315699) (lf 81372987424776) (lf 16846315699) (lf 16846315699))) (node (node (lf 1543675923) (lf 3309941) (lf 12348915768) (lf 1543675923)) (node (lf 1531963) (lf 138551887888456) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 9150666042126304673878) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283577) (lf 9932275724) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361557) (lf 15033720928) (lf 1098989367538155594) (lf 10537361557)) (node (lf 112713432342661) (lf 8043699236229295472668) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 1004403883113906214) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 1098999263142838284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 100617059360903) (lf 1080977171206242382) (lf 100617059360903) (lf 100617059360903)) (node (lf 129206375243915) (lf 1117012562409111592) (lf 129206375243915) (lf 129206375243915)) (node (lf 1117024664621465800) (lf 13288128575) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490079) (lf 882796790993469478) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 9002893904764476096550) (lf 1138823)) (node (lf 1342130966160039946) (lf 117657408552976) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 59929625468941) (lf 9298086850338686091310) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 1564760) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 3277145) (lf 891810588660383794) (lf 5033271307)) (node (lf 31339772796967) (lf 105564793733166) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 8855446067257749012544) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114405) (lf 1098953083654062088) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243008891726479364) (lf 3506559) (lf 8117477227315245695044) (lf 1243008891726479364)) (node (lf 1581213) (lf 136354072559706) (lf 1581213) (lf 1581213)) (node (lf 14832738461) (lf 12818907144) (lf 14832738461) (lf 14832738461)) (node (lf 16846315707) (lf 1044932977064558604) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 105564055535656) (lf 127550597431384) (lf 1319055)) (node (lf 118210990497927) (lf 1135002771930857512) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 122610311200810) (lf 7449944167) (lf 7449944167)) (node (lf 17248821441) (lf 6789203541226405904404) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 106501) (lf 3277113) (lf 11945787434) (lf 106501)) (node (lf 16174817455) (lf 7084333429808762830864) (lf 16174817455) (lf 16174817455)) (node (lf 1071978770998051014) (lf 7527172400960118521908) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 1004423677276291154) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973579) (lf 3514795) (lf 1098976173398622258) (lf 1140973579)) (node (lf 9076653869361651826838) (lf 136351522422836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961290) (lf 9298122893429356281928) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130791) (lf 7305793433487435923464) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 1080953530431176720) (lf 8560280149878373056580) (lf 14429642899)) (node (lf 1581121) (lf 9150368772665060474908) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095537184) (lf 122608834625548) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980599005) (lf 107758045659148) (lf 16980599005) (lf 16980599005))) (node (node (lf 6509830173) (lf 1116999922186387510) (lf 6509830173) (lf 6509830173)) (node (lf 48933166948361) (lf 900825483422728232) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 1044940128856637490) (lf 1908841) (lf 1908841)) (node (lf 3260681) (lf 882786896731209748) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 1044942872669356074) (lf 9597689991)) (node (lf 133602945179827) (lf 8855419019271705673744) (lf 133602945179827) (lf 133602945179827)) (node (lf 16309248211) (lf 8265060179407863906358) (lf 16309248211) (lf 16309248211)) (node (lf 7852679219) (lf 9126903816) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 108863999754296) (lf 7600842263877932630150)) (node (lf 11511308765289750364200) (lf 119859653066816) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9224371956933029675162) (lf 9150593979034708475980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528305946681) (lf 74774039166984) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111123) (lf 13087801408) (lf 1098987168514900038) (lf 14698111123)) (node (lf 680003) (lf 8043645193033766928412) (lf 680003) (lf 680003)) (node (lf 13060808272824844976194) (lf 12819005460) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2105567) (lf 14764703756) (lf 2105567) (lf 2105567))) (node (node (lf 160535408869380) (lf 1080969471201927232) (lf 160535408869380) (lf 160535408869380)) (node (lf 1663051) (lf 927853678659469352) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 1099000916973879352) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227925) (lf 9932996628) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760605864921497911300) (lf 3391821) (lf 101167015591986) (lf 79791760605864921497911300)) (node (lf 3825639445) (lf 11677319208) (lf 3825639445) (lf 3825639445)) (node (lf 134155184259220) (lf 8043699256020504772672) (lf 134155184259220) (lf 134155184259220)) (node (lf 68727597867123) (lf 9002677715489687502856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422773267) (lf 3424633) (lf 1044936275599753272) (lf 3422773267)) (node (lf 11585104751532957909018) (lf 123158993305676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101305051) (lf 9298240000213807661152) (lf 15101305051) (lf 15101305051)) (node (lf 9445854497302812360888) (lf 828753594659684364) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682645) (lf 16644595832) (lf 127557442535506) (lf 121506840682645)) (node (lf 13758931077) (lf 9298077833243826683932) (lf 13758931077) (lf 13758931077)) (node (lf 1876069) (lf 12819152934) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 747678904822841364) (lf 8658067553) (lf 8658067553))) (node (node (lf 1035923583015338118) (lf 1008926176385433690) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314768011) (lf 1135030259721961512) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742763) (lf 1004418178912763974) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 1098969576328478758) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 9002812839971183280166) (lf 155653)) (node (lf 7046766631) (lf 1135039058432458864) (lf 7046766631) (lf 7046766631)) (node (lf 8634058124478159274122) (lf 9297969756748374245422) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 13557555274) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 110510650499205) (lf 3490127) (lf 7305793456577180106802) (lf 110510650499205)) (node (lf 101716973740181) (lf 13422362664) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587207) (lf 7896134310629814681664) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187077582389300) (lf 747672310840082440) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013707411) (lf 3375485) (lf 9003002001051137835064) (lf 12013707411)) (node (lf 1126004372998078618) (lf 123159127523406) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853149) (lf 105012487356424) (lf 14832853149) (lf 14832853149)) (node (lf 2056315) (lf 91266713174028) (lf 2056315) (lf 2056315))) (node (node (lf 270359) (lf 819744752848519196) (lf 884824) (lf 270359)) (node (lf 56630151028807) (lf 9150566931048665137180) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852630117) (lf 122606687453222) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 8560036929110215540756) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335435) (lf 3326259) (lf 127554489745446) (lf 1335435)) (node (lf 11142112669538808283150) (lf 138548129792016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13758972100) (lf 9298276001523035996206) (lf 13758972100) (lf 13758972100)) (node (lf 7449960495) (lf 15570821224) (lf 7449960495) (lf 7449960495))) (node (node (lf 111061010333835) (lf 3490139) (lf 909824987169898546) (lf 111061010333835)) (node (lf 101717107957927) (lf 136351119769646) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 9298276011418640646208) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443547829) (lf 801715506368626696) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537312403) (lf 89619861667856) (lf 120959433146436) (lf 10537312403)) (node (lf 16980025501) (lf 136355548954736) (lf 16980025501) (lf 16980025501)) (node (lf 778331) (lf 1004423672310235144) (lf 778331) (lf 778331)) (node (lf 2072701) (lf 12348489740) (lf 2072701) (lf 2072701))) (node (node (lf 1564827) (lf 864790095440904244) (lf 1099005860212736104) (lf 1564827)) (node (lf 8486430125394151096454) (lf 918833285130780712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 1004403883919212594) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 7748434233061047418900) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 12348489770) (lf 10000343173)) (node (lf 131954281660560) (lf 7379562399781945344016) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 8043699249423435006004) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 134155384815704) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154239495) (lf 3309923) (lf 1098976173398786098) (lf 3154239495)) (node (lf 66524279136309) (lf 117659958689846) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139091) (lf 9298167929425630068808) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781975) (lf 9002893888271801679880) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 1597480) (lf 1098986069003436100) (lf 1269787)) (node (lf 1581241) (lf 8043591149838238384156) (lf 1581241) (lf 1581241)) (node (lf 123709958095008) (lf 14965997580) (lf 123709958095008) (lf 123709958095008)) (node (lf 1153060609606975708) (lf 909835981346619404) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12953329821) (lf 1116994973108994106) (lf 12953329821) (lf 12953329821)) (node (lf 12101532535098123517960) (lf 1008911876090232872) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129454227497) (lf 891817741928415288) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244301) (lf 108861583835156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 14093533226) (lf 13355835527)) (node (lf 8929061901273753084066) (lf 98966515908636) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443482323) (lf 9298023806540972556346) (lf 16443482323) (lf 16443482323)) (node (lf 16577896691) (lf 6124985639985762959368) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971784716) (lf 3482023) (lf 909828285704781880) (lf 1224996691971784716)) (node (lf 136902151184565) (lf 112163608428616) (lf 136902151184565) (lf 136902151184565)) (node (lf 68725987057755) (lf 9150548944137946316878) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643491687329514818043960) (lf 9003056017858387312648) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1286173) (lf 13691805772) (lf 120959835799626) (lf 1286173)) (node (lf 1613893) (lf 7600959364060951412764) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1004423673115541524) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 115455969345548) (lf 2056383) (lf 2056383))) (node (node (lf 56628003282983) (lf 981896882039767116) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291179273090748661770) (lf 1135019264605519912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388489) (lf 13154115652) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391773) (lf 990873289130475540) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548883) (lf 3162411) (lf 828753598149492774) (lf 548883)) (node (lf 3825541129) (lf 98965710602256) (lf 3825541129) (lf 3825541129)) (node (lf 42336231399437) (lf 9150449847353957941294) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 1004423676739420234) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 109960357789828) (lf 3227987) (lf 8117450195821876772914) (lf 109960357789828)) (node (lf 134702322573461) (lf 14630469672) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106488855) (lf 8043744292016778559552) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936103172250566708) (lf 828737101985300488) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12013756563) (lf 3473789) (lf 7453376426261984362564) (lf 12013756563)) (node (lf 1532085) (lf 119861129461846) (lf 1532085) (lf 1532085)) (node (lf 15101305037) (lf 666607518017028104) (lf 15101305037) (lf 15101305037)) (node (lf 8389615675) (lf 828760191729549324) (lf 8389615675) (lf 8389615675))) (node (node (lf 221199) (lf 927831143905607708) (lf 134155183489116) (lf 221199)) (node (lf 98530627489893313900199942) (lf 9150666010240467468316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 958565) (lf 122608700391466) (lf 958565) (lf 958565)) (node (lf 17249050865) (lf 828743699055067156) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 1044926379995103270) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 8855139796094808195088) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 7379562419573154644020) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 1564780) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3277149) (lf 120958225186866) (lf 9887580933094851559428)) (node (lf 135802102669479) (lf 109963242962996) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987498056) (lf 8855355999663247949896) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147495) (lf 7305739390291907379208) (lf 8121147495) (lf 8121147495))) (node (node (lf 12147925125) (lf 864780748316999696) (lf 945863679793578052) (lf 12147925125)) (node (lf 516155) (lf 864776894657396764) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 1099000913752653832) (lf 1827035) (lf 1827035)) (node (lf 68727329366109) (lf 1044936275599491084) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826967) (lf 1135006073083625524) (lf 1826967) (lf 1826967)) (node (lf 48933166964805) (lf 1008905279020367912) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 11946156082) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 101165002326036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3440961) (lf 1044936275599491114) (lf 1105927)) (node (lf 32439150206995) (lf 8043645186436697161744) (lf 32439150206995) (lf 32439150206995)) (node (lf 12470512453668972421186) (lf 8265123228703135580212) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1657395039200723048) (lf 1099005865245966440) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956871) (lf 3309929) (lf 7748515317645549535288) (lf 9731956871)) (node (lf 35737953542185) (lf 109963645616186) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003542139035) (lf 8265105227498765598796) (lf 138003542139035) (lf 138003542139035)) (node (lf 2039929) (lf 115457848393736) (lf 2039929) (lf 2039929))) (node (node (lf 3959644179) (lf 13087703092) (lf 13288276038) (lf 3959644179)) (node (lf 2105537) (lf 7084369465202851627036) (lf 2105537) (lf 2105537)) (node (lf 843877) (lf 1004393986301149204) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 1098987168514752524) (lf 1007735) (lf 1007735))) (node (node (lf 1008911880453062800) (lf 918839888039215168) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128106595131529) (lf 927851479636181032) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 14966784056) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375377) (lf 7748542319452104507412) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 884778) (lf 7305658333200028598407)) (node (lf 1482805) (lf 112160655638556) (lf 1482805) (lf 1482805)) (node (lf 16443400341) (lf 7600959383852160712768) (lf 16443400341) (lf 16443400341)) (node (lf 16577880275) (lf 7231790284410349322248) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715081) (lf 3178869) (lf 12348751928) (lf 10805715081)) (node (lf 136351858475188) (lf 123158724870216) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725718605853) (lf 9150566962934502342742) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775554745) (lf 882786895388639244) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127537679366701088780) (lf 14362894422) (lf 945866979670638666) (lf 85837127537679366701088780)) (node (lf 11953940559313576148996) (lf 9150485866255372320796) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 1099000914557960212) (lf 1892515) (lf 1892515)) (node (lf 1958111) (lf 134148203937804) (lf 1958111) (lf 1958111))) (node (node (lf 56628003266567) (lf 1135019269370642508) (lf 56628003266567) (lf 56628003266567)) (node (lf 113813212455051) (lf 1008923970718318632) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465828) (lf 1004423676336767044) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359007) (lf 1098959680724369428) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 882796792335859750) (lf 1204357)) (node (lf 10920940896786378440712) (lf 109960827043856) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59929625468997) (lf 8265060175009817395246) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408012) (lf 14093639762) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1006739467) (lf 3424599) (lf 7453376416366379712562) (lf 1006739467)) (node (lf 16443154581) (lf 16912449576) (lf 16443154581) (lf 16443154581)) (node (lf 135804116164807) (lf 8855419045659984740416) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 74772696612872) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220629) (lf 3383707) (lf 111063828348996) (lf 1220629)) (node (lf 1581237) (lf 138552827412566) (lf 1581237) (lf 1581237)) (node (lf 123709890863261) (lf 860288693024784392) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980599003) (lf 945853783786012684) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614215221262) (lf 1080953531236483100) (lf 115455969394770) (lf 86441664369572614215221262)) (node (lf 127007486189767) (lf 900815587817930792) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 778282) (lf 16443547845) (lf 16443547845)) (node (lf 17249018049) (lf 81369766379540) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 73733) (lf 3522871) (lf 1098969576329019430) (lf 73733)) (node (lf 1433745) (lf 918813493921382416) (lf 1433745) (lf 1433745)) (node (lf 100949364644899552838074382) (lf 8265006135112823734324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943791) (lf 16375513183) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797112474035109892) (lf 3440993) (lf 945853785531105330) (lf 9887797112474035109892)) (node (lf 7010591510958326464662) (lf 119858847760436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 8043744296414825070664) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 8560117987306438590472) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838659591) (lf 927831143100301328) (lf 1044942872669519940) (lf 5838659591)) (node (lf 1564859) (lf 1008892084880736284) (lf 1564859) (lf 1564859)) (node (lf 53332555800609) (lf 122607492284428) (lf 53332555800609) (lf 53332555800609)) (node (lf 14020102025499227553884) (lf 909834881834975244) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1318945) (lf 981891933365026870) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 1008906378532012072) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 122607492595762) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 7305793440084505690132) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 13153894442) (lf 4764803079)) (node (lf 11289920815357227327506) (lf 9298023783451228373008) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 14698602707) (lf 7379562420672666271798) (lf 14698602707) (lf 14698602707)) (node (lf 140753663541480) (lf 747672307484426248) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222791) (lf 3260781) (lf 882806689282687032) (lf 11745222791)) (node (lf 11511056563710617616424) (lf 112163071557696) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 138003407790235) (lf 8855419052257054507084) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926621122649) (lf 9127690248) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10537361547) (lf 13087752250) (lf 134153707094086) (lf 10537361547)) (node (lf 565315) (lf 7527136358968959959068) (lf 565315) (lf 565315)) (node (lf 942183) (lf 1004410478975811604) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 111057922768908) (lf 2105595) (lf 2105595))) (node (node (lf 6778429481) (lf 1008911880586788928) (lf 6778429481) (lf 6778429481)) (node (lf 1044945627757707400) (lf 1080973869248479272) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807456308923179341512744) (lf 1044940129259290680) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522833) (lf 9932832788) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926016521) (lf 3260747) (lf 134148203937834) (lf 40134926016521)) (node (lf 3557187605) (lf 131951865233436) (lf 3557187605) (lf 3557187605)) (node (lf 16443285653) (lf 9150485886046581620800) (lf 16443285653) (lf 16443285653)) (node (lf 16309182643) (lf 666607517547266056) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 3342709) (lf 134152767569976) (lf 3422724115)) (node (lf 32439015923739) (lf 113263388508236) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718491165) (lf 9150593986731289870426) (lf 68725718491165) (lf 68725718491165)) (node (lf 136905641238713) (lf 945837291111350284) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506572230805) (lf 15033983072) (lf 990902975944425546) (lf 121506572230805)) (node (lf 15369576645) (lf 8265060165114212745244) (lf 15369576645) (lf 15369576645)) (node (lf 1990851) (lf 882796792805621798) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 127550597431308) (lf 2105473) (lf 2105473))) (node (node (lf 127005875364007) (lf 1135020366734786638) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314800843) (lf 1135026961187029032) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621449416) (lf 13289119814) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522847) (lf 11140415526) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 108862791794726) (lf 1204359)) (node (lf 1342130966965346314) (lf 119856431841296) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 12249124504285601153036) (lf 9150566940944269787182) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211051) (lf 1826904) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885902347) (lf 3293529) (lf 8117459203021131530290) (lf 2885902347)) (node (lf 65424633258023) (lf 112161863598126) (lf 65424633258023) (lf 65424633258023)) (node (lf 999917328870719638) (lf 9150593972437638709312) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641205941) (lf 6789203534629336137736) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1243022086335799314) (lf 3539327) (lf 8560199085085080240196) (lf 1243022086335799314)) (node (lf 2072769) (lf 138553095848026) (lf 2072769) (lf 2072769)) (node (lf 16980353181) (lf 14966390792) (lf 16980353181) (lf 16980353181)) (node (lf 16846250203) (lf 97863783038988) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 113260637044776) (lf 134148204101720) (lf 1564833)) (node (lf 127008023109831) (lf 819754091852234792) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 14966161450) (lf 7047274567) (lf 7047274567)) (node (lf 9482761497348356702400) (lf 7231925398996240449556) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 1044932977064558634) (lf 4630618117)) (node (lf 16174669969) (lf 7084360451406527102992) (lf 16174669969) (lf 16174669969)) (node (lf 999912930287337614) (lf 8043681235024925491252) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855513644349823500462) (lf 122609640243282) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973575) (lf 3539297) (lf 990889781804892210) (lf 1140973575)) (node (lf 9076653868811560468630) (lf 138550545711156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104575551798932480008470554) (lf 8265123239698251857992) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130775) (lf 107761266884616) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 1134996725959720976) (lf 990899677409542212) (lf 12282159239)) (node (lf 1441187619047669792) (lf 6715425576528734748700) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 12987084341976450695200) (lf 1564684) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719069) (lf 990899676335603724) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362346513) (lf 1135007172595253302) (lf 4362346513) (lf 4362346513)) (node (lf 57729259970569) (lf 918839882200645672) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 105015306715186) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293449) (lf 8560172037099036901396) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 1098986069003108394) (lf 10134560903)) (node (lf 133602810945683) (lf 9150593946049359642640) (lf 133602810945683) (lf 133602810945683)) (node (lf 14698569875) (lf 9150503894947532996662) (lf 14698569875) (lf 14698569875)) (node (lf 7986896947) (lf 990866690986311688) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187857) (lf 3375473) (lf 891813887195267128) (lf 1187857)) (node (lf 11511308769138242388008) (lf 123158187999296) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9224371956933029609626) (lf 9298167931624653324364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66527500640313) (lf 1098953083654438920) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 13423108168) (lf 9003002008747719229510) (lf 12550627467)) (node (lf 1614019) (lf 8265006121918684200988) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 9932890132) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 15570108428) (lf 2105535) (lf 2105535))) (node (node (lf 1315106070263562244) (lf 1135012670153392192) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 50033081294923) (lf 981896874993221672) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803303) (lf 1004411581708681284) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277077) (lf 134150351650836) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205152082650513412) (lf 3359055) (lf 7748461271151486107698) (lf 9740205152082650513412)) (node (lf 7852204085) (lf 12080021544) (lf 7852204085) (lf 7852204085)) (node (lf 134154513055892) (lf 8265060184905422045248) (lf 134154513055892) (lf 134154513055892)) (node (lf 68727329415221) (lf 747672307753074696) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5570256915) (lf 3449251) (lf 101162318233656) (lf 5570256915)) (node (lf 11585104751532957843482) (lf 131955086458956) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709890977997) (lf 9298276029010826690656) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153058410315284664) (lf 882796790993436684) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832378013) (lf 16912769148) (lf 14093746258) (lf 14832378013)) (node (lf 15369543813) (lf 8265069172313467502620) (lf 15369543813) (lf 15369543813)) (node (lf 7315726437) (lf 14966636582) (lf 7315726437) (lf 7315726437)) (node (lf 8658067521) (lf 6567788569145960087572) (lf 8658067521) (lf 8658067521))) (node (node (lf 1035927981061849222) (lf 1080983768276009050) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478226456770) (lf 1117024657037197352) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7181262891) (lf 122608834773062) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 7231925408891845099558) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 7231952430489609371686) (lf 90119)) (node (lf 31338833174537) (lf 85771570872336) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 7379562416274619760686) (lf 1679437) (lf 1679437)) (node (lf 62129722712141) (lf 14966931530) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 79174032212100) (lf 3539279) (lf 107764085456946) (lf 79174032212100)) (node (lf 134702591025331) (lf 13690830888) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254355) (lf 8855365002464456196160) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724936103172250681396) (lf 8560036922513145774088) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14161191059) (lf 3391869) (lf 1044936275868319800) (lf 14161191059)) (node (lf 12953542837) (lf 131955220676686) (lf 12953542837) (lf 12953542837)) (node (lf 139103053766861) (lf 122604673400840) (lf 139103053766861) (lf 139103053766861)) (node (lf 8389615731) (lf 1098969576328445964) (lf 8389615731) (lf 8389615731))) (node (node (lf 270351) (lf 864780749122306076) (lf 16375513176) (lf 270351)) (node (lf 56630687948871) (lf 9298140883638609985564) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 1099000915765919782) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 747678909252026388) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597579) (lf 3375413) (lf 11140956198) (lf 1597579)) (node (lf 11142328850567594852366) (lf 6641530507245635469328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14765629642) (lf 7527091336166825705524) (lf 14765629642) (lf 14765629642)) (node (lf 7449927727) (lf 15570108511) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559947) (lf 3539291) (lf 9002920932959310135346) (lf 15944059559947)) (node (lf 101717107957911) (lf 138550143057966) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769431) (lf 7896125307828606435400) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298276040563618513076) (lf 8560090965708674318344) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147925139) (lf 810737552788455440) (lf 127556503011396) (lf 12147925139)) (node (lf 2072733) (lf 138554572243056) (lf 2072733) (lf 2072733)) (node (lf 778327) (lf 1044940126038065160) (lf 778327) (lf 778327)) (node (lf 68727732084845) (lf 945857082320945164) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826971) (lf 918841538447507508) (lf 1826971) (lf 1826971)) (node (lf 8486466154191170060422) (lf 927840484519739432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1004410480989077554) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 801722103438393364) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 945857082320945194) (lf 13221568645)) (node (lf 1466419) (lf 7527136352371890192400) (lf 1466419) (lf 1466419)) (node (lf 63228026216531) (lf 8265060178308352278580) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242088) (lf 122610311331932) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 3342691) (lf 7305793459875714990136) (lf 5301723143)) (node (lf 35737953558569) (lf 123157516910646) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439131) (lf 9298276015816687157320) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781943) (lf 108860778528776) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946378259) (lf 11678277678) (lf 909835983628353606) (lf 1946378259)) (node (lf 12953526433) (lf 8264952078723155656732) (lf 12953526433) (lf 12953526433)) (node (lf 1153045214564941984) (lf 127556167467020) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056891) (lf 13288128524) (lf 1056891) (lf 1056891))) (node (node (lf 15100813469) (lf 1116999922454822970) (lf 15100813469) (lf 15100813469)) (node (lf 128106595147973) (lf 1080969471201902632) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731139051561) (lf 1004411580903374904) (lf 57731139051561) (lf 57731139051561)) (node (lf 3260685) (lf 7748524305053594992660) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 720938) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 100066027552796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832787605) (lf 9150503897146556252218) (lf 14832787605) (lf 14832787605)) (node (lf 16846332147) (lf 666607514460258312) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971784712) (lf 3506545) (lf 8117477220718175928376) (lf 1224996691971784712)) (node (lf 105565532897460) (lf 113263120072776) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332555816989) (lf 9298167932724164952142) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445145505848) (lf 747678904554258444) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 15944730714125) (lf 13825761358) (lf 127556905664586) (lf 15944730714125)) (node (lf 11953940561512800755778) (lf 7896107269240841109532) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925351) (lf 1044940126843371540) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 1098993765584617484) (lf 2023663) (lf 2023663))) (node (node (lf 30239321546759) (lf 1008918477656555596) (lf 30239321546759) (lf 30239321546759)) (node (lf 99740291233316286277107722) (lf 1008919572671741992) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136904835899593) (lf 14966882372) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473693) (lf 9003001981259928535060) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 9518817189505810874372) (lf 3195179) (lf 9002839861568947552294) (lf 9518817189505810874372)) (node (lf 7046897705) (lf 100065222246416) (lf 7046897705) (lf 7046897705)) (node (lf 59929625469003) (lf 9298023799943902789678) (lf 59929625469003) (lf 59929625469003)) (node (lf 110016824881924623630630988) (lf 122609103372362) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 109960827576454) (lf 3277139) (lf 8560172053591711318066) (lf 109960827576454)) (node (lf 12416622741) (lf 15033172008) (lf 12416622741) (lf 12416622741)) (node (lf 47834326425623) (lf 8265105220901695832128) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028083) (lf 882780298319052808) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 3506557) (lf 108864805060676) (lf 14161240211)) (node (lf 1532061) (lf 123159664394326) (lf 1532061) (lf 1532061)) (node (lf 16980386013) (lf 1004384089891045384) (lf 16980386013) (lf 16980386013)) (node (lf 8255135803) (lf 882803388063301644) (lf 8255135803) (lf 8255135803))) (node (node (lf 778267) (lf 981874339434151964) (lf 15570141288) (lf 778267)) (node (lf 98531217785703672605851654) (lf 9298275991627431346204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827461) (lf 122608834625578) (lf 827461) (lf 827461)) (node (lf 17249050849) (lf 891794094777778196) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1089541) (lf 3408183) (lf 9003001991155533185062) (lf 1089541)) (node (lf 16040452239) (lf 810727101253877776) (lf 16040452239) (lf 16040452239)) (node (lf 12322920488879339946054) (lf 7527136372163099492404) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194319) (lf 884831) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 127555295051826) (lf 81000833945388945089052676)) (node (lf 100617327796375) (lf 112162266251316) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054346977352) (lf 9150503904843137646664) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8121147479) (lf 101164197019656) (lf 8121147479) (lf 8121147479))) (node (node (lf 810733704834072708) (lf 864770297789153296) (lf 8560235113882099269700) (lf 810733704834072708)) (node (lf 516151) (lf 900805692213231644) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 105013292728332) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419804) (lf 101162317971468) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564815) (lf 1135014320561684532) (lf 1564815) (lf 1564815)) (node (lf 57729259987013) (lf 1080962874132037672) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 14966734898) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 828743701202665492) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 101162317971498) (lf 1006706695)) (node (lf 63225878454323) (lf 8265006115321614434320) (lf 63225878454323) (lf 63225878454323)) (node (lf 12470404365078690807826) (lf 9298140896832749518900) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1657395039200706664) (lf 134153237332076) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13892722831) (lf 3342697) (lf 882806687940509752) (lf 13892722831)) (node (lf 66524816023605) (lf 112162668904506) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407855819) (lf 9150548943038434689100) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528440393817) (lf 9127526408) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3959644171) (lf 12215148598) (lf 120959567364166) (lf 3959644171)) (node (lf 12953526433) (lf 8264961085922410414108) (lf 12953526433) (lf 12953526433)) (node (lf 876645) (lf 105013292908564) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 13556596748) (lf 1007727) (lf 1007727))) (node (node (lf 1368227) (lf 918841539252813888) (lf 1368227) (lf 1368227)) (node (lf 127556839325892) (lf 963880277192015912) (lf 127556839325892) (lf 127556839325892)) (node (lf 66527500509225) (lf 1004418177973239864) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408145) (lf 909808494495481876) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122313) (lf 3424585) (lf 16375513130) (lf 1122313)) (node (lf 3825639475) (lf 117658213859356) (lf 3825639475) (lf 3825639475)) (node (lf 16443482309) (lf 8043681241621995257920) (lf 16443482309) (lf 16443482309)) (node (lf 16577880243) (lf 7305577260705321746440) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170760) (lf 3228021) (lf 120958627840056) (lf 87970662170760)) (node (lf 136352328261814) (lf 131954818023496) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725987057741) (lf 8855446079352376918102) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905775456441) (lf 891794094777597964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478164982626875818004) (lf 14631067738) (lf 9002956974950468698186) (lf 10478164982626875818004)) (node (lf 11953940561512599404548) (lf 9298059818845317169180) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 122606686912550) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 1044956066809085964) (lf 1958079) (lf 1958079))) (node (node (lf 10847144907794660253702) (lf 981897979403911246) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 129207314784459) (lf 1117010363385823272) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080992019110461640) (lf 122608700719172) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408159) (lf 801731996492840998) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 8117450189224807006246) (lf 1335429)) (node (lf 32438747488267) (lf 112159850332176) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132458639373) (lf 9150503890549486485550) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788191944845590604) (lf 14966997074) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1812045835) (lf 3178841) (lf 108863597101106) (lf 1812045835)) (node (lf 1098979476296319124) (lf 98967723868206) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 118211661586583) (lf 9150566950839874437184) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028069) (lf 1044909887320309768) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29139004465171) (lf 3408255) (lf 7748542345840383574084) (lf 29139004465171)) (node (lf 12953493661) (lf 123159932829786) (lf 12953493661) (lf 12953493661)) (node (lf 139103322218653) (lf 1004410478170505224) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980598971) (lf 97862440861708) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319067) (lf 1116982328255512604) (lf 1098993765584830546) (lf 1319067)) (node (lf 113812943986823) (lf 927837185984806952) (lf 113812943986823) (lf 113812943986823)) (node (lf 134155989721284) (lf 1826858) (lf 134155989721284) (lf 134155989721284)) (node (lf 17248952545) (lf 1044916484390076436) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630585349) (lf 3178809) (lf 828760191729549354) (lf 4630585349)) (node (lf 1974447) (lf 1080943082922639376) (lf 1974447) (lf 1974447)) (node (lf 131405532717255) (lf 8855301945472603127860) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 16376389748) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474236461060) (lf 3473761) (lf 9002956961756329164850) (lf 9887797112474236461060)) (node (lf 9076653869361651925158) (lf 123157382692916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 8265105225299742343240) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986667575) (lf 828737105475076104) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 981874338628845584) (lf 107759388000324) (lf 5838921751)) (node (lf 1564855) (lf 7084333436405832597532) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450695256) (lf 122607894986764) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 14020102025498824900700) (lf 13153894412) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 2214830097) (lf 1008906383028650038) (lf 2214830097) (lf 2214830097)) (node (lf 57729259986953) (lf 918836583665713192) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 990896933328093234) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 945863679390810154) (lf 4765048839)) (node (lf 102816619602099) (lf 8043681215233716191248) (lf 102816619602099) (lf 102816619602099)) (node (lf 16309215443) (lf 9298023804341949300790) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 828737101985054728) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 3309933) (lf 9002893914660080746552) (lf 13892706439)) (node (lf 94300641436780481776877608) (lf 113262583201856) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 9224371956933029675210) (lf 9150566957436944203852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528306077785) (lf 134149546344456) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698127515) (lf 12886237248) (lf 945864780647383110) (lf 14698127515)) (node (lf 581699) (lf 7600923335263932383260) (lf 581699) (lf 581699)) (node (lf 843843) (lf 1004411578487455764) (lf 843843) (lf 843843)) (node (lf 2105591) (lf 14093533196) (lf 2105591) (lf 2105591))) (node (node (lf 160532187643908) (lf 1008911876090257472) (lf 160532187643908) (lf 160532187643908)) (node (lf 127556839325832) (lf 1117002666804314152) (lf 127556839325832) (lf 127556839325832)) (node (lf 108807751456828358694338600) (lf 105015709368376) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178773) (lf 120956211920916) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061023700435124228) (lf 3293515) (lf 7231952437086679138354) (lf 9740061023700435124228)) (node (lf 7852171315) (lf 136349911810076) (lf 7852171315) (lf 7852171315)) (node (lf 134155184259268) (lf 9298059838636526469184) (lf 134155184259268) (lf 134155184259268)) (node (lf 9224480056519836713138) (lf 8559955857719852957704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 3252619) (lf 8560235107285029503032) (lf 5570207763)) (node (lf 67623924949035) (lf 117661435084876) (lf 67623924949035) (lf 67623924949035)) (node (lf 12839492374438441861196) (lf 9298167939321234718810) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 141303956185273) (lf 81369766199308) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14832345243) (lf 16107462768) (lf 14093582418) (lf 14832345243)) (node (lf 13490495621) (lf 8855355975473992138780) (lf 13490495621) (lf 13490495621)) (node (lf 1990819) (lf 1004410480183771174) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 1099005860212703244) (lf 8658067577) (lf 8658067577))) (node (node (lf 819750800901554310) (lf 981902379597906006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416439435) (lf 1080987063388209192) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 13288333382) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 990883183660974118) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3195187) (lf 115459861659686) (lf 1335431)) (node (lf 1433647) (lf 123154966773776) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 8855446057362144362542) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211047) (lf 14765514844) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033517067) (lf 3359067) (lf 8560181060790966075442) (lf 5033517067)) (node (lf 93696104730989123407855654) (lf 117659421818926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 9298167925027583557696) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 7231925392399170682888) (lf 16712114357) (lf 16712114357))) (node (node (lf 1243022085866012676) (lf 10939924496) (lf 909834884116725828) (lf 1243022085866012676)) (node (lf 16980123805) (lf 131956428636256) (lf 16980123805) (lf 16980123805)) (node (lf 9298167940976811278492) (lf 1004418174752014344) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16846250171) (lf 882806686598234124) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 123156241842216) (lf 1044956067077619804) (lf 1826977)) (node (lf 118211393151111) (lf 837768490630152232) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 134153237332010) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 7305712375291212873748) (lf 3162371) (lf 3162371)))) (node (node (node (lf 172037) (lf 3391803) (lf 1098976173398310954) (lf 172037)) (node (lf 1581201) (lf 8264952072126085890064) (lf 1581201) (lf 1581201)) (node (lf 1071978770998050958) (lf 8265042163909842763828) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 1099000918718709842) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 3162467) (lf 9003001997752602951730) (lf 3154255887)) (node (lf 1515577) (lf 105565330604086) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 9298140907827865796680) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130743) (lf 8117450172732132589576) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 10940022812) (lf 9003002007648207601732) (lf 14429642887)) (node (lf 1441222253865320504) (lf 7379508363183486566428) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 12987084341976450662432) (lf 778252) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249050869) (lf 1044942872669356044) (lf 17249050869) (lf 17249050869))) (node (node (lf 6509830161) (lf 864793393975787578) (lf 6509830161) (lf 6509830161)) (node (lf 57730333745161) (lf 927847081589604392) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243881) (lf 122607492759602) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326217) (lf 882786898073387028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 13288128554) (lf 11208302727)) (node (lf 102816619585683) (lf 9298239956233342550032) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361344659) (lf 8855446061760190873654) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255332435) (lf 1044909887320064008) (lf 8255332435) (lf 8255332435))) (node (node (lf 9346855575561) (lf 3408241) (lf 8560181064089500958776) (lf 9346855575561)) (node (lf 106115288719541) (lf 131954281152576) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956382669815962) (lf 9150666036628746534988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955258445950943320) (lf 8560280116893024223240) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111115) (lf 13423370312) (lf 1044943972449714246) (lf 14698111115)) (node (lf 1630403) (lf 8855301932278463594524) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 14966489108) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 884748) (lf 2056439) (lf 2056439))) (node (node (lf 160535408967684) (lf 918844286085726280) (lf 160535408967684) (lf 160535408967684)) (node (lf 43435877294091) (lf 1008918473160097832) (lf 43435877294091) (lf 43435877294091)) (node (lf 132506789404873) (lf 1004413780731969604) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293461) (lf 1044916484390453268) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740205152083120300038) (lf 3408207) (lf 828760193877082162) (lf 9740205152083120300038)) (node (lf 7852171285) (lf 12214255656) (lf 7852171285) (lf 7852171285)) (node (lf 1098999269451923604) (lf 8855355995265201438784) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 68727597867061) (lf 6789149491433807593480) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570453523) (lf 3539321) (lf 1098979471933505592) (lf 5570453523)) (node (lf 12550824091) (lf 136353133035596) (lf 12550824091) (lf 12550824091)) (node (lf 139103322218715) (lf 9298276037806919712880) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521933496) (lf 11140382732) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14832345237) (lf 16913031292) (lf 134154512400466) (lf 14832345237)) (node (lf 8412634141899923931268) (lf 8043744272225569259548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 1004418176765280294) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 7231871355800711905300) (lf 8658034801) (lf 8658034801))) (node (node (lf 8486322024707295297670) (lf 1135026965952036954) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1135043453861691432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943819) (lf 1004423676470984774) (lf 16040943819) (lf 16040943819)) (node (lf 3309861) (lf 97867675353126) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p40070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xad215cc337057109ae0e8826a84cb0744132426983a209a21d4c35f07510e961af83a487430d7c1d043a386be0e8a200c3610801100e1b08402893714bc24d449d8a5e127226fc52d09bd136e29684da89b314b426c44dd8a5a13722a2c52b0a89150e29585428a9314ac2a452dd86be4b728f4c52f23d148660e89218a3e70cdc8f94619839e186297ac045256604ba979c5910d4d4bc68d981fd0b5a0f520fdc5b703f54bbe2c885ed25db15a435352eb91da1a22405c8fd101520c647e8830a5cf4b9c34452e98d120db4973c85f11e54b9607a92bea5c71f7c47952e180c64b6c92652df80be01ac1ea52dd80d616dc1d452db81aa0344016436d86aa0db296cc5230f1214ea2a3c50f0a8d4b5e9668654a55b4ab454252d5837205240b752d382be032c0d952d1837622f40b787eb90aa1faa95dc1c1257514fe291853ea59f16b42f852cd8c5a18ac2bc52cb916a23ee47e88faa5934b2454182c914fd4b2616582d3157d4b1e2d685eca58b017c961c045010d4b063ab875f0e894afe1aa8041023e4a2c1b652bd86c60d7423e52bb8a461e2429d922d0685205e4238816a5732b2454982c715c14ade00c8021010d4ad695792b0a567007404352b180be07f2957c5b50b621dca911c78d24454ab656082c715a54aae2ce80552553175c03e88cd0f7b22bc3de52a7857604f404647b1839e16b40fc465d817e08a214ec5a30cba0a742ad81f10f62231a952c7770cfe1cca951d29d1e794a862c085d69ee3026410c4f558c7218d42bc4f53890a12c279ec0990439152e3cb854a88133d4c2048f3d08163dc2204cf531eaa10247a0529f877a16041b64f55881e3d4e7aa8f53082a3cd294ed1c50f8146b68d68abb15520b24555529b8ebe1d5438052998ef21cca94bc411081a44f294ac03d06dd4a4e04f821c86df161c1b747a18832161c2fd8355013200f43d0485f915e217a948c0f7007e09fc8f5928fa3c2047a3efc8af0fbd4a3632986510ee54a2e43087e1908e1f82730c415082e3982944c5670ad21c8a943c55f0ac21c8a8d9c5b723654a163b287610ebe07d415e81a904614a0e3118331017e089a940c77d068149fe29187850a7949f62c485fb013247fc10d927ba38a1fda93cc65b01ea047c128881d0fad49de928878b0ee549d61af85310a5e0ea2937c79b24dd49ce37786f70ee549c604f821a903b240440e526f8a56072c2a5526d819e03ba935c20d0406401a934d2672252162c8c952678b0a161c895526582221182150c32f0541498e3db8858a34f0cac8d35261806e0daa92fc35f00ca03641d441fb839e01ac11681faa4bb0a948d9525ba24610647ac522b86561e14915923924b3212440cc9151031495e0ce81af01dd05b6291853d02da4956459925392121f928e4c64d239221f2928c7130e2215e2927c5ff0c7949360e781faa367073c8d9524ba49244a491e9114a4934924206840b1ebd49268b484191e9d491e300840107fa009438c8578a48b164434c85eca487164437a85eca4830634072523f8296130291ec41308163cda91dc6230c9948e631181e3045110fe29880d9087d48de38c845b09b548d675e8ed50832396a919d2332252105c7af5233882a106c79b52319eb6462c20c9124a45f148c0e091a70a7a48b642888b9917622e2915c32f058e469a914c70f02a20bea913c2032021489619a871f244718ac3b952218a5614442a3521f8a5a0cd43908772a43b01241bf521b8bc21be290cc6750222099a90bc0f5024148562c181dca427169402b8390a423080c907c1db241b01ec905c7f90f6f240c3db470390ae0db237fc7030eae1bfa904c78d0e89481e46987faa40b08440ed52038e5a106c30b436786aa0d9a900c72d0d1547fe01d81dea3fb17e430951fb86aa0dba8fcc5fb0c2547de1b5861723e3216c469c8f711a520368f8880ca3eb234430947a98f5223c434547a1843a20343d0885706dd47ce3648141057147c64808856a3df05ac05a51ed8ce61c8413451eb8b1a09fc0ef51e98d92050424f51e786b6196407b8452a3cb030430b86130ef21ccc073890712121f3a8f1c12123c31ff43eec8db0fb91fbe0ca88a112121fba438c87112021f028efc6eb0de21dca8eec16b083602da048c71509b5023e0488011011d476e295854a8c3316b4155806703f9185630c854f0c2947668e8812ea3af17e42078616a3ab15e431e86670ee5474e00291cca3a3040c08081b2887f18ec21f51cf8a6218ec22150e983a20a3487451cd8cb60942404c531087d1ec63d8880890d722bc43551cb8ea6193448991c9922a23728e3c90110e1218e3d08862a38b240440648cb868a0bc241bc83705b5223e3d4888e90cb16741c747a38f46232a410c7a91041207e3d18864900b2014481881ea3871eb440a4877920620123d6c7ad10ed203e4028903101d200e4808802902323dc40851c181d246fe45b87d191ca1f428dec13b027e00b28ddc13d027200b28dcc52d019e0334016845d09b613643008400a36f1c540ab84daa36b02fc07351b380d607f28d8c83d122a24121a1c32b068546be142810504cd46b68d691af058a2afa8d7cae1235b0b3c1608ac8a1d304143358266a19346b48748419219146b6209840d21a946ae0e7856904c207fa1b4c35506d146a601a803f0076394a8d3c1c10681) (ReplayFast.packedGroup 6 0x22e429f53bf807a02d29dec45509b61d7c24f53bb8f3e1fdc0ef53b9817e188c95353b790de0f0a9dac0bf01c9144e2898548a7671d9c11853b189e61dec29e53af916e238c3e888b1103202fc31193ada476197410580e6a757052438682fca7531df49d253a786e210829d2c3430e6a4e8e475884a8927225424947c3816a175c3d187c2a7431f2c3f9539f83824bea990d3210c954e760948180a60b1e1498292f8a7370f6c218537f8f0e4dfa9ccc18d27054e5e12382faa72b20044305393a37e14fa9c8c8190f994e3e38783dd09814e368dd82baa71703242195389848e0ada9bdc1b926f54e1e39084de828f051c0b753338c424cca9c2c0c108660edc326538386864ce407253818c464dfe99f93250c954d46306877909ea052c38583dd0e6a4d4426047eb8fd624429bec1510e1e0bf29bdc4f325f54de628d837108ed4dde0a884c0a6eb0dc4212537380be49329b8d3050a79490692081708c6318c432a536f8b5a49329b6c77d0685145e0e385170a914dae3cb864ea6d31884218536780ea039a9b2c5b7074d4d8e28a9361838e15129afc1a301dd4d76286935b839215129acc14b09da4d5e38584c0a6ab084476a5353838e14442a25351908e243a9a7c0c10c42039c108864ca69b1384996534b8a324cb29a4c3ed01494d1e1f4843ea68b145498f53438a1a15229a0c1610e421372327c50d0a851926327874b0c914cfe0dc933d8f0e0d0a99dc1c923b54ce63e988508a1714bc22a850aa66f1e241a1533587b60e0421752fb8f124bea999c0c108614cc62c885f0a65f238c326532d86e210aa995c17124aa14f2994c71509b94c9e310838308654c9642988e8a64707242a445478392151a990d3190a7d4c7e0e38548a63b1884326531b8a7a4c6645c88e6a62f21f43e65315847e023a989c5cd24754c463148228a61f16b4958530d81ce4a7c326530b911e2172975c88925d54c2638584bea60f048400580b4a60b1cd4981c8eb11654c0697c92ffa37e039a97ed2f106814bee1a192f190a222e429e52e190be1fc2969c8170fe54ae602d805d03654ad63d587f0a383470497c52ab832a230a953c0e50c964a7e3ea88e8a52f18bc22052958036021a940c58b25d149c63178654a4c30e4c25052478182039a91fc1410d9247a422b82bd022209a2918c8e30c9522f642288bca45f044433a8268a4471ccc2c287348e07162c38151b9819646e28fbc35523ed486e0e792f0a4230cdc9535203876e4aaa900c1cf256905b60dd816ca3d700d490851dd839e4b828dac033023d247601c91dc9237161490049198b0a480a48bc32b245d245691992308a8f14ac2a349138a5a4b4a484c413252d241e20c9294920700dc94f47138e26488a32ec3310cb9240696492b891fb0cac940436f86aa0dba47bc35524c123c62fe927091cb149491f486586ae219245dc03f23d522be1b09246914b1aec90d42278662089a42ac1bd236914f6291853c87230d5c1c842a3865e0a8a114c33104510896198822487cb0d641f2429f865e0a7a17cc32d05f10d061958340867f0cac19f433d86560cf21b5c35506d511461ad8450871b0d5c1c6438f86ae0e3a226c35b0899113e1ad844e897b149425e44c18a4a1302218c529086112ee29284ba8f6721543d9485390aa214a422c855108920d642a88348fab21543ea4195917606523f4c8bb0fd1221645d8884908f22ec45247d391761f4a007c847001d200642388008f97211c3e547bf908e1efa412c84710491eae45787aa913b22bc44e47c9915e1f22448c8af11210166472805891c72394471488391ca220a415c8fd1055225647e889490df23f443748eb9212241a450c909114121ee484887a907f242441f4829921220a2460c91511811ebe48a87ae913f245444f487d922a21f241ec915107920b648a882c91b7236c47848ad91b622b244dc8db113520ee46d883a915723dc455487391ee21ca3e2c8f70f89226648188989073240c41c47f592021fd23cfc9010f3d222648088888ea724643a948c7923a1d4a462c9170ea5230e48d87529183244c3a9466391d6198a2adc8c30ab522fe460855a8feb22fc2ad47f3918e156a3f8c8c50ab506563f981948fdb1fc40ca47b38fea06523d7c7ed032901663d98058801f1ebc00747ab8f56003a3d3c7a7001d1e963d2800e8f3f1e7c00747e58376148c29e88b312121f940a4816f120e1c3439988b1122a20f413c82fb865a0bea17ec32d05f912fe29284be8923149c24844938a4e124a21ac529086910be294842e886714a421943e786b20f9a229c35b08a514ee291853a8a6f148c29b45398a4614e296cc1c125b1024629680908a9714ac2a552b1839e4ac292ec5b724b94be60df927ea34f1e248d352938bfa4a4a932c67524c94bde2c491fea46f071c91051ed83a247b2914c32d2451484e1ab9212a43b0d7490e51b78a5a48da285c50b236d08c619c8230888714c4221437f86ba0dfa26bc52d09ad10161b0840487ff0d841ff43fd86c20ff28d7c1d1235d10f6298843c887714c421d44418a62110215bc337056d0aee19b82ba857b0cdc15e4305866a0c120fec1cf03f907e60e781f883ff073c0ff426383a2098a133c1d104cd11861b1846083ef073c0fb43a786be0e9a251c52f0945128629784a0893f14bc24f42b5866e)) (q (ReplayFast.packedGroup 6 0x7a495a5567a6da1ebc424556583724faaab1c0ff0cc2114aab0c29b05b5557e42988feaabb236c46a555b84a620943f955598f060d02aabc55504a1555640181eeaaa715a42b085f0aaa347ec8f88612aa9f0db49858450aa9b19ac1458264aa970cd419b866b050e0992aa4c335066e0a24a0e5547848617ba953c60d254d551636c8688aa8717ec48c5541896e0f9aa9fd505298954f640081d8aa770764a9cd2070c2554de1db9518a877234c8ebd1d70bf250eaa9ac33906660912a99c09b07c9543e2ce85d49af735eca8794910ede1d7419c833324ae19541225531902a1f24a62552f86720ccc92b8244a4570324915552d81ee047aa95c6592a531b343445527806e0db4931807aa5a717f49699292aa4b20341b55523a38a0872a90c0ff0f3d525ea4b8b9caa3f00fc1069470aa3b010ca8dd3e303b9546602a807caa2b54540ed4c53813202c2127c7a30ba9092e19a8337049e092c629551780864f8c0ed5515806e0edc02a87ff0f7a01f2a89c5fb0fe95446a848af6aa1f53b46bd550d80220dfaa85c5fd07c9542657f84a715f5541e2b38400aa0b387c0b58d5aaa070e442aa8450aa030e4422893c5911e21a290ac583278a4852a7fcb1b09c62c82a7ec58d04ee0772901c57f0dae480aa7dc07d29f31edc3fc81daa9ef1a7c37c54f58ffe076aa5dc0f504ea52eaa79c8910ffd53c63d587fea9df16dc03581fea9db0cdc19c87b0a9d717a437c543b813650ec05a54e9a3f6526443054e7875a0db2a72c09b0ffe1f2405a54e38b06010c1dc93e303bd538603083a6a9bf027c2fe83e6a9bb026c05a54db86ae01543d554d98dae1a22a6bd4a703b15356088867504d5534e1e694d1808e0dfaa67c8d30c2153360eb94cba98202c2971d2e3023d532608f92e30d11531e3358264a98b026405a54c38bf63cf2a60c7c50ff552fe1dd836ca97b1b5c55d54bb823e478490a54b98d9a0baaa5bc3b70b3a01541c854b5807e047c8f081dca9671d743b58700a963010ca2854af8b560e9aa56c66101fe1142a55cab7156a139455e54a983ba529e34494a591b61ff2a51c0b50e4a059419454a18cb61a22a4fc58d0cb65276344949b91ea526640081dea92f29f41638aaaa92b0cdc19982e6a9271d743b586f8a9230cdc19c948f80be07daa46c6230c95522e196870d118152264168848a90f1e1c9c1c1bd27055216021836729074e540ed53c78ce64f1aa40c70d0e6951fe7d6827f21e951f601f81d6a8f702ac0db8170a8f31a543508f54a8ef1abc25486dea8eb476c0cd8808a81716eca0583d4a79303249e454179172211c29e818309814ec6272870b0ef606eca0b93b0814302842125425837e0304a12853ea5430ee49505473806a08342c6827d28e301f4a37d20b03b951b6029803700fa498c1b4546b82c21c8426d54698f161a6437e54198ef65062a33c7930df9519606580cd0059518e288931f8f264c7a289c78f0a25518699c8340a8bf05249ebc70d05f5072e0e593d6a8bb1b1c15e545b8ef6139429e54598f26476aa2bc78928a94f9e0df93e6a8ab06fc29f42a38d6e04dc151545390622102a28c58f06d9513e2728cd6a89b46ec01682590571512e25584a709362ba2a23cb2115da12a45875175a2ea511a98ec5cb2639128e0a084a294f3139453c54498e164dc2a23cae9288b129c578517589561294589511b8812242488d841922e9042e087810b0365510e2538a6ea88317341e14b8789de13c42718b86a87f115424d543da87a13bc2798a6ca87b2c042788a78a87713b41f353f181ae18bc9f854398a360dec21554378a364e740a9802ca86b18ec06c8440a693034c9a45413826e504a9ecc83f10954cde0e09336a6ef1c3c9bb53b987d21082918c4f50c1a1de40dd93b124624dc29d6c1b70ef202ac9dc47e791824f622f9c5f30aba17d23f1c623017e1f8c3f388190fa2238c9d65241836e1f4c3f49240a86702ac0db93b1237f46fc07247ed8fda0392a18c455093d50be02981f0a85b06ec9d8542b8e161cd2a03d40702dd50a6a148b8909ea336aa14c4f309de2de2a13c139056950962189423910622da0a9c153024a0602a10c24924514c0e12482faa5334c0c94c541f91ce192aa0ec10504c5506e0a084a0a83314eca0bd3030e654dc63bd9370a823504422a875f09b550561b1836109b1504e35b82a0a823115426c849f07e246f2a07c01d025d124e2498880a81b056c0d9540b80de039aa04d31701cd501e3f48842a46322dc3a792308fcb13cc3f2540588aa47a2a01c0b128031f2c43041478f56205208bc117028d21663d18858a7ff011495c802ca7fb01149fdd2b9010d4fe60e4854aa7ef1e3c2a153f58f2e150a9f9c3e90a8a150c0cb875509b91226423814b0e16065424484bea687072c3cd93428a8f1e3c2a353f1872e11029f7ced3040a3a0a9f6c8a1116548860e3879724414fae1a1817127d31fa442853e7818203929f2c51908554f8e9ca836ca77318349dc45178f1e145a9f0c3db087d4f7e0a9815500594f762e680750c924a7c07453db83660abc11847ed8fa21fb243fc8a110fd4f6646e864aa7af1e6c2a453d58b9a01d498653d38c2e4f463e588d8a79f0f7443e8430a79b1b043b953cb87ba4f263148430a78f19bc3b942278c52089a9e2c5d727871e8c3fc53c190a2) (q (ReplayFast.packedGroup 6 0x21d643a8d5e9b23160c8ff48759c5211d42368d911c1e17ec43a828d05e63cf43d088151bd2377c6f687ad0d5921d62fd857d08da11d46cd8e071b3a37a425b86ad10ea223cab18da69b3b106c01e91fb10ae218442d91c70f9650ea6cdce411bda0ee4723428d8cd6041414682689b2336346c88d9b0b0200f420695bb10ae218442d91c70f96234c8eb8d9c9c8f383471d809b08320d544838857238e17e41f384b907ca216c46988610f9600f42be8679290a562405a8211036e4792707c4290a5a383c7238e3d1bde103425b8af8ab9321843e580b4ab8f5314a00836e90e7015c2d2838e8f4f223c3d347a58f4a21cc1f255c5a5961b9aae1c06124e956f629785312b791ea63d4885cab83311c5a084e7188956fead38476ab7b01841e483a2ab7710348fd55b986e212a465e55b78ade1182adac7c70fba046aad9c66b04d156be29585312b5d56c606180c70f3d56be58284a7161156b62728adaab5704ac40b55a98a5614b4a5555a78a5e14b473755a58086520c8fd55a3882e47eaad0c52d1636139c1928a76ab3f14ac2968817033e069c0958180902f205cacf8b1709e62c72acfc4e709da2c8a113c0c9044d566e297852d1996139466855998376564e9cc853cab0b4a2c08d555181ee196495a55418f0e18840de93eba65e0d029d2c78525f24e6698c864ca6cb1f143d2535f8f0e0cfa997d32f109d4b4e0e087890e16139447e91eda7461cca74cd4f901013a5625484ab17d93a461e7808c9ceb041c2304e71854a0b9a737c36324c939a611f82f09ccb09fc0ee4d319a764b746984d0d80c20e8a684c4f5015606dc3bc939927d5329e3be870b274929e62c3955094e309e4914483f80d64d9240bca7114f229ca408c7910e0117d642c85d488a70ee42c086dd0412175a1c5c19726bd0e162bf94d883d7566494881ea86fb1f7c08f41ed80ae07ba0f5c3852b32163432c8377008e0124017801103d656740ef87f70ffa222446d84510d12120c73a84850dae39bca578e7683d756642c68659008e012401781eb1cd609f40ef87fd11b60e2c34441eb8026012402381eb070a56642c6865906f60ddc1be802f002e0054008835d03da076c3fb91c5111211442418e75090a39bc1d38569107d07b66878d0b08a615e4339958303da3992229c58d0cb20d6c2b48453080639c414185990ad209a417992d31ccd114e32c84b508a6224c40b883e870b56642c681eb0cb20dec1bb837d008e01240178015002600441ad800b01fe03dc07e8e69070a1f043fb88d103be076c136827d1cd617d4200840323da39e465385690b325614408855b0bf6399a653cd0f1a161ad473b82052b06399235ac5ef0be218bc93945f58b1a077c13e8e6b04da076c73885f51cf119be2d695828beb343c68585f90826562448c8613016a06dc31f816f0bea494c73b83451096173499f8c6a870b004c024804703d603dc07f8e69001656642c6865906f60ddc00a801106b611148e291c711121ad413e8e6b1cf256142b4866f1a12100c73885f908260f941f387f5085a11241d28e6f09360e146534d098cb20ddc0238049002212d42268483074e39bc2428e748d6b19642c6802f0092011c07b81df0ffa236c34486b5071639aa35ac0150092011c07b80ff1cd2471435a883fab0a39e235ac047009219642c6802f03be1ff446d868906ee0df42b486cd107e39d21c5c6db1ce907aeacc865906ee0df40238049005e00542fb85670ade07ac07f80f71cd216341c587f70ffa471446d8e750d6a1a24366883f8dae17c473b46b584da09a41798f3d1ccd0e2e2c68d0f1a1615bc2b381df04da09f413482671cd60c041528e6503b607b61028e770be217bc328927283d756640f6856f0bee19641bb8047009200bc00a801106b61ad4738858d01360e2c3fb81df04da567413e826904ce39ac17982a51cce399479e81db25a620540f587aa8717159c2fb835b11121fd43cf845109060e2cac946b5a5225662356c09b082255020f6c6b5048e00540178049008e0df41bb959b0bee19641ad858d03da077c07b80fd0fee1ff46868d091cf2399c8e287f511b649f479e868b0d12189c38687770d5a23143a9c83f05f51ad6023804903da03fc07b8e6883db16340088015005e0124023837d06ee566c32c81df0ffa236c344868b0eee17dc1ad87f70fea22242b3845308a21494241870b074e3a640f68e91090a3a520f6c6b5013249f43cf83310c4e04d406281ed071601643a94e999d323b2404c838b0f3d566eacd959d84ee09fc734559b84da15bc32c835b04d2099c17983350c0217fc2b385f704fe163413e8d0f1cf2399c73594c3054a2044732855b0b3e39dc93985f0ab33011c76b45f58bde17d42b485a704d20c0493955978b560e92acac7dd0f8d564e1d38e6e9123224441155918f221be4ac7c7670ca95636341860d0ba1562e9e181daab13026c20980b0ab0f0d6c07e80970f3d0f9604d85f907c95616141826905e6530c7335583854a07f2ac0c59f285d55fe2ce83b70bad0f9620983e4aafb0a94133557b8fc2047a947d28f25ed55e61d6957788320daa251c6c9094555d61d083a900c20f62ab9c03b006a3962ab8c7fd03ad55be2a881de90ef21dc3fc556d8b1e010c0ef55298cb654a2ab5c58d0cb60774ab4c25103d320743fb41e783ce) (ReplayFast.packedGroup 6 0x11a43348cb91b0611841dc80f1257d208ea7188230b3e167468883bf0a9a00d410881dd0ffe1f7c3de807d001256ba411d2650b3a167c2aa85992b7a35e4958805f2b060a646d480ff04a2208c3ef95afab5e574e01f811ea9c7538c6c152658b3e16742dd926507c234c2a8dc4711b394b8e02183b92a3534960218d24a4cb167c2ce8d730d5a1b743b485bb0eb61c04297852d0a6225ec97180f701ea574493294d99b524b746b852e38b3a167c3568d730ed216ec3ad87010dba14ac590852f16261294578852d163615342aa92bf1b060dc4a8484e31b3a11bc6988dff00724b8ca6c55d18a5e14c46bf92dd1bf552f62978531074249d41d5804d00f9344629785311a324b746884dc78cf216742cf875b0ed216ec37c94bd0d5935ce29785311b8e4b746b94d318a5e14c469855cf80a653eaae6c8030f69572e10282111a21572629785311a1951c60299470ab732adc2538ab2ab5f11d46af55a3854a0992a89cd611cde354aa80c3b3075e37aa8e0c1bf238152a62be9512a87703fc330955a8ba318142e8539385e609a2974c59f0b3a1ab2902c72d0d0521661dc92a110b20daa8f5c3552a8647c44834e0d8cb21a221f0c3e11c61365e29785310b3e167470648d1804604ba3f1c05323d50f866af8d9707c21f8c4684d5990c21f2c62948d18a5a14c41fe856707fe006c714876d0eb61954468841b0832388c2388de691a317ec01d85830a5614b490287ff0ff61f2442f88d3298a356430b81651bce1c9428f88d0a40b00ec2c181db23fe081468e8d7d249a08d496247e39b2e17ec01d8e290b06101c3f18165298a1f2c3e4886111b21ffc30981db23fe08142e6836b1bce34749028d7c8fc7101c6cb85fb007638a42c187e3298a1f043e587c9238a23643ff94c30c2e076c97b82f30e4a083c1368dcd068a0ca23f1c3e11b2e38a43f184071c521db43ad8655085623462fd80990076160c711939311a2235c46c91c50f92200410d8c5325d2076a9c9d54308ea38da974c21f01ba083c6e692d9868a09123f1c4070bf6026401d858309c2107c6f38d5910ae218442d91c50f96200446994c30436314c0ed8613029206dc32187e302dd48161b88e469c2304140974dcf81fe094a6e4c85906d91706ae491fa87c30f846af8dc9240a11c43b4875b0df238c42fc803b1c5215f423385c106b21fdc3ff885f2b7637a46f88d830cb21fd22e0ce291c6215f401d81db041e104c2fc83590eda1d6c32a8e37084a373c32c8e110b8216fc66f4e118afa1fd442b8d591bcd373e2338e111b9d4aa68e383e4a40b0f84704c4731abd372601d8e3108e6119c7048e290afa3724708c75b0ed20a3c1a286f905e1372670886591c52372410786d904fa52a28ffc583240947962c181da9c1f14bc298805500a638326b2c27d157535661b583b91c3934961dc92e899db07043c48341245a4b625b6d40106d521d62318d6087c3067c0d3887507c235946ac818116da120265cc52f0a62167c2ce8d4d25ba355a5b6c4111ada38a43ad852b0ed2358c37c86d719da32e45b6837119872de42738cda99730efc1d98d0f2b7a355a5b6cb6d09ce330a1f0c8751a4a0f847038e0f082238a43ad87690df238742358ced096e479465c837115fd47961df83b31a3e56f46fd4ced8a5614bc2968cf519ae33b41b884a51971383e692887507c2381c208846b1c52383c295852f0a5a391471f84b723ca33acadc8cd2a3cb14bc29684a7095632d41b88ccaa3af475c36c86d71ba5475e72286dd1bb532e6295852f1986511465c4f3d910a10c271dc0c1037e377e9c980e69b0714bc298859f0b3a33966bb92dd1bb90f8669288751c521d6c29787690a621be41f08ddf1be237ac36b8e3b1aee360c25b8ce51bd20eac1d98ded1bba15a41d04ce58b3e1b5c2bf8359096e37a46f68ce50cae22fc3d18e49840a175a71dcdf11bd61b5c2bf83590a5e14b429892dd1bba16746c184b71bd20d8c9328ded1b4e339432b87f511da09dc3444d838a5a2c6a1f0c8751a4a38a41f08d831c1f1b5c70e4d839c1e360a356c52f0a62360496e8dfc87c338a41f0859f0b3a37fa1f0ce291c8a0ee401e85812b46215c8e38e110d5a21843df886306aa360c23b8ded0ad238ec1c087f507c2361c1e78e471a5a0844a8c4e47808a2c5e02f808c87c314ac296921310e6129c1f08b169c7714bc29895751c05383e2c085550b3e16746ff803d0a5e14c4ad1885d11b61a0c3968e0d9b0a4b747004dff8a5e14c46c392dd1c05360e01e858106aa360c70895a310ae471c35687f50bf23942672c52f0a620f84ad78ce49bdb14bc2968e748d5b14bc29685590cae1ab473a8e3e9b0700f42c095a310ba236c6c184769b7304141344d838b0214bc296836324ca041c23086570d061a2439682771b7d349643a8e290a5e14b47068e490afe383c6928ded1b0638ec1b192651b72390432d83b90dae09dc9744d839c1a21d47148e491c1e349422284769a4b38a4724857f0eb61da42358e3b0df2390436b8d83077e0ecc69295bd1bfd360e6ce852f0a62391c2428dff25ba56f46c18d2500a6082c9544e478a5e14b42988ced197233941b883dd199d383e6ce8001000a00f40188ded1a4a11acade8e3b1c8237fc32c8485076654026cec52f0a62167c2ce8d8325ba37fa6cdd3190c95)))) (q (q (ReplayFast.packedGroup 6 0x68c8dc54ff806a53faa1dc35b287521662c08858aa771624a9d528f80764a3a8fbc58723ed55162bf9544ab3f06f4acf52058b0a4812addc0412b754b8e2c092e2aaf300f4abc556b84ee55aaa24c4e5289152ee01f94baaa3f09eca8f53818f0e4e02900d491240149e613c9278a9eb0434a7a540d837e503269bc4e71a6d538e2c194e2abfb00ec0ed51e1807e4782afdc03d2b75114e2cf8452a79703249e5538f82a24e3aafcc51b27394ed60de93b4a5f706fc97d5239866248e2afbc58f06cd56061059580aae7010cab955f58a1a15129b6c1b926d9241e1aa8906abe716742cf901ca543163c95055f1813217ec10d55ef8b1652faaf6c4c3080557ae1f680d30879506e364941aabd3169c2d48772aac308041379560a9a7164ca6955e38a0a578aaf3c6b10541579629e94230865578e22a95e182ae136aaefc7670ec219dc96655dd834206640c055db8bfe1012aecc5af0749575e03281b2886b03243148434ab3f0cf492c865caa9f070c06681b29d773aecaa7959f076e449aaa7d54f1d793aeeaeb954f1d75575eacf910eabab3a4c72d927d1da956c607a91e2a187430cad7c27504fe42ca861cfdd04ee3e8a7e5d0c304ee09d47e550c39f3e09fc8504feb9fd6430c13f8fa89fd709dc13a8feaab43444c13b9084ab3f0ef41d89150aa9f3b4c1d78ec6aa3735ec10282011ba953fe10194f9a9f201daa7ac1a7034a53a69e3826892db25ac4b68578a9b306e40de8a0691571b34a88488d91562232a5ec24905014e1631080c110a2213c3e9888511c64e14073544b9fae09fc8c654458c6615e29f9c4fd27e5503605f91bf25f1245e3c48916a76303043108432a5d3028c2658402a543010ca74527b8eb21d843a252758f161be2932c52d2819390634f86fe9c1718849d24d378296332a675c1bb02dd332e0dd817096cf14ac2968cbd16d213cc65f448d9c3a12345b38b8188de388a5b3c6ad07661234295852f033e069c29684e11a6e12145b3847503022dc45bf8ccd09d633aa5bfc52f0a5a13c42738cca96e314ac297852d16e22dfc2718b8096cf1214270852f033e069c7058b6708ea0602705c4850a5614bc2968371196a139c65b4b6786e22d9a69bc48d08d2385a680c4e5160112362dd848d07c2351468085bb091a357c23683e11bce160435695011a6a350c33080ff090a010caa74d03890a52b2680c5bb091a357c356950107c2379c6be90e9054a35142c085571a6e010c10786dd1b924a82246cde70d5a54041c085bb091a0f3c6808d029b330a1c1334d01ab4e1604020836d10ba226c35683811a023d4c70b4d01ab4e14ac3b48d009a071ab46f395010b02340c95f82751b5d340e07885210fdd12366f385810d5a540424687ed1b6912366be848d00be379c35695010b0201041b68857238a14b429895a70cd638e407b92bf04da09ec6e982a52b0607dc1338567043e008c2028d9911e2382a680d44b15d91fbe07b80f51b651fb607a8275257d1486297852d091f19a4230448d8d5a0e042dd83d51bce54042c0804106da21843df87e110ae35f43ad852b0a5e1da4296853115d22bac5738aed24ca390424680f101ee03d471c8db3288a19ac380869f2af912361c483570a42046cad8879f0376052c1f1848d1a06348471c8079091e029c3f6448d8a4212342428d010fde12f2720c52b15da14b4575852f15d201041b688610fc219e4232866908c23904078944502361a649d88af2a4cb0454297852d09c2139c23c811b0cd203c423051ff8cd61a9a8f1c03f23c607728f0c27b03b937fe14888ca9b3b22ec93d88f09b2f0d141744d8390d61ffa6b9c0332a3135be1a28e7099cb14bc2988ce49a4b00d48ff4903854a0ba2411d1e12ba51ab66fc852f0a624b746be45578b7616642cf859d1046155c68895c31af234946af86ad29b209dc6ff8e4708ea0f3a356c5990b3e16742ab8d112b8634946af854d1ade35ccacf820f1bfe11d423986ad1b0636741dc89031b2d35beae192649a4b167c2ce85571a22208c2cc8d7904ea09eca6c8d251ae5155e10885569a63118423e45578b3e16742ab94d925d20efc411854d04ea09dc6af8dff1b2e11cc6ce84751b06240e20a94848aaf4ba41df806f104609b42ce859f0b321d6c295852f0ed214b429885bb0aae35cc380959f0dba2bc46ff866b12064b741ea837115fe11bca7f8d9c920706b43b48d79057649d400e82668aaf4ba42ce859f0eb61da42dd85571bfe1be436b8a928aaf19ac2cf859d2b4e574448180f70066208c13685570b3214bc29894f525ba49d4a5e804d0f6a34c43cf80991add53d66bc9483854a099c00e9582920716742cf854d1abe00d4a418dff29ea155c42f890308ea360aa41c0351b2e357c974854d0aaa155c36b94831206360c0ed87fd11b64814a8d54838a9a520aa6cc52f0a625362acfc27d104716742cf88230d59538e10881dc9b8f00740fe4cb9a94a0772411c59d0b3e208c6ff8dc71972360a6e3c59d0b3e208c6ff86d71b8e1da42dd875b0df2538c6af84712b3d538e2ce859f104637fc36b8dc70ed216ec3ad86f929c6118cacfc52b16423674ad0959ea9c716742cf88231bfe1b5c2a685550d1223cc3ef95d101ee574a932cd791a4b017cac14cb98dae15342aa8d24904716742cf854d0a5e14b441195d108da) (q (ReplayFast.packedGroup 6 0x81c8125735a1e2082c804572f841a5cbab99d00904063abab98c2ef0506594a9f7d72927dd5cbe1008e82ae5b432c75783bd21e15cae54784ab1525337e2e785cd19bd3fe610882031ff15ca610882032049493e2be8587226910de21b924ea99b0264a665727807e39b2b92c58903b94f4e2fd809927a602c2b91c05500a64072b7fc32d11415ae6b7f96b8ae431e149cc532f8f0e4cbc99f571fa8464f22b8ec5a7249d5c6e0a49564ad735ae456e56f58f065bd41a056138d5e584ab8cd6490b924e62b8bc5c90c995c560e08aecae2707044b94ceb8296139c67557118b065892b87c58f29095c363c3864aae17591c98cd3190c914c863c29320a45b07043c4853f245a4cdab84c7870c8d5c1e3c386472e0b4c9499e5703833206a4077570186be0d741e856ffad7206e453956fd822211f2b7dc70b029613b425f56f9837229da45ed42d117a4eaab1ed4310a3d11760ad845c918f16bcb1e47538ea6579a422c32d0d620b1412488c7106a2114995d5e7223f062c17d511b8a061d12484c1bf26551026204911b1212106c20b911eadef589c9c74f3d9e7a2142995c0ab09e24caab7ad55f0dc909861308328ade748bc25156f180ae07c23a9c753105d52063069480919f1f8446756658f065992b77c6e922e95bb687886d721e95bae87696e9a30e1b648c156e789ca2d6ab72c8eb0e5d4bf63c492fc81671e0435784a701655b8e5068a13059e288ab70d12b22aa0ec476b5651861a5942b18d63123b5456e1d8915aadbf48bc8f456dd8a0234c2b3dc7672cf65112083c10708ed5b6e917828d08f15b662fd91f6adaf066415d56d584b619da6e7c65b1b9d5b4e9e181d8accb1ddc64f5611807659923b6c76f0eda1d9c15e81b32c221dbc3b6810921915b463c38340ad9f48bc23e56cd8a062b6a062c0c50f3d5b2e2738c7aac97592c59356c9964a2c7c2538b10ad8f16bc1d454498c1a512222ec45d09bd5b163069370ad8719ac13356c18f021e0c64d56bf84ee3eaab09c7832c253bde01880331ded483e01a920ead7b116424f56bb9d9e45341db9182ad7307040dd8a68987f310c61f84e518795ade89c827721155ad6767912307624532b59cecf22460ef48c156b1a83645d2b57c5af07415aae2ae96aaa88f2d842738c98a2eb45d4a2346e9ace61ba2b50c66b2d415ab62c48e98ad57157c31e56a989ea13b466956a7860a0ca2b52c5ff08012fe6124941297df2fe42528beead474c64b2356a1ace211f2b4fc1412ce20af2b4ec50109ad311627784e518895a6e02e8142acf31414b3c56998ece0504b4c84a306be3d540e781d105795a6631a86390ece0d8cb388f55039e0af2abad575079d0a8e0f182a2ad2f1d643b394eaad2b169c2f7569383720d02b48c5690ade18f2450c529271e1c3c450568f8332127ab45c6952d155a3615c82b7027a4932b45c7610eb214643a25683ad060af222bc457093d5a260d08090ad0f1a7ca33568586e21202b41c1a106095a061c9849aacff073c0e882b6918b522c38689050e65228645088c4acfb169c2f65407a8be0524a03520d806a4834692567b87265982a22c6372889145628a9322acf3116caf05677a1fa433c20c8f28aceb127c24d813f074959ce1b1835f093559c60e883630cea15e2b37c365084959b612d82b8acd747a4173566980d20af2b33c70f02a212fab32c58903b51d2633a847c8dd346f425046e58dd21d24372566389c211dab30c45709354bc60e0878909de4bc416688fcacbf1decb2f52fd83824bf2b2fc4ef0a6d332e6658538acbb460c89183af2299124e9c7887f279504de064813709251fae385814b0e661fac0b7565b87b64f22b2cc70d05f1595e28d842a89270e0c35b8492acab43c486d83af21954d969b280b4aca7050415e52d18eb21d9c37c5255a5a214f2665d255199559461358296ac9f396c7ae83bd1e6d59360cb84da8927124c219564b89e633b297ec4f125f959263c2853eac8f1e1429b546fa8de01dab22c59d2429590e02191faac8347440a1563f86ea1a942cb4e99806a3a62b1ec3930c79432608681b29e4743247978f1f08163c8aa78c0f529e158ee01a8d25076e01549064f41808600ec7a0563982820aeab1bc2771e3558d602181dcaaab55543fb5633803a0222a67d4cf0ff507b62d281ecac630664250562f8332476ab16d0cb1d5e0ec486d4f899efa09dc7c4562b821a5842b14c1b911f9589e450884aac4b00ec7648c52ab3b00ec0018ec9a982076a754cea91db63b241d68ec29d533aa488883b5226d3aa61d883bb22b139eeace8e7b04ea3aa2b11c03f03b53c7613b8f1cac4309fc950561f8d9a17ca3f2c77b0fc95766b0a806b0c765762b0ec4e10855586e03381fcac3348bc15e40b78f0202da283c5070e89585e0b08304ac2b01ac92653c180ce4f02b09c3412abe1b9ab08c2ff04d1583e280845508ed5836232849a8dc71ddc33f86e2ac17004c00d808c901f017c02e82bc83df203c0f7486b900e21ac90953c1855607f29dbc1c1278122069db8880ac13070425593c0ac0f041413353c18f124f048d355c58216118205bc4ab0167571429f4003816e000c059559787960184acb5605a59614fab01c8fb11c11916471864484a7196c07a82528beb17d41b556018cf61fd2affc0f523991c0e1aa8702a373) (ReplayFast.packedGroup 6 0x1c343bb867f223e4cac0c2882711f2241447e94bd0dc61b843998731007e15f427081331082517c17d82f9031a062c0c7814d029e17ecaf38845106620d4320859b0326173c108820502361f5c3ed87d911a6226430984ef095e1e643fa879f0cc6121402c47998f32264c18d89d68f33072c4c4922113b5064e01f81db0ffe1f7c08d41338cfe1c343bb8249058a4cac48287310e66138435888f90dc215f42dd8827297a1b8c01f911f030a23f4418829f2bce08142cf81930266211430d8641119e1e640e58a82919f13cc255811b119e17523cccbf7178a1e6432a4185858a09240c2532b905a20f4995582dabb20364bf1582b89e606eca0c58298e621d3c32358278332152ac12c6bd0935608e34d86910af160862d583a0b02f15140cb846909b61d542a1415f82be605ac0fd80d0af20fd426e581d9222214c1a1581b8b565382c0cd55f0dc149863ac875724c1605e0ad802cb02b1154b30943f093a1d7c36281a1237a15e41fd84dead3b0fbcb4e58138c5e5a52c08c49d093606a43b38440ad1f516435e968ea7d34fa41a057cd8f1e5f32c07c1a309bd4e1e0b09386b01b1c6438e8578b01718bc4045809819e1102c03c5a90d8215e2c02c2352bb1600e00580acb0031e4432a57ff8f225f2abfec7932f955fee03083c9011947d62fc91f4911b1494293865909ee223422644f78a4a148c27b57f99126200445d530b8a4a149c32c930b06dd13de39684f6a6174c2c22657f7841e4782bfac5250a4e03dc22757f38f2e49c2bf8c26d27c502768e2809d043a05343cf57ef8cc20942bf6c6dd077e176a1f3c5f907cd048e0648122afd70cdc35f8772afd31e1cbda57e380d65f8abf3c5e30bba15e2bf2c27f04ee3e7278cc2771e315f8e2db83a4afc301d450657df8d8a12827e5c3b51f955f762b3855f0be15f6e9e38264a93b1634a4e4ea59d4a3a841d68e9e8cdb19c43368772afb309fc8f157d78b5a07f2beac1b7142d199633386650ee5224632d80ff239a22442285367837a4d9a988c12502524b6a6e9c0c9262137466e98dd103655f4e31481e30cb95f4635d86b90af15f3e310864aa8c306f4a30530d837a03043c3862126195f362878542af971af437c57c98d7a49861c9926103521102be3c5e910215f16ac4887107c95186a3080e6af831784be057c38f0a5152be0c5e724a15efe3c58744af7b0e4ca1a57bb8efe515445a88b711f6238c36f97b98ea2193222fc6bd0941020622f84de80ff0204000807eab8f1064ae357b78f26150abdac623017e4f52bd9c3a12d5e456e2d987729dbb44e48ad8edcaf631e4c2a457af8b922ebabd6c1cf04615eae0de974c891f12042478478874701941d15603837a0d0aa3bc5c90c46580ca3b57a9837a1e1c9c28342ae2f1dfcb8b41238c524f240918228af4f518407257a58c425d32bd1c08b00b601842205603ac061932bd0c3a700ca2022bcfc06101155bd616996f48ea718041fe4185830a060c3a9511f909a2124418883d223e0a82bcec7550ebe1bf2bcdc5df0bca4942b6fd6df23e55c663bf9718ac330504a0d91e92bb25862bccc75f2f2f1a6493a57958bc617749285793844e4f24091c885103504762468e28800b048c002811caf2316ac1e585eeab331e14acc578f831a10c2bc6c0f701ea4222bc4c35f2f115e2e3c2877b1945327e5ae8c9f09da324ab90c5cd0c9152fe01994beaaf3161cabc56658f02599222bc6c108ad5b063bf96c0acdb1b0cb3656618d8259829c5c629271557be01b95eea9c700d4a7156798f264ceab1cc7192cf158563649638abb316dcb0a44898a4a12221bec0f706f91ad629886b4a8235054a0853db86724f6a62cd7212c91315662c82cb05a631525f7c5b12bb12f3e5f78bce98b331641638c74a02b080480a57898b5e15e2bc3ca8715fe0b4c56a5785a1e208148045783a1e63c9420c90ca9ab335641b5578184024092661ccc319ad5dfe00a801d01195df62d385930bdd5dee10a977990162132bbbc2051eb95a7eb4f91e8aee35dc488783b3224d5dd600b801f01195dce810820523055dc61d683b922a15dbe7ac9163081a448abb6d0211eb2419c8c18583040a5892bb5c5a70c795da61c9941aaecf017cba257658342136abb1c0a32ec313440b1575fa0220814893575d9dfa081479f51a1a34208148175017a02e081489d575bae562a12b23c2d31641542e0dc950aa4db07249364d9b8f0a366cb2357598b6207e298dc7852636192ababca93094e2a2aa85d50b2da15d56096804a9d6f2eec48b8bd29d133adc10682011d113ade75b820320195d4e76c82051d095d4607a928eae9f409c1018ed4a0635d3c81882031dc55d3e10882051d115d36a85933cae97173c2e68b24aa174c94b86409f813e542a781c2031e05403e1068203201d395672a82051cbd4f8eab6858f00864f8aba4d56d272a57dab9ac03500f2482c0ef4e878b06469273fd7351cfe083c1008e869cff39fc75a57478b0616242c79140ae8b16c492657438b6208b49264e7f840a39faba0c20524295cfe32c9280ae7b196c3454e7d9d2e081473e573b91b65ce632c868aadeb172cb7a4ccb8376332aa7fc05329fd5cde75882032015564e3c295929983245c6604e959d9e080c8104bcf97ae2f4c2538bce97df3a545f75733ae5e5ccab9ad7350426))) (q (ReplayFast.packedGroup 6 0x11da4c1c5750ac6518c35344b9864e27b418789c10e1a0c6c4e781c1097219e4a0c84e109ca50544f244b98636273c4d3835d06c6260c15f966319d9108e25c835d06c2146c21144b9b1620d741b0989b09720d7421544b98aea00ac2b1835d00320d8c25c86a720fd260e2ba802b06ba0d844c1827d04de42ec8b9913904d257dc1798857315a41d24c1c57500560d741b08fa7219e09a4afb82f310ae471482444b98a1a1404b80835d06c20d8c7ca9119225a439433c84731f7612e413d8e91219d12e64c189af135226ac25c982aa1cb0d8c1ae802b003241fa7cac02b06ba00641b195f72542215c8e28f9520ff04bc23e4fa7a0fe09dc87f4f95ae0211cc7ca8fa704de09d47488fae9f4f5c047d3827b1d2241fa7cad7010aea00ac1b0826905e63a44824827b1f9e4a4c7ca5049a1ca4a4c8244e9180420d7400c835f0dea3a42c58d7f106ba448a0c5c03b031562be01a85892a72076ab80c35d06be5ad4b8058ada38a4a4a816c20320595496a9295f0b15711f43a18478ae035c044af58a98056006409758a788e610a2c52c27d2a39628e13b9280b143163c0ed589f8b0e184c8f888f6ade31694b78589d89c6124ac4dc519084162660df80e4b12f05fc23e58958bd20f3a8dfc1bf237e14f2c49c60d2315273e1ae8361084a273c1ae83612495624615681fc8a5314a44b44f0384223c0a85fc275217d623e2ba856306ba0d8c23c988f08ed256e119895a9ee700ac1ae801906c611e423b869f025d3c6678c8f72a6431884990487fa6d221fc472588f82561a9ab8cc4ab2e31623635e9672a38302ac8e048cf86ba0d7c46783ceb11718bc21d541582ae50528e7c0d9239d6226ad9922f021a0242bffc2e30d7e0cdc15c82b7035a04f4ba18772a17b17a4bff4fe59fca42f413c91a2b10f183498d588585a62b8ac41d2a1219505460a884c09f83435c13d8fc0b1030054009817702c561fe55684ab156d10d64428434b0fb12acc3dc2cf276d61e612b82f0910322049c5525582ba0292725c1bb09ce49526a3ce4b0832351a79ac03b00863cd2c3bc0a3080961d6267847ea8231404a0855178b1e545ab4fc3990d925a7a7f1cfe304ee3e9ac39c7550ced61c635f9468b0df617c36b90c8b0db594c08891e8b0d709eca8e586982766122b5ec6bd2d79619e3b387590e01613e069984e849f1fe42a9824eac831e54b205757aeae2a3ac32c13b093d0bb635e86c905d9618e3d18832b0c31c2c260585f9bda3d72a01c907007a500ac2ec6bf0579616e261851eb0b3147c261847c88bb117428f5857851e04bac2ac09b0161614e06780cb080117d601e85810b3e17d2c28c58706cd613e1fc8808aa3b163ca8e584dacf2021ac25c62f2d8d612635e849eac77052cb1d58478376139c29e5845841a3472a20d649116a21bca205843b0465f2ab29c6c92ca554c6a9894c2b0830e4cc04583f8e3e0c12a29c2492842514ca09583980a6081c03e5835883260d484348c98036004c045488b8c021324201481f8ad215842f545d189921d4a1c8c4850b3a0d5c36b8659111600241c8886910c6207c46d88c9117e17443415835883660d485684711f45563632c949c911719642ce8585090a1b5c228888b11121e8c476958cb06b106cc1c84632159029e07b835b007201541da8485306a15541c8886d0fc21efc007811b014e01e2c1ac0f7007201542428451306a224ac1cc41b215a60e4854583d86b60154242983b801e224c228583988de03dc08a90c3251d60de13f928eb06b1f843df811b015601e299cd33901c51cde33f8736ade75bcc8f9563b8376139c93f93ed097d54f6108963a91eb54f447a539b90a2221431080c12736109a9e6c52f279960ce9e3826aa54f1de49535831891610bac17c4812bda11f2a64c65901ee5322074c22b2499038e071818701d15ee63bf884d109e23ec47197b90dcd55963be814b09da5592a43c0c1290d50260de80c128124ec2bf7c6c305760af412d82f0898314f49f684c0a9031de4a405527877a549a98cd31925f15f9616991a6a7234e44073564185c6565635f8700aaff188c9ccc78527325f0aaaad4e1301152162b3856f04d25a32864d0c91ec125964b28961005950062e58214a78703fcbf7532b81fe07a4bf7511f81fe55aa864d12b0832464a6f6d1270832463a65cc7672ece0aea62bd6410365276ea0080ae93af5f9484982751f81264e01d81df298202b24c4c2d315bd23f68c2916308263d6247cc5670abe17b2467c56b0ac617b244cc56d0aca17b2422d41b2bb25852420c3370272432416ac6bf0571096612c82b4853b164c2d583c70be109462fd92f70fee471410e87fb11a61ff441d87ff0f92207493e82210446162401d82010bf60bd417b865b05360944006800901f20a74420884503720b52422c0ad037a2d32420c19510a2230c4208c57267a1842420c77d0eee0b5a41ac5892a725842419c59f0ba9209e19a8337050a098a3edc36512291f660de8a1e826f18a409b47998bf6185a371c0990f3d198eaca811e8c830dc48ba459b8a5e14c41e398208a9f37b423b42f9a80623da0f7c485296d064e2c68cb92e71063e2c783bb2909062e04c818b0a9e15340f7821a8317076c09987f70aa606168e2821a829b160c1088d25278655fa099d55503b5016616282490d62) (q (ReplayFast.packedGroup 6 0x256e6628b6b09da32f24aac59f0b0639222dcc6bb0b710db602080f72b0a0db24a8c047011522fe3be91ed067d2286b5a88bf11420eb4763494d88d610824a4c51f091d251600c871b0e3e5f9a4a0d17f0cc242ca467ced1076a453a45fcebd11430ed41dd910e907306ec0dc81b7149d20be0e88721060920a60dc81b712592086a6c833c8f4f1e1c9f54709a70a5b42383c58b06d91ace1db90c68aeb1e44a7545639d5a0ebc75a452987620ef486f45178182377a288c8390ff1128e3068d9a88470cac0a5956688171afc15d43878e121c1c45f4363865a1dfc31088a086c31acca5b435f81563cda1aec38708924ad2189c1a908850a863bf947684ab3e2c13b8f98818f208412a40c3837e4bfa015c885108e0f74bc7935680435b944594019884600ac1ae801906c6008423b8479022a0d841b1802106ba030c23c988d0256623c061988d06be0d8c251802106ba11dc1898679018e0c7c8d640c786be0d8c061849d2ce604c4354988d0946102c4dd8abb138e092406382a088170d7c1b180c3093a04c42518951129a255412495e7018f20bc41494bc8187008406180c713f2102c28b931f311d102e010802b06ba00641b1847708f20d8614a812e818f00841b08f7312ea25ec254895f018e233a1b0c02106c225d428b988e86c3518c4ba40c380420d741b184770cf241d40618f730d321a7ca0a897f129a25c418d89cf25a60b344a240c3894e25ea013c5cb23950086061802700410d4e3c3864c804327b4010402786ba0d7c1b1802706a60d84209840b1e71009e1af8363004e27dc2068f65090a3d2a205c4851e650d861ae835f06c20d8c4c843538832102c1a9402786ba0d7c1b19131090a4442010c02b0042009c00c896486a70d7c1b083631e8a12147a840c786ba0d7c9fc89ae818741d406180c700560084013801912ca146c4a040c786be59cc1b08363093a06843af84df02ca031c4fd802b0042009c00c850d12c9031e0158021004e006428c896481870d7c83a96730ece0d841b1849d0352110c0d0875f09be158c1978131311a144427080c701862522063c57520e9030e1a9835d06c225d44bd897112d214a43c081bb02960f74c238f351162227c3d784bd0186031c07f87a7295925261af96730ece0d841b1849d0352110c0d0875f09be158c19786a9311a13844ba894112f625c44b485290f0214741ee897f0e16505c42888c30c5225244ad81c105920d024fdc9ed0a3d27de1af836106c645b4242914693db0d741b0842493cb60d478a4991a22e12148864489865612244c849b5815650324d7d2b707a12646428936c8aeb59cc3ab835f06c658bc24e456386be0d8c25189508a230d741b189e504da1444c4689ed0ac61d0c23e45638aea158c1ae83630d4e11f2416c6bf0df914464f2826d005600644d785108ad706e40a5816e8a233a4415f89e504da15d42b192bd0cf21d0c3538f270ad60d144e78ef513ee27fc4da9413105a21248d3962913f614444c845718e161df4399456b93ca3a4495e86790e8609b42ba85630d4e3c9c15f85710ad625b44bf89511dde514c4e7830912a93c9e15f826d05c6273c77a89711dde25fa77ac36106c64e1c28283289ddf138425a92d31dde14444ba4eef92fe3bbc38589709ddf1df439989411222214cb144e9193ca15d42b185710ad63a444b6857504da00ac13482f306be3d9c2398ef51e4e3e3c7c98fa51e4209ec7774f9386be0d847e1827b21b13e3e821827b1f1d3c9e1ae835f218e09ec7da4ef5890a3c9c1ae836106c609ec77a8fb91f9a3e947c94f678aea09b4015826905e60d741b083631f3e411c242916f1ece41c47d29132a08f0d741af836122923d3488990611f4b026c206803b0b1e17f47dd91fa9f3f0d741af83611f4a163413e90d91e42410c7cf90c69f77548c42b4fa5890a09f47934f9fabf662b442b4f2786ba0d841b190e31e4e411c866809b081a17f410e83ad101a57da748c9e506be0d8c83a8e9108e63e9413e8f9e9f4b0d7c1b190b7090a4282748c35f06c63a4413d8f9fa0f2121483e4e9186be0d8c7d284851f3d27b60158019135d27964f289ed02fe3a447dd90758ae215ac2b1857512d9412601d958c9f7727b44f2817f31520a3c1448fbb27c662341ae907721261b6c4bd4fbb86ba3eec1d690869f770eac1af802106ba006484283bb011a3a82748c0191d220a247084f958d7e519a748ce9127c63a441af836106c612a41d6909521323c44850858f0cb24b9cafd4e9186ba0d7c1b19089090a42124f6c9e5257927a69ec945e93cb11cc4a6828b06ba0d8c4f489ed090a27947878f9d00765e34a9687d70fba22243fe956f08a127964f489e513db0d741af8361212a42147cf8f110086163cadd928b2a5927a61ae835f06c6422484c89e5875a4f8a11ec23d011527060d38772935f05fc09749ab8b1e58d24d4c6bf056d269e40196f093075cec46a442388460d741af965d08460eacb8080210ac615ac00c8982931700ec04d93ba9307551c04544b98b1e5692211c42306ba0d84bb74423b16200ac1ae801906c6108c25c8983134e262c0978478931727a433c898b06c20d8c3a189ed0a3e60ac9c3870d1381269e4c184b92e0215d42b1835d06c662a423c850f0d4e59e495b4983a1ca12e619384b913d2260c1ae83630a22) (ReplayFast.packedGroup 6 0x73cb97820f1246088400f8017011627440e881cf079a0f2c80890211ffe3fd4813901d123e55e2491c221039e3bfa48fc85710c2471440094c304924bda111c221039e4022110c91f061a247c110832312f908861108241044224ec48f82230bd21e4432a869f2d2d088e4ab8979123e08841218321124621240e881cf1f26594c49f877d107a102419885770aca15cc2b6896d12a6149c357870d04464eaa110c91f06460c8418a830d132a10240f189b7057e0bbc4be88991c4e073c0e8965312ae1df419f884912ee1aa415e813104421abc4b54221907a102419889c5132e5be40a48221275525de3be89eb12ed389e1028e2693d71024311948b12a526de501894e932b102410f891f062a0914190832303c615942b689c90bda24e450189b7136626f49bd89849277265448f85650ada24ec4f585f11f26280e0e881cf05c226a249dc01f002e090c045491f8812087c7c783451f3e247c49d82450f2e0bc4b178f349277247c7c783452cf20bc2440c3831101247e7c7834512ae3e3c1a2893b057e10244a3833d10a21f4c48f820310a92806187812e9277090c4bb8f8f057e0d144a3833d109e238c2048f150b7617344ae83ab1f1e0afc1a28f9f05e21afc12180dd039e24ec7da8a011f4a5d1cbaf803d06d621843e58c53040a41aa500c41b122e2804bcb860d14053ed6102918e9f4b0dc44fc4f9f9ece3e3a7ccc4f327493e3e7c78f938812078c4a74f8f83a2073c4d48f731f17090c44c89c89ee7073c00b801f010e5cca73ecff91cf93d9e1a282e69ea315dc014828f052227fa7a2c51b26593cf6b2982ee86d300f41b449c1834a270279ac1d1039e61724fec56113f93c9e0de834093230b4c4c84f158c460d4a781c7952ffd3bee38a911a9deb06f4bf44eef81824d9a748c4a5026d39563c9864e92f705644bd4e49808662823ecc5832fed09660e087d882b704e412c408182b602026efc7892f15366e319984e904f04144134a058032087c20492da93ff5b7424049fd8ad25a823f5c4ed0fd527ee021870293eb00eca6649f3842248324f8cff504063a4a4f7c0cf10111d2e0de87cd0fa22064427865d0e960d024f6c6bd2f2d27ae0e793ee93cf4cdc92c822893c7139c47249e18076277e13b949e9387261c27989d4937f214419e49238efa580c9b689228447088c460422184421eba4a3d71312ad24ee0e788e89273090c2b2856d2cf217b2499c03d298924c61ed8808924b172c32644118d321bfa204c411128e102411a89248813102420889470466266a204c409037e10444a389fb0f1224cc9cf933712622672499c237134124c642788e310a222143e984e10c42521cbd497a52736491c9d8864d083601bc1c085bb07ae277a204c4110812267a208c947046e1042474d7771dfd1046204894713f624c4499841113e228044e18939046627b44ea4411846a15cc4fd8025080227ec11988e9127627cc4ec80c1273e1e249c189d3082245a2474c78513c224b4474860d13ba0c9c1888987137e052448448e9839e409c10088e893c3073c9cf9337109e238c4e99027040a19224e9c40f08363d3a499c9310812251c4fd89e713c627ac3c28235126606fc11989cd2c06214442787d311c64d3a4e4c9c9039e5e144e8c1cf2f0127260e785bb041e5e124c6c0c128c124c64a38233126124d61b883ce9263270c204894713f624c449d89f3140227643c480c1273e580c270885108561f4c1b8936713c124c64e989c30812251c4fd898d127224d44968923273e1884270932f085617341b88930931b270c4e98409128e27ec0e789ef13a2261c4ea80c10c4220e43c293d513924d3497c9599116e16ec3e8898c93df270c204894713f6007c2b281cf0ada005c4f689f1273e13842158371011617bc9f749ed8f0e580c42788e310a21f4c0de934e91d306fc10182050c92239c47487d310a6491c8d389d093a7251c4fd80250ae6274c20289ec93a7142421583711329270e11a894693335c24992935e932b007c2b281cf0ada005c2f7808d27dd1c260de87870e1124f60de96d0881324f40e789470eb208c40cd95f50811263e16985cb0f4d2636b949246927b193c204c94712c208dc20449379e063952414cefb0406395a204c233046a102226bc1a9046110c6a3182f0881327ec9a98573004a100426b893b13e627644ca80c1037a02ac07293830f9a1d2c3be887d140a10c420483dd13f9135e2b980250802135c2048829126a24f4491892d0c4218349bf4829905226344cc89870c1a24ae0de97a4905302ac0db88290c420304a4392a713b920a64fa8d0913a1135e41483111256135c05581b7131e27d44f7956513a124ae49a893d126e4d444914829938624d449b8923125a24ac27588292dee4cf24e1c4d7015606dc4c789ef13a2270c27587872e35263e31080c1290e03944e993cf0f99135e4c6898f130e188406083dd037a3cf499e44098f1e13fc38a840909ae11a43a249fb81b218ecbd649f98052007c012801712c921fe1ee887e93ef1884b8649ed8a36109a4e7c4ed0ae120be278939e82c3058441749c78c6a08c24ddc78328c126be06c82309323172c4b445758aea1bfc35f82e692ff0064bca928c92f7097c18249758c765a924b8c0190d321d7cbe0927492d3070431087a692bf00643c885e925ad))))) (q (q (q (ReplayFast.packedGroup 6 0x566c8729113225b129cc3d40278d5e1dfc013511b8d321d1288cc32306422dea88bcb7f0a562bea71fce3f04ee36ca680cd011c892d56b658b54a227513c671511198f61394641510d97ca13945ee4d0184ee36d2669cd0115f12dee5bf852b0a5a2dcc66e8cd309da2dd25b9ccd916f613945b94cd989ce13cc66c50e596fe14ac29690e3988a312286fcb7f0a5614b4ae050d984fe38fa85bd0b71ada09dc6a950b784fe09d46e0454f8a9e1202850c7bd1399426602980550d59424e07a8da6895f015425750898cb2196c6f4907fab4e369a5bfce31083635025b8cb7f16e141f628c8699258141e6264987489ff13fc991507585a6172c4cc507184fe5afa830c4ef122d1a7634e86930af1411eaec941a95cf2c1457385e9205f2c242538b02895f121407b84af112e218c44495028f5309cc97594ac86df162c20a872d0f520dba360c6c102761272622cc45188e13a46265017968e13b46264331909e238c3bc862326f65234198864ca02713bc9cf4f0d9e6209dc7864f9b84fe3e6a802c7150a0d400635e86fc9f3f34943fb87f910061e8cac082991f3d3fe638584ed117d3fdebe587552bc53f3628696849f871e4c9a24fb98f0a19327dac2751f5935d62768d749f4b1e4ca3a49b58336476a3e1c4f113691b4622a849c8663182431181bf0bb602fc3c285230662214442488b90fa62064be1853d01ce039494182290e5200c41df820b0132167c46086d10f853e7ea5c85d69287022c4a14f9380d2575a7c7c5e70bc215e27c5c0ab24813e263bc867f059e1cc49d1935e9f0713bc93f4f7d8386146c7b9c9ad03013d560e181808aeb17a42ba4f0583c24abc2d6811c9e03035c0164e2788aa50c428196889407280ca344d7582964c24b13962894075e5c34c927b24e527aeaec843f2fc527760a581bb098127660df93008d83126ca0d86c104cd23d62c6827d041e23d4aa249d58002002408f430386060ca2015c4e90c4200aa4e8c7790c1a50aa435c4fb0a920664a1845db89de621a2ecc86b2de115362ed854d0bb12736019807c939316bc8ad49c5859a4bf200cc0193085270e00c9822937b0064c0f49b9803260324dbc019302926ce00c980682bf00640af49b180324c424d6c01927bd269600c97c093470064bca499780325f424cac0192719261e00c979a930b0064bf3497d803259ea4bbc019288925be00c95de92db0064a3c496b803251924b3c0192899259600c943692a700647aa494b80324ffa4a3c01923b924ee00c92cc9273006493b492d80324942494c01923a9249e00c91ba924700648dc4919803246f2016c019005915e600c8578902713a4310860d0ef21c2c015890f0e5d1f6e35f96188ce356e455d44c58ce2131423042f58e5a1852111c91d0e5a1f1c3e588db11b2088634585591231031e04c8992818b11a424d408b8116031414c80c705223d9a063c0c50532022c1a282ef018a0a6404580c706423d9a063c08b0442074401481cf002e031c11182f530ae3df217ac6cd05e910c6aa1955d24090bd601481cf002e277c01d98571dcd088e11081cf2051031e062808b0442088c191830d018e1b34045834512ae254c4be893f26da212441e816128bd088e14c8f6682c300fc4ef40c7925a07440e790051e0e5d4481a40c59246022c11081d1039e088c062900302c2031c7c341618442073c782803b03a2400c3668029002e04bc0bf89df206a11d480c87db05e903160e781d10116088449182230052005c0628ef902c23b9c097832702fe3c042188f070e5a09dc4d644318442073c780808b0dea11d4bae841505eb10ac4fc41618442073c0e88ef91246022c11180c784ea252a062c923011608841118f671e6a07441a289271252031401d80c702ca577428d846f02c209d4c1a89f882c3073c7bd95c71efd031e0e781d12ca615dc014869906520bcc0b0846105ea3df47bd8f83298603fc33080c710250bd601d81d1039e09d4c1a8fef2a621e840b58ffd08de4002062c08b12521bd433c8f671e6a04c41a28029002e0454097847308da11d4218816503a6022c1a28947057e24e420d80c5067a10ac4e640c581160afc11081cf109a214441582811fea102419881cf0132571ca9894c51aea404c12682f50f820d6c0628194927308840e78ff72b8e405a494c08b1ece3cd40d08345057e088420481d10052073c00b8957125a24a4097843102ca0c9c0bf894712e625f419e88491032374c4b389390e5a09dc8004939925a24a4014801f004a073c00b8ffb205e4b4c01d95c7083625bc80d896507d211ac26c492d83a2073c13f8275200924a60e881cf1f11249e491808b0442252c111c26d14060a3c148892d0446249a491c08b124609b414782911251249e0e881cf1df23b9c4938f06925b07440e790031f0e40d4493c0f5124e22ea494c22103a2073c8138eff1ffe3e0481492f701ea249e32d95689247232c045491f84ea3dea045cf731f1607440e789a90116253a111c5890076268c97b832306420c5418687ff0ff626f44c289b313621f24469936d109220f49d5822301ba090c629860d1371088e204821f12520914055863f23f1022e11081cf2012022c16182c7044608fc4d28323064227744e4823f130e102412189d90c4616ec49c89c32b322752111c927062a24b2045c0dd0446) (q (ReplayFast.packedGroup 6 0x246e11e8d8f1bfa360448d8e431ac609ec01f82010a5e14b42c497250fee200cb78829b1b6a39bc71c80f723c605ac6a249a7934e1fda48dc23d1b02363c6fe81210ed206b415d8b71080e080448d8e4504fa16344d58cbb1bd51dc6236847521d21dc2586c69f0df9246e23a90e90ec50e0e87481210ed206b415d8b71080e1dc46ee83831b511dc629783ad1aee369c6f4829b04de1214614476396e2101c6f583831b6912362c7827b13550e0e2c7826f13550dbe54282cd15a508f62d6848d0bde363c1b7823d070637e211ec12109c206b429787690a5a017c9589373057208f47378047008a11e21b7c48d259e1da409094691b1e2dc40cf81a7123657e458b836f1bf112362c88e0686df0e0c0908dcd308a2a12090c12103c21ab409087630ee21d6c2468f0503c20474297853125ba0dbc5b883710b221bd496383d1046e4dca4a8c045025d12360908b710a5e14c496e836f06e212341e8454f8ec6069c1a296a6891b13845b8836f06e20484b42854f0ad24b1411a937286df04843ad852b0a5e1da42468d8906de1be48ba811507c235121b7c1211b12123472389510a5614b4586836f187e0e0e68e83b51c390dbe0908d89091a391c1c1836f1c790e0e1c1836f8a6214b409082a5091a46bc2b785ad2b06006c2028ce708d60dba1c1c48d19ce11ac0908d89161a14ac297852d1a0238fc1c183b5090a32d42728cb69c7b34b413b8d129c0f13842b085930a9d36260f08e3d023912364a8812109c212347148f7d02422dc42708379259e1bd423d8445096e56a4586c4e10ec61d6c3a2448d961a04840f084e10eb614ac29787690b76123437c847b22ea362422295a71c8a34846da868b096e5294a714b0d92a204840f08b7109c21d8c3ad852b0a5a2c3408e847b1c0e111425b8745187d381e2708b7102422c347038e28961b2c347bec4811c7b164437a92ce961b0dec58b49518242073c5b88e3d0e4a4464586911b06f60de49678e29225a362402f89511efa246c703c3b31c39362639284e1033e069c7038d88a25b38f488c8b0d02422dc4392911b06f24b3c714812b1c8e381c48d511b8242446c270852b0a5a56ac240511b83c21dc43b1875b1e0a047435285f0a23314bc298812125ba2dc43ad87690d3e1be4170930f19e20a3c70e8e3d0d3e04843ad87690df20b84987911909c2067c39281a7076a362288ccd2d0e5a34aa71ec4e10ec61d6c14887451c79424e2d685ee9c7b0a3c270829109022dc41bd968502422c5c70e8af31c630ed468e4e0787660edc6904e01ab6e10126fdc52b0a5e45d470e4d8f8a5e14c4c1048cd9bce0ec468e41219c3a233471481210dea2c346c6c52b0a5e45d2466cb0d119a38741d983bf1a3a57246fc48cd82422334586811509c214ac297819f034e38748ba86991b13060448d48cd961a04846af8475119a54046c283bd077243946904d85aa0214bc2988deb1bba0efc6868d16919b0484246820516e2101cb878121161a23343668d5f08ea1234102852b0a5e2f3c6f548cd8b76357c23a83e1091a2dc42038955119a217cafb8d389ad71bd46ff4d3b9a9a080c6874cf186e20f425b3c48524252c369a68b70923714ac296895b16ce139c2728b6e91df00eca4e468389c256fa2acce6f08ed12de296852f216e39bc86c8d6086df387470b8e07090a12dc5864121a1262dc4270836f02421564701412186de04843ad876309c21d148498b710b1a339c1b8859b1aae3804235872d1bf637f432c891b0d0623bc4698d8f2a8634ea673d61d16e11a2e2c682772e790dbe65d8ce719e20d5c27084770a9e1114ad386570d1616946c28d771ae2010c13b836e8d1716345b884071ad6590c6f78da704ee1a2c47687f50bf636326b5c58d10ae21743fa88db0d1609dc6df85fb1b1133c665d835716e2101c2708d871ca237c42d292672c86215c2a7865719e1339e0908d6b19ce35b26b5c1210e5a35ac673ccbb06ae2dc420384e10a9e195c67392670e5a361c6f885a52c86215c678c7f50bf63682673c4e11976153c32b8477088a14ac2978e511bde390c6df8043075a09dc940828f2b7132ee718875b0ec613843a28cbb1c6d2c36297852d161932ee3968e1d070714bc58a8b7106e22bcc2958531094a0e0c673491b8a5e246c25584a71975246e295852f19e212a466245598b3610aa090c1210b1216347284121822a156448d95a7216e569c6e080f5007e077c3ff87df024205ac6a5491b822a446a46cc44508f5156608a8b7109c25a1413f803f21262dc42038e310e5a38f448d868d0ab21b342f9863f0c1e526446c4e3d84fe00fca4d4dbf8a5e14b46df8e6f1c79424e8498d7c9357590c9ca89aaa12738a42c1909316e20dc4714820522321d6c295852f0ed21be45e78e44a2332dc41b8875b0a5614bc3b491190df245d46a2511b89c211ea88cce29040a0f840b5803b04fe077488bc7ff0fbe0012849ce290b06138410291171be234e41f0816b022a09fc23f91e32b4e424a88bce290b062dc420395a4a22703d46e050e5ab9237f286fc1e12b9534d601f974096ff36cc2428da896f7352c13b8d3496e32dc4193852d16fe334c88b4b7196e213843b1875b22362dea5b8d11716fe14ac29690e516f60c745aa8cc3222e446486f912d16e1439688b911916fe14b418d83272222) (ReplayFast.packedGroup 6 0x19642318e1688ff163401a84b7001e0484711868911e61f7c3de847f0daa21d400781210a5614c44ea8ab1156e2ae470580788dab003ca648d5e823b12dc3ad8769023a1be232fc0352429162e6e684b71b1a14ac576800f0242245c55682e515a512de1d583bf076a38a46c78df8889b003c9f143e38242118c71143e1806a080ca38411d801e38a408e8d1d29c50db61d593e2847b162c6c441efa6de08dc96341a7801e345c9408d2c81fb14bc2968d131cde347a007cc291a0e339c007826d0242388c238876302fe14841b680fd1a5a345c6a5858d0086372207ecd0719ce003c13681211c4611c43b1817f0a42069c11e80fd18aa36a46ee866f1a5635e207ecd0719ce003c13681211c4611c43b1817f0a4204541b681a70eb61da471486f907c21ab41a282eb053256044018d3913f63512007cce71a0e1fbc1b681a7047a09b40908e23001e36cc25b90d91a3e05fc2908471076a37a46a183e10cde34ac6bf400f99ce341c0908e23001e23341da84710899003e6838ce7001e1fbc07e81ef0242388c1f1817f185111361b68d2d04fe343a0f7c36d0242388c71481ef1a5a345c13f84711a1d0f8e0078ce716ce1fbc68380fd034e08f413681211c4630a429084711b4e19bc6bb40fd86da0d9423e83ad16ce09b40908e23022a05fc29083e3075a1214021945110ae222432c845101fa113442e889b090a14ac2978b0f14de3d4c36a8e4a87c70db40d3823d1b8234b46c381ef0cde38a2007cce71a0e218c42b800f1b06010c2c794e6801f21a444d888f10da1f84673848506ae341c1b681210a5614bc29890b71a9a35b469680f70066046c02a83b5001e11442278b0f16063d4c1f1865f0f0227726a6c1a704da09fc2c68d0f1b0a35bc6a64d85806a21b44008d809b0721b4400836d034e08f413681211c4604540bf852108e237c468b8da70b1a00d469c83e10cde35dc6c0c20303b51d8e1d587631c52363c68c83bb1bb9358e01a82032b9d352e6888d1918aa38a436b89549a8b380c6a58c5507c1339e11e8db519ce358c0908e2302fe341c69081a704da14842388d451bd60f8462a866f1bfa36044668d2b8406545a683c23d04da04847118c2902fe01147088dae9853357c1b68c2899cf0db413f8e44985309fc71b476387560ee46c2436d985238a46738b7b06da0eac6c283b9077a34821b6cc29047a1d8c714811d19ce08142c18d8306da341c6a294bf24c621621b6c2050b0636946df8d2b1c1e549c1b680ab28d9369620c970e9b07345c69c8def2c223476905885899cf30a408e8e29040a0484711846519ce34745bd8d391bd237ac6d2855d2b8637bc6ee96111b062d9a6d2cce7047a2dec6d381211c4630a47148d1d023a08142c185570ec600fc3a1826d23fe1b346d0d58b0bad34760908e23075611bc6c24ce7985238a41b28ce7075654041dc90e499cf30a408e8e29196f0814a8b4c299ad6069a5c0c3b92a2d2dee0908b8096e311cc68749ab8776545a42cc03500a6080c03e47ef8242388c222846508ce12da0d3c1a71b991d8e0908e091c451a0e1da8382847b09d411e455987660e0a2a7ca1f1436129c511423d847a357a290c011281d11fe09084711c4508f60908e2308e6091c0d3826d04ee376c5bd81211c4611cc2388df10b1e05fc295852d047a147c3928e510832241c42d88d30f32368211ec1211c4605fc12385190a9d069e61481b1047a11fc0d3804504da3844090817f1c45069e0d3827d041a34b223fc26f04fa37020d3c1a7185108f613d827d1ad9069e0d881a7036208f413e81211c4611c46f8951707560eb46c78e02847b06c408a83e104fa352a0d8c12108e6388a0d3c27d1c89067e96f81fc824308f40908b71036206b43ad852b0a5e067c0d3876908fe339c1b8870122ea374223fc1210ed206b411e847f023a078415d8e29040a155c5b884070a42357c68e847521d21d8c36e8559157609bc6d3804310b1156623f852b0a5a1a8cad5452182421da40d6823d08fe04740f082bb1c5208142c191e104f652d43ff80f10fbe14843f7866b196d11fe11e8e290b062dc420384e11bf61a0c1078559022a09eca5d847f135641fa2acc6831bf61384297852d1abe369413e826f0ab237026d2c23d1c521a0c1078dfb0ed204843ad86fb0b062dc4203852b0a5a26ac6f886d9157604ac53b8b1b09ce2c82341cdfb047a38a42c1812116e2101c6e18ddb2c86217446d86831b4a09dc32d91d70d1137ee5b88371047a1da4090875b0df637ea43cc7e110f1362613c92e49a3b08f4090875b0ed21c025a2d01709e613945a24d01903a4f0a65dc27d2541010665d8041006e343a65dcd550066345a65bd5d301e21fbc1458266996b0a6c9e14c558a5e14c43b8423d96e24d3411e491b9112340a3b8c5ab07510e0e2428b67278a52b211ec1211b9a04843b481ad047a0aec3ad891b196a0e0c62a8cb70dfa1a7c3b84cb79b1a246a62ac23d123604843b481ad057632eca348cb7063a315265dc52b0a5a30fe5758aed09ca2bca1c1ccb5123604843b481ad047a0aec6c7875b0a5614b46bc8201196e1bf434f838321d236a41379469187d32de295852f179d0e0e0908769035a0aec3ad86fd0d3e11b423a8382996b1da4090852f0a56246c0cf917528d213840d3852d0302205a614c27b1abd))) (q (ReplayFast.packedGroup 6 0x565c6bc846b034a270402f801d0036534c2038047084e1014a35815709aa1484449875b140609b43ca921104d617cc36680dd04a20d5c4fa855b1b5236be04c81b09b5340ec4f0906e8ab73d6c7ab8f610ab63c2a4facf5f21e6409c836820113e9156e2fd855a84a337dc8aa8f471be6454c80e905f212e436c04c82509b4f13546cb4d218486363a268c593079a27046bc805d003a007cacb94d309a216a4690845f0d72265c213847b07de11824e0c6512d2913466bc805d003a565c1e694d30b26270432985f30bde117c2b4847b08c2134421349c19b1e03b44e04d978c0210124e0c1a51af2017402d95971aaa270423d4d8f879a023a4e0c9c10241363607a98369383134c4e04d898dea0a446cb4d8789aa10126c2d07d0da9360ebbd83409a870b1c0f18d42930726e426e49458b0a1cb44c182f488ff17e41ac85850cb211fa476c335128a14ba2adc6590ab5183e91793411cdd156e2c2872d0ab61fd446988ed0c1e481431f961e8cc700e433195889aff03dcc1b4d7d82be0fc40524d79808e0f340464d779fc609fc13a90ba9ae335c413d826f1f4535c67d6827520f535be77f82011e4935b627984e516d13586085802c9abf1bf435c82669aaf164c1e69813008e35026aad7df08be34826a9c5550cf6174a6a6c0a30805352ebb8965c9a8b5c7ca1649238a0a248a4b5c96b01dd350e10a9779234d3506c0497a29a7726cc3744d3987ea1c74c0784429a5b1154b4e4d218b260f342f840af808a14c41478d07005a059404980ae9a3f163cb214d1d940a08c265ac2731969346603380630365345e13a92a08ceb044433a957c9a27015410983b713993446a2e813908c11fb62c787ec9a1f09e4aff4d07808a155a673c91902525772672c0c10c424f52667c27f27c5315e20083ff0c02136a62ac1b3135a155a614c6bd0e012e1e36481412c3261b4016896b02ba06ca5bfc58903b12dee06081bf0fa2238ca058fb8801f003c7c94b73801e4fea4e4c00f1391280e0078a0292ff003c4bf4b71801e5f6a5b3c00f18ad2c0e00798329083003c420494b801e53a2336c00f0cd9199600786649273003cbd94929801e5faa466c00f2a9d224e00795e89123003c9464869801e4f1a085c00f02151fbe007894a8fc3003c9fe47d7801e4f6a3b9c00f25711c4e00787128ed3003c9574763801e48023adc00f24e51b5600789388d5b003c8ef459b801e48922c5c00f1251155e00791d88a63003c8e8452f801e1dca0d9c00f036514b60dc93e925a90486007866d2b8903f64cb86fc80832e1c5b9400f9c3a04840208e290d5a03f41dc80fd001e0814a8e4041808214c4acb8df88a57218c42b9578889b017c9b743e383c6048a090c0fd075a113407ecde71c3a03f41f18e1681fb03f46f38e370cb204847118d41008256f46fc848508e2357c07b80390a5a114225bc3b30dae15fc2428391199d11fe3fa91f4847b532c6c841b1a5ee00eca6541a78ad215842f740fd96f6379a020c1211c4606c4020847f1a2d01060d88d21008204847118365047a34b436d81a708ce03f211ec043036208f400781211c46119468f945110c21f84a968b7088ff11bc0d88d21047a155c69641a7836234b411e8d1f0cb2069a11ec3ab0362010415f875b0a5614bc3b48d2122ea08f438041b18362387425b8e3700824264a3941b19c3a048471184650082083401a800f096e06c4237951d001e37a423f8d550f761f74a96447fb072546467240418082387218bc7f9023b1e8ca8740418082047211ec3ab062d069e68b8043034d0476007811d0cf211fc2ab93e31a2d03f633c847f0aae345c687847d088a08f407e4557801e0484711847108c6343c68f803f0cb203dc2968451090a3464688859b1c52155c36b90df242914b607b800f2af6224a23fc75b0a5614bc3b483ab22ea1be418bcd8f1c62346208ec1211c4634b42378d17089a0eb43b140419b9a01042c581211c4604742378e36823b12dc08e831708fe0a440078df11ada11f42c792bf2b4e444a23fc00f05261b5218bc00f0a5614bc33841ad8296392a020cdcd0b160474007852b0a5e19c46e6858b051e0104295811d0a5e19e423e83752eae06b410882031c5211fc6be41ad823a21a4020867908fa0dc40d6800f0422080c71487ef0b360c5c07b91b50fae2224228848516fe0a946bc43179aa60a9469d41ad862e00d41778247001e06b429787690a620a6415e927925ba35846ab8319890a224218bc1211c4614ac29683170632147a020c4b70082003c1f0c58d07c1010646681211c46119c2318041023a12dc0078b0327c63552581d279053227ee1a282ee919b0484711852f08c6569c2988d7125ba0f4243ac5610bd921a608e84b7001e0484711852f0a5a154432b865b0cb221a443a83e10fde118423180f1257e42223f7c869006a19e46d98d7f2ba211f4152837508fe38a4108920288ff16b42f687b104760bba08ec4b7001e1d6c3b4811d05c21fbc33c847f0df2154432b865b0cb217841f088cd050636ca466c52f0a5a569c2308dc71ae121d6297852d2a2521a60908e2308ce0a146d947ef823a1fbc37a8e368fdf1d6c3b494f688ff1b3400780352939047636684b7001e047437a85e9006a11fc3f7844d211252723f7c00f0dab4f8c6f8447f8b7638dc0908e2308fe) (q (ReplayFast.packedGroup 6 0x49de1c58f54a4e7120423e8177098e147a6eec7731bb9498e6698afaa4a31e0cb8d524189d6139c655522597e213ac59a521189ea2cd25cfcba5173e2e9c5d68b91313a2eaa901d203059a0b445705203a4062aea906c0472ff5425609d9094a40f625c28f520385a62aaa900c335036547fe37c829130cd47d634c97bea3db298454a8a832aca2a328f0c03528dd477e3ae876f0ca947763ab958ea3b300b48ebc531021611f28eac2bb30f20af28e8c2ab05dd46f649382eea3770a2c8ff51b986e25e1a8d7c405099610aa8d6c0a302be10128cbd73105e145ce1778f171cc945c632c80f7307945be1b89510a2db0e6c01651618c021c8a8add1751f9217c28acc223053a355a8abc3370af23824434968ca293311c6768c2ea28f080c77f5139ac8e2b72899c20d1da92f4e5dd93b717a50f8e1ee83e2973b2ea45ce8b91175a3a445d3513194fa2a0c896c2cf1525446e6558cb116c613cc635ccab273e31aa262c4c508f92c3e2d486ca960b2b1c5828aa1026e2c3a88cc6bd028501665808acf00b22b0a889caf315a629acab28aeaa1cb31ac9db8caaa1bf12ac57050d984f609f47ee50bb87760ed4ad050b79aee275c1dd8e7aa16b382415c4253951e094c54550a79c120af2852c6030af1428e1f58602a1335d5c84ac4590939116e22d851e8e371c7c38d8f8ea113224c9214deb8b5a34646f5507f8efe1b9a82fc7810eee33ea70ec3050e36387280bc5910cca1a9a7f1caa127922c127e8c6650cda11f27e7c7670eb21bf27e4c5ab2fbd38a619a852f0b37166c7144fc78ed606ac2504fb38c0626ca093c12700593e868c28ed5077644a27c9c71b06093df675783bb21953c5e3af8f169edb13ccb734f65957e2b6454d8e9115ad3c5e3018e089e23042426847218e42585a785c62b13865a5a6fbc01b1bed3c168f9883e9de30fb44044d459a8a2c1a007c00f074d3b6e68c81f68e831cec3a04ec99c1214ba732c2bb057a394614182f08d3b4b44c33869d05cd37ee6fd8fb29c9f3b6c89b83bd2335392e22e802c9c8b1e2c4944e4385c20aac3ce81c9036538fe3b481fc9c7b0ab42974e39839a0bbc15581b28d8348643604e37a70e147a718c113005938a638d85789c474f343628578968313cc5a04e1d8e3e15e270bc3391392497a3a0c7410a5d383e79486d71e590e964e483a49c131b1c36185789c0f1ac45624e05843e102431c86351c07270c9684dfd8c0214ba6fdc275210537e637686f30a5d1ea632d87a89bef008c0a14df584ee3c4a6f9c869235d37c633987229bdf16d4c484deb83fa26b449381b29bd31d7c3aa86fa9bcf09eca5a4ddd828606ca6edc0f72fb1374608284d09b9f265c36a4dcd854a53ba6e4c9ad0365371e082802c9b87160c2c48f749b834a8c6294dbf834606a408945ebab66099409c85ea9b7b1e2c6dbc92d0e8936d64dc8d969b6711a424e4823904651f26d5d87f157536a605181b29b3f057c26d4d8f85e648ba6c3c0390fbe1f249834d7fa9aa0a5a2f5c40b057616a42f54d798b1a00fc7324d5582d61624ace4d519f5a352623a90f49a6753044fa4d2fa40e0bd2690c27d0e5a064a681c03b1d9227d2501c919093927d601d985493171964a53491b8d7a59d223fc9c301f911468c382772155094e2528a84844735e402f801d00360134a698407079a164c111846f08c611c4280851b083e11fc0b182f32b2e0bfc690845104a6246c8ac8a03228d246e7e2858901ee00fc0ef87f7103a023caa38599123645246e79094923716241ad85f9131650ec7884253a2ae094c7e3445185e60d5c2288fd304a645b48cb8f65216a163407a898a84a700fc2c481df0fee1ff43fd881d11b6234c48d916f04a6428a48dc58923fa18fc2f986cd22fe5284854445188a23f5448d835705e6280c7d18fdd1f0217e42c4865b01fe1694aad491b9f9e3f447788fa125ee53cc681445181ee00fc48d89f5090a45a42c481df0fee222468184510cb2429a4fac2f3214a45cc6e781e91175246e01f80f706ae0bcc48d89f50b12077c4c587f71eda3c5c40e8dce923700fc07b8357140616240ef898b0fee246c7894d2185fe430a501cf5f06b6280c8b08fc90b1a03dc4c54a0381360d6c2428fdb232600ec07b8659307527d67f0919d1ed645c48ca80f706b2163413f898a88ff11fc6bc83cd0ee603b404744d5a30e3f548bb8f591afe4612268c86904cd11feacb8d7900ba088c6aa94d3083e1434238846308de101c1e6859306660ce46bd84d1048a18fc7198df51c5a384c70285a508fd134670d8335066e0074aa3856904d645d4128c6cd1c6636ac0b08d5a844735e400f801b2b2e0f340238d8f01da09443b9876b0eba4c8c11196ef1c35088e6c7824309a235e43668d8f01da09443b98335066e03742c983cd003a534c20385ef0ad209ac26a855b04da0a3c1118d2f1a6605846a442238446393c6d78d9e844700ec2c689df1aa236f41118db68ab71d743b586fc89ab363c0768d7904a21dcc19b833309a21d743b582e70df913466bc8d8f01da09443b98335066611d434f869903020ca2128cd790b260f344e0801f0036534c0d2825109a21ab434884d5084e18044c244d58bde159c6c3842689a306942f897dd0be616a42138d87112109462c983cd1a4217bc2d485990ad2159c2f98d8f09a2) (ReplayFast.packedGroup 6 0x602431992e8aab71204aad847cab73120423e95b7a4e6147c22a8ddcab570804b8755a98d7e4a0aad3c9b909b53d467a88d6108f9569634f8480a84f0cdc5a79426ab371d9c78b52ed8aba4bb2165cabb059629f2acac2692d22252a064c0c926d1563e6f793732ece4a242974b4f82122d3aac6c497079d56264dc852eab0b073c1558c54a103442413b9080aaf71e4caca557985e20b9c3c986f98d7e1be2a36d46d151d55be53f82c11505559e0ab9566aad30bfc0bb8328aabb3f444ff546daaba29825e4c6f5098a27fca36875a978f2f245e355678a0a3d527d8cfb104ea4202aaeca7d15021f9454a4da18b063682a81d503155d480615e815d2b654396a6090e499bf11f4240982f098656da656d6c30cd604360868109240209925f1cabb17c62e8c2e58c4097c7173cbd74be1995a337c5f085c917c5556e2638460aa9f37f42014ac985862b22aa2d29f2f9d54c6af08328aa4f0b341618abeaa4717fc300875b11f1544e107970ea8e31bfc7e79470aa070b3456a4dfd8bfe37f2a80c5ff0c6e380aa7bd63912a15236b52948ca9e7365caed8928a9d717ec6e054e9a7be620aa73c9550b06562a725d1271c96459aa71d20d044532e64a98cb8a9c30dbc5564d0d9a1a538431b89eea263480c89854cd9c8a0b9a71fc9291c7d53069a68caaa97f1a5c36a54bd820a5bf25c3cb8703a2594aa5dc80f05cd1f860bc87e0a9734b443c986ff19aa24a417342cb85962aa2a5bc2ef2ca1527e48b8a82a007484454a4ef99dda277c77c4eed80863bb277ccef9306a400a5e4c5cf179232825e3cbc9178d526e3a793a8a9333f1c7114ec9866e3b22725c40d1eb913760af84dd014a392aa46c8af0a5d521eb52840107fe1c746fc547fad4a222c297498995222624592547d8ace157c2f75479ac162c5c4ca47498e9227faa3bd34d15f551d636386c91c120fac1d4547187966022a37ca752c962b7aa36c5612d293fa67f491a502c24302a32d2a11e8345148488f4113bd3bb601d803f1dd9514e84789df228533563af87550df12dde66a8b76990311043b387610cee25da0f4c1e91a1d2de66408b7890eb15a443a5451a542448aa27c4c50eb53d969db8f64a89b160cace544588162ce659c8a86a8775d248914caf92ee1102656cbcb195e172c65654379ada2a125e4c5cd0b922f225bccb770b962de2a15d2890ed14ace00a92b299c7120423e84fb08c1320666a85cb19c632046ba8cd699ab338463f8d7519a9470e3b382bca26b4f8c89a4f97a07a09d47cb4c7991e2470ca6f47e198f205cc3f04d538afe354a476c79111d9197e108865ea8330ed4a8c49dd89ce2772211c1b908454ffe20c93fe87230ecc1c8531f87964c7a788c1ab1e2150562c4879899b313c466c49d189d22742980c03d2b8d27f62b789fca0bf19cc9804d578efe417a696c71d1a5934e63198d388447355c1114d998cd6366227fc78f09fd503e1e5981a8e3304ecb5e40818e3202023b4c1e10ed150362da852e891313b424442f9806e0be24aec95d2ddd108e2928422a7ff17ecc4f43918afe0e4298ec77f26394ff6b4f941a8e6f1ddc39b53fb84265fb29c6c6c92c31259eb3f89669a6b167c69a4c7992a2040c3f04a47abe6175228bc5172cca338c3bd8cda8a2f5ae457d938d18f2145c52353f9a3e607d4b38529580264a5292dd25b23094fae9ed856f13fd2f064a18bc0a7d311f4240850508c14f7e86c947ea35f46bc21253db884a10149eac50108554f3e14b8328a79b203c94153cb95ba2adc1668a8ea78f59943bd8ca4a78b0ae4b3f8926a27344e454753bb8e420ca285ad0b5039e0ad29d5c3fd07fe159c00d924ca7470b4c552539585a62c229c6d43d19d94e16a8b90ca932b59fc4ca4c2b95b62b2c56e8a9b313a2b5a600cc01185630cc61a989d18614dfe188922f31554d9e1da90c692e743cc865841521dd25764bc89730956257202cc05915fd2b1e55b82c1158d2df655682c115812d3e08681b296732b541638ac2966b432c1d690da87c72dd45a78b3516fa2ce41f18b82960b2c1457650df8eee19fc37050a5937219da266c4cd0a3d312e6248c4b189e4f2c6024e919232127a5e0c93b21492ece86f8ad297272f045df8bb31d222e4a262c4c5090100863bd80210a793d962998f64a69b2b942528af6a65b24ec297531f889a5854c0d4e239c4614ba988c9a30eb54c1e0518602a6030c0413252ff81460ffa975cd1924994b9e2f28578a5cb616424052df86020a0c4a552db859a0b4c55d52d7abb239fa6e4c1c301d6020c0428dc8a05b5d4c108902ca5ab1e0c19f4fb38ebe3eca969c4fb07f92e1e19b8b868d3b18ac316869c9a2b35ec1008d14a59b4a8486a52c591ae217cafb52bf85120a2c23e4d159af6080c68a52bda4d63aaa84ad0952cc200b41f98578a57343ec1088eb0a56f533c0ef4e85841a080474252b183c207e43b4cd7b0ed14abeaec85ab2cd20e9a953d5dd0252276a8b0c7910ca21bbc47650798a5e19b483c9160a08f411cb2952a3814600b2946c7550ec21952945c6551e1718b47854d6d95a60b4c578495b92b635b45b784e7197d276e0d080a5124d0da601e89db06d12cce27184f1166548462779210a5070cdc493802d0366043415e528188de0f3a6a6c15f1a993ace759821122013d965698f6515b9)))) (q (q (ReplayFast.packedGroup 6 0xf8c4a1815f005a042c23d83230a3d0f8e0fd80eb2cf203b49ba82e10d9a0a3c136843d057e008c48986972496088c96882310646147c23d844508c2195c4c98a95150641841f18d7517e1264e21a803f293a46844e991928d2f008c0fd80eb2cf24dd4366828f04da03b434b82230646147c23d84610cae2a1c21a803f293a1f36814820523211a5e1709679051e0c8c5de423d836208f22cbc5e10dee3e3c31e866c847b00ec4c9823d0b1a46922bbc81911ba4c7225ed12b04ee421a256d13f04ee423221acf81040a3f620fdc061241a07ec2568435252a4acc96184bd02ca0c3c19095b305ce15dc1c9938d0282594c11581770856521c9258aaf0b2e42c413a8fda8b2f165c13a903b1e264c0484345979f223edc9808ef28aef0f2c0fd84ad0de610d425e832105ce4acc18795b300c2250c376920d0b2e0914ae28df9250a15dcaba44bd886a07ec25687cd05220b9c37983cb073247a433484bd145a5e6434b96991bf128b6148894306521bcc70280190e3e37e225ec943079612f23e6c4ad05220b9c03084352566250c0fd86f30796165c12295c51bf25e6418192df06524a14c1f89c28b2f612c32a44bda516091221ac1fb095a1bb403080eb01da021425e82e7086a05048f48f35021600b4c028b78886b08d403084ad01d603b421a84bd05ce3d440b281fb010a037437683cb241a0eacaec82bd0b2e10ac48a89f92b52024c543975f06d223a22cbc327061e1bcc37684731286276c6fe86912ace1a6c4e192892f123b2221ac235086915de21f8dfd138510d625e82e703f659e404280ed01d6090c25686ed00c2576421a81d1054e2de4ad44435abb2341c17386ed241a01841c082bd027210d434c93bb091d10d617386ed057a068433c82bf09c21d0c19494090e421c1428f842507b6250cad49349086a2b7c48b88bf19f510d6b5c84351bbe245c29e929915c510d656e8787067e22fc2bb8851086a30822bbc8bf161512f6256869f03f512b61e581fb2b2215dc12284bd061e018496192d1095a0b9c35f920d0b2e0aac11581770901165e122920d09ae5b3c15e44bd80c215dc1e581fb2b22091496192d119aa12b417389290eea391435f94b9241a0afc0378329097a0a9418287210f9a0e4c8f484452186165c51684e108560102516ca3f147a245c0608c308f9b4b7421f83db028a0ca4390847d0902111427090c32d7228342cb92fb1866618461c4597968e313461a8d7518a112f612292b30796483403782312d0602e40d480d9097a101c9259859122912f62cb8381170e47a49fe84450c060f6c240943109c212f43e6946116be32546518c9b0e1627723e6ca2d14be296c6ba8a50897b5ae461b946101ce276464987cd16ba227c25e4c37ad72287c48b8a490c42579251fca3d28c230d44ec8c36947b28f448b8a3e970f12043a484e115fa285c4ec946118f915de04280ed01d607ec1e58cd525a212b41738e450d7e4834ba386cd00c20eac11a95d9170e465ca0483291ea215dcc2f90c91df23bb4102958b12a93d460e882a71b9115de04280ed01d6037435f82bd027205941d593e91e8a15dc55795a901263d42a04d68324030a9c17f81b2a32f08d4aec80ed095a0b9c07583cb241a0eac6838f4502e605fc0d982a7122a03ac0768d0702ca14c406e8aaf1ea2024c4fc87ee9ea3465c1b495171ea258dc7bb51979e6e5d1cbaf959c9ea3081477f44ad83f60f2cac886cd00c209b417091b3095a4b0c1418245043e0184043802f079648341d58f5130be432477c89df27c634d47ce4f51ae8e5d24aae94530ff21e8c4aa90191fe649f477e4defa93a4322256c1fb2cf203b407582e107964834191830d051e0c848eb95b908fa12b4bb18424977b008c6ee80a3084a56e25bcc023240206ca28bc65b11dd12b60d991d708fa56346ee41fb9ea207ec9ae8f5103f64cec3ab82352bb20f2c1d582f104da0bbc9068dff051e465c732813919c6195c256925b219261bc776949c895b570c54341fb9ea2145c1e583ab00c2021c96192b3252a091490682f104da0bbc15f8dff06420c8c18695c91bde0aac0fd822b095a2dde286842a895b5d1c03785332aba1ffc44e8b7724b6492cc378cdf090612b25bbc3812e92087c24084fb08fa620422281b316ee150483c843f2b122de451a8bbd28122f6aac4d143223a416c6ce8fbcaabb3bb40ef4f5185e20c8c28b958901d603b404282350f3a0bc4177920d00c237fc1478283208e572c21291d71ea227fcaae83ed2d2155768eb955cab970bbc1788283208e0c841478dff23ae1204262894930b2137492589f8ab13145c1e5958905e20bbc03082452b930a0cb2995c5046206a4a2e925eab8f4a244e455c58c765b1aac4c2f1241a01840e78def2bb216dc0fd823504564a549598dff06420c8c18685971c721e74ac481628a2f145c9b58517079648341d582372bb24774ae3840705e209b48cb95c4ab8f3d6489191852ee63692ae2d7572b875d24baf451785de0f2c28b854b033208dcaec95c1a3ba399288ad12b222a41546ce8fb68a2f0bc46ff83210a2d56fe56c84a715c112f60a584bcab7b0e541f585788a2f018412192c3241a11f4240823705e20bbc1e582bf00de0c8c141963f251a616422d90471782492c1ca851682ef05f40bb81b28a2f544428b55bb887a) (q (ReplayFast.packedGroup 6 0x5fc493809305563d440b283050d9a03740fd83ab079e496c23b95231f1e165c32b842d155e12b41b496b6815f042c17382bf05e259e44a180eb01da020c0428081048608f41948dc905563d44182823501ba07ec057822325a2335422084931ee611acaf083e30d2e1f1c3e6841b1eba3d5c7b083911e8d1f368c49179231a0e448a747c7950e1f1c0e981d50f9a09dc3968f1327a640ea3e3d189040a408a34bcab9155e30049af860d10a222146254493865205fc27082230a0a118c1b190c3157230041f189170c1a31421b1d0c3155d02be08582e7010a0bc44a180eb01da020c0408243047a0ca46e4892701260aac09c8f5102ca0c1436680dd03f60eac1e795231f1e195c1b18f7329ee0ff42168493122a2a1c25683690d2e074cad087c7015e3c3c13b8f428f8f1f043e3886311b621cc902901a8d2f451413b909086d30da4314926706ce215c42e886311b6481478388731e9918a678e8f78895b3c641b484ac89272454557436382fe0c668618aaf1dda37ba182c0eb01da020c042808102160bc417389430d7e08f41829275079a4f9211ed20104790c167a28328847b28b40acc30512f64a8a085c1fb02b20bbca0d8a3d02b20204075824303f6042c99d935b0eb2110411e846302b207ec12180eb01da0214040826d05de28f4085935b26761d64220823d22b20c8c04180dd06320d8c24986291522090c04589931c865dca0f4d19d1fc242e40f488ba8c5346143068a950b96460a249c493165218345924493a33a3dac824919486c72a1c57e89f9132606cc4938aff0126172c7b481b123350c660ac81fb048603ac0768085010209b4141828f05de08d451e810b26b64cec3ac8441047a45643ba832106460c3414c83db0106037415f8943132606cc7218927012626742498363152218a434b899b134260d48c8831922a11a5e36b8205205118a68bd86d7040a40aa1b1d15909c213ec1b1833f10a2213c44288e30c521a5c4cd860d147e3c545cd4a3fa63a48ec60d499ba34a457c18c90c08d2f1b5c2e58f6120de464c54493c924f918a68bd86d722fd124e27084fb092632846118cff19f231a45c68cf319d218a4b7f84871ae9124e4cd862309261a5c7f4860d171e4cbc6524697840a1a5a249cbe91772124c5f9499d89c22a1c57e8af515aa13ec310833f10a2211c4ce85cb20ea06c47b189a19eee3d2418c8f1a933b319c9bb8cd6847b0f3c47c92d2821728f41908323046a0564177828f05060204042808301da03ac12181fb1286572c8ac899d08f607ec12180eb01da02140408283051e0564177823506460c8451e82bf1286020cae59159133a09b406e810b005a028c0d982ab134228fc8c08a5b047a5dcc801423d950e172c11e4a5b94b62bfa4d0d16f2eae5b244d08a5b0b963d7420d918e94b750a45c78cfd105e32924d0d6c91342172c8c4499dad720a641ed82bf09c2616c28f84cb03660aac49383f7133a3f548c390ab22ee5dcc01f911e933b5b244ce83e2947f51bc58f4a3d82b20a3c04080ed01d6090c0fd8a3d2d0908f68398f691fbe02640b5823c947b0a3c20f83cf10ea475c4ff4a2d8e3633523b6c7590ece47fc1e6847c8547042cbb18ddc82b359e4190832305c20a3c04280ed01d607ec0ac86bd304a117c08582a3301249848ff83cd2b7257ac4a18918854707ec0ac98250d7a0c8419196790d9a0a3c14180810546616c4d0943f102d165ea9185968547090c04082350eda07ec0ac982506460c3414782a32d0926868c68fd702c242b2151c6bd083e24d437b907882b30c8419182e12cf20a3c1418085010603b407581fb12860564c0486330ece1d643b091ff1f1e0f3433b8bbd1ac10566b3c894306425ae41708235291e0c8c366828f04da02041ed8085010603b4075824307560afc3b68159132606cc6ee8df70216100462b952309c215644ce8adf067a245c4268c5f183e33bc5fb8831054526764ce8ae3133f183456a499d867a245c42888851fc5264e0af92fe8edb1d9c3ac971d23fd05664a1808101da03ac0fd81591bee24d42f385e11b6a1d6a0acc1b30146369c3ad8934810303ac0fd843d01020bc417389430d7e021407680eb048608d44ed815924ea11344d2875b2d221db20acc085010603b407589db1b9206cc1948159130349540164081864207ec075828301020bbc191941b061a08d4147843d05de021404180ed01d6090c15f894313b606cc0af898103c2563c3ba879d26b613849ae86978d2e2b544c98adf06c726743578ad715b60d8c565499d99223234642935116b1264e6448c0d192e124c6314697867e264c19f884910322144423884d101601bc34b899d28022a8c6e98b06933b2a24540938f1519266e6128b3b18324d4460e4993909e238c424881915ea2a1c57e931d1ba6305a4c0c2ef0486229415e96ab0eae04841ba847c914b0bbc8e191728d2f2c246e98aa48ab3409c8c78d351fb50206190808088bb183457143e3a2fa409c8c790b10ab2454a040d67901d607ec21e808504860afc1f181a1014a020448c808b1336267c4d08981133a20bc4b489f90b7624d2040c3e303420b8414780eb01da3774085937508f659e419180290a3e117404087550e3a475c1ba88a50af10f8e0fd845f05c20f8c11a948e87c703ac04180852cf203b40d99375051e) (ReplayFast.packedGroup 6 0x26c831408181020cdc17382ef0d3e020419b82e7051e0a0c12843059bc634f420c8e2c84a3020419b825105dd0a4e1d5947684ab095413a827f207d088ea35953083d327fc66f410b885610942648d968103042c6ff808082c731d42e58c728103042c178828f02160bc41778081011e03b407582432efe582cbba830d03d20c84149920d008e00b458b93cd0ee61d5c3b381631a82088c27d932284470bbcb2991bd0be645d4182837f0abe100447e8222860b058c1bc8501114a5d8423d42938102042c0f482ef0526594c1828b772efe582c18c8cdf24950c66047977f2c160c145bb82430be6337c6868d4b15c90c1604782430be603748ba830485270204047810b05e20c8c19082ef061a08d407680eb2efe582caec91d12ece4dcc0d998090ace15a40b193db24e65014671422397c2460a0f4ce510217020404780ed01d65dfcb05977502161bb40f48223008a0a4c72393cd05cd088e040977f011e03ac076810b03d259e437986ed0dea19e411a80dd2c165dd415f869f0d221a6434d82e7101e411c046804706320ca4ab394392b1e088c6a58caf290e0c1492594c08633203c0468047011e08d4823967901d65dfcb059775061e1c84247894909c2101c2128dfd29e615e465785b713921c1418c836306d2124ca4f8a8e89275d7c21a83b907c709d4857436994fa4a84baf436395a622fc5794319811e0374bb64305a4b65db2111d5c7074d07a61438d99240256ca085c081011e03b4075977f2c165dd408581e91a0e05cc3f741e982160b9c35f8081011e03b4bbf960b2eea07a49068223008e49d40168773101e0bfc917956908f507a608582e70102023c11a80ed01d65dfcb05847d060a11543ed9047061e07a2182c081011e042c17380ed01d65dfcb059775060a337c18c924b06c50c6615389fd2ab606ca182c243084a27fc9f58bc92a0215a4aaa42a39946139464a41fb98ee31c42728c6e83d30a9c0d982ff02c5042e14783230102582cbbf808f01da08d417083212cf2523c13686cd01d65dd415f81fb05464834111804706fe4b44016855f0ac2602402e840108be0c34135810b060a51dc18c83b303d10c668aa8fc502c2425a182d0e515a615644e9891715d90a8e23e95b72b4907ee040960b2efe023c07682e1064203acbba81fb241a011c016805d0ee6117c18681630a0211ec151842683f7101c040808f2c165dfc076832104da1b3406e93d505060c340b18773011a00bca3292a104da07ec4ef8f431b5e41720fdd0391b5e3c3a0bdcb6b197a35d4662410b9eca2c12040c10b010207ec0bd8dfe847b4f8c891417b8486250c37a86ed0de60f3c0238595010e19544af869d0cd6203a085c081021637fa0bad28126b5042e04081fb0dea1bb40858085010603b4075829105ce250c0bd928316f2276c0ba9501301105d604086f30dda042c0ba829105ce250c04280eb01da05ec041928316f2276c6fe81fb0dea0f3c2ca858b0b721d84a04869908de11d4aee832882f70a44379808301da03acba18e3f05561ce46e48303036505d611a810b810207ec1228dff0dea1bb41e780470b2a021c08586930cd652ea085c08700be4acc502894302f5020608582f10aea07ec040824502160bc411e822302e908f60fd8081048a50d408582f105ce506c9599295079e179c2f086f7047a4b0c3f08520847b131423e93eb1252337c31a924b2ce20d8a0bad2b30479042e0fd810b02ea506c1774175821602049599295128607ec17086bd304a42f4374845f048a011402381990352563430c943528b20c8c19089c727b656e2085c1750632194c1e6810b01020c14226836923b6066414782ef2fde4acc67143698102250c0ba8319064617941e6810b05de4acc14784810ca2131444886c306423c5c4ff9858863305d4085808103f60bbc94a8943079e011c043892700be5702182c23702eb042c04081fb057e05d42dd83cd11f20914a1a9295060a10049258a1715ea2bf4aa08ad4860b4a549ed41758102091408582ef25664a544a18175008e021c4938a0500be5fbcb1f817a83d33d748b38413231d05ee4a9823082eb07ec1e7410b82f607a43c9810b01020b84136929503f60eac122821f286a0c141e685e70bc21bbca46828f249605d2182d45903361e4c9688cd50ec608c20f4c1e90bd21e444a1928a83d30c8c0408245256607ec1828223008e38140438a0503d10c16040824502164acc0fd83cf051e0b8426283210eb6073411795b8821739540854175ae924452085c17503f6020408592b3048a10ac111823d808e021c50292d103d3017c118417582ea05ee2f4959082eb07ec040828f25664a54122830d064250d40e68175008e4faa0bad2b3252a021c5028b7300be058c11884c70ed9042e1b89894815f01140bd817516e5020618280eb01da020c042808102160bc417389430d7e1b34057878b24ea0c9c6fe83cd1f1e341c6a6865703660a9c18c40af81d603b404180850102042c17882e7057e59e44a18243047a0c1411a829906523d4405783691ee607a46bb84e1157245243068c3919da31421b4c10b05ce0bc4b3c894301d603b40418085010208f41948dc905563d4418281fb02fe0da4111846b25a23354af0844108a25dcc5cf436982160b9c178894301d603b404180850102090c11e83291b92))) (q (ReplayFast.packedGroup 6 0x18045644ab38d7a1bf4239846d08420facb3a423d840e101c04e82410c7e08f42c9847108ea11ac14e85f1259e16a424d91751552185448091310f9b0a2415b46159d6243f487f90f9006a13362c48d2f03b508f6203809d0ca2194c12082370c7e08f42c88bb91a2a1334450943721da45d4b58813f1566185413687cd15e219fc8074bb9aeb643b4898826d28a1133611b8c00847b17c42d588a1286e08f426649a78dd61afcb2843df83526122103c2070bba0f7c2c9809d0ca2194c120823712860dec23f895d134e2ee46188253145a386c6164c318bba250c68a82c7185b1afcb4688ed12961a74011899497730f7c3298593040e17744a1809d06f611fc4ae85f7080e18fc5dc82531d6262bc87e4bb987be194c3288593040e17744a1847f046e2ee4300892918592ee610383df0ca62ee437e846f084d30b60fc97329773081c2ee83df0b262ee24d3c94308fe15bc34f979d0dfa24a434f82972ca204445dc841f08f5257635e86fd08d259d46cd8e9080cb0e9cc10806507d62022103c3df0b260274967829d0482081c480913105325ac41368e852352075c8a689a72041081e04e84cd07be164c04e85f10b524b3c14e86510ca6081c554915b22ea5ac46d58f11093611a4861420787be02741bd8241040d05ee0bd895b122d081e2c985f10b524b3c14e95531552081c8ba96b10046126c23494b68c2345d487643df8ca2194c120894307be178c2ee847f12ba109430083ef12521844610c2c7145b55bca4b49d3af4260824aec94307be178c2ee865308fe02743288241046e109430083ef125207e4308973308564f9428d83291c521af412990ec8c231a7c37e847d0d7a39bc14b43df813a090411b955307be2404a1b8845114216ac1d385f1003a16444ff43df813a0f7c266d75b21d90f7e04e823721da30348ba423da59e5cca103c5f1259e16a42d5895d155102762f48241046e08f41ef9139120221141039757013a0dc44339786813b090c12085e9141206fc11b86530ca2177c4a185e51202455c2fb8523078e0eac27084711d9e38648a68f5920ce3f5429c8ef701be0d5c02a8d7311621ed4371809d01e61eba103c2370bd209041ef8901108a08f41038611099a219e8c28f5908364602308c23d07be08dc2f482411202211410386530ca2177c4a185e522ae0cdc89888671bfa11c423786111551219e11e83df046e17a41208901108a081c47e823d07be17a4266c2412371081e11b86530ca2177c4a185e50bd209044809157226244e48b78377099a219c1ed8207205e4fc41fc936f1459081e1038ed51da2106c72d4867841a3b544e98ed0899b17a4120916f226208dc32986510bbe250c2f2890122ae0cdc238846f099a219c6fe4207840e048c436d3a31535219eb99861185620a5a266c5e9048244c44a18323080e08dc32986510bbe179448091570ade0cdc120823704865ccc14b924d06420abc0318bc1039a13340d943dfa1da0f7c11e83c70bbe17a42f283ab046e250c31f9757090604fcb3085790bee3abc86d90f320125c8c909886d10ce1efc46989cd1f5a3544238858521de1cb430843dfa1da0f7c11e85e9184245bc612d0f321de308e20d8f24960b3abc86d90eb1f5a029c79243df847a308423785df07be0f6c23883ab046e5ccc0f0924d27e22b9c9ef81231609308611b8c0d827e5cca1efc23d08e219441e3843b0bd217941d58243128611bc2318c0d22de2b9c2a78eaf21b643848758fad21ea01cc1ef9170981b3ecc24d423d8bd20eac120823707a2576460689012262211413697332eae08f260ed4cf03b5303660e8c0d2f062a1a60ec407046e0f44aec85e90756090460e89012262211413697332eae50ea60ecc0d080e307260fd70f219d30761d5970f2195306ea9d92cc8c2b3a2495e92c50c2930667f882031d19303611b83d118035764b994bf7882643825f9c0ab1051144623781ca85bb0b7428881dc97d31da497547db8fb641ea5f0c475314d2f26255922c977b453c242917897731d7c35c8bc0976717ec41a4ba997522aec2538bac973f16ac0074b9b9f9e1644b4a4b8fa5b631d41688c2c96f32de472b4b8d88ce10aa5c3c2011d012de61088f2c96e714bc31ec8930c792d7e4ef907a96774b7470b89c696174fb49ac4b078882035c9b74b05a1e62bb6822927d1e492b2649487b095674f8c95e4aa99d0a5cda52fc593258d296e70482ba935f18ec4d74a3f8d7e2c3251ec6bd074d17d675890fb219e0ef4b3b8eb1201643ec79490cf041617d23f0d2b9041e1f82516c15b0059268623e8481092a58f24cec51b025612024cdce09056d264eb4687b092f72bbc2e58af08d1b16442f64687abb20f422a8c68d0aa21a1a093c12d024d257e7078f30914b43c4439c2111d5d203e272945b13b222c40c6889f26111f861068ed8858b2a4c1628a7e8fb709dc87a42c7aa4e2aac1638aa88f9b3ae413b827f1d3a374473547c792ee27ba3b6c13908151d8e68c936e8d3b4dbc00e94848d2f46ccb0d845e85872ab454282c315811a4e6fe88088b7347a48d9849b093a16d4b0d459787760eb4756458b894a2aca09fc84503ee57640fc813f2fbd15662e48a90898f16ac2f744c3969e09a2256cbb315b9124e1688ac8891f134490c810508f50da64bb843a863311f4261848084a3) (q (ReplayFast.packedGroup 6 0x2a342728a8e99f3355c3bd878519fd33ce0698f0099df52942a84ced85ca0912674ced7040640a266bd19122560ef476b4cc5aae616340ef94a50d152cce5999224972f188c3108b96994b3a7c1018ffc994340441018ebc9937029448c4c9784063a3a649c35506b64482644c927057931dea15924c98e726bc1224c69835232ba61bcc372da131363ab8c4c98cf172c3244c63988a314262fcec50406406a626c75f0ece388a625c1bf275d043e0879762987302ac0714c37a64a192261ad315010130ce172808098631d7c3b3876b1c4504360868266985b50d48d989ae85bf0b7c04049e585a629da309c9e50c251e067308ec30836396226fc9b909bd1b7e3c096050f021b7a60fc10512951ace33589a88ac7135c20545298d6614a42b14c1b83325112600d7491e852f5e60d8a08947b1a8c90440db803a036c5a746bb8d7628f25c7c80906d2035c1d34b7d8f22250c476894a93b706a4baa89da959317ec5164ac788323afa562c4ef00411ace86986b31d5529e62fd8a7893cb47c41b544938352276a165c1b7143d0b1616284930595056e5698add094a2b6204ecb7d158e162c25282c1158901a657a938b153900de01b806902b608dc4f295d9048202746a59436806f056c11b95d900d22b2487d8eb121fa433c86e8037249e1f84a8a4b05a1a608447554ac980d2056c11b95d92caa279409f809d22ea4dac58249e58f22619c94d89292561268611b95d88d2b1a543508578892f11f424b89a08beb09aca6a986482b7056c034879130ce19520adc24102b6240403489e50f2e09048ed81992b81056e4f2936b0f2e48dc03483d9048208dc31f8e7f0bea090c0ad8a8717ae2eec5198b95165e02ac3c18f2710a21f4c9da49e580d209044f2809d1cfe50dcbad96b293cb01a404e8e7f2eb643ec75890cf10db0ef4a8b415b82b6434c1df8eaa82b70ee41dd8eb4813b0f64034c06902b617a42f185dd10da2e3c0088c1f013925764d48c20813b0274436c9e510da056c2f480690f2e08dc12095d9114225724f2c15b00d21e5c8ed81990816056c2f4886d00d209049568fa111421e5c8ed819d033648dc2a18651046e17742f186cd1286395423f8ac909f62ce42b783a73042006c00e880908c2222c356847d21921484136830d04d655cca4e89df0cb22792436c15b0bba178c2f4806910da2e3c0088c01183f08dc9264c0190da0276034809d02b52e3e72a837e813b09042f485dd0bc61e5c8ed81990816065c91b854312863954be6847f08e211bc1bf856f002a5944133809c90db056c03485e91caa21b4582d78315c928b62c4953903bd269e75c827f1cd5056e0348797246e150c12082370a1a056c89889a70a4211c4bc1936f171d269e03497cd0f2e476c328815b048244c42a184fb0a1a066c0cc81b5246e090c516829d08c6110424e89a6945b01a43cb815b048244c42a1850d046e21b4bc18ae50d0e01a43cb85430a1a2e3a436cf7d21d9056e03487970a8613ec28691db0336194411b815b2bb211049d5886d08e20f44450924b15c921b603487970a8613ec8ed8199046e056c3d8966d027e16b4926801d08c21434328819b2bb2110491b824303c25f340da8241134e5e1c5db8241046e090c60d886d177202fc6e9881b0fa6083407349a7a1da2c1456a8a1715ea0304516415b80d21e5c8ed8199134e0ad414480690f2e150c27d82410a1a5f3491b82431802056a60dca1305a6288a600d7872e662ede5db8a0897734e5456b4bb794c202ac8f6415b82b643b2516cb0115ee29b42448af882b701a43cb91db0332269c2a184fb04825fbcb0a815b08c214345db829d14592ede034879723b6066495f82b4934f090403489010f2e150c28689a708e25e0c5c7d733150d269e120890121da269c2b085910b265944b7e8296934f0904034890104da1e5c2a1850d134e0a742318a2dae662c1454349a7848201a448087970a8613ec28691db033a066c32889431fa23df44d385f10b56224c65787531e462b924d3c9430c7e177c2bc85f72e665e0c60d4615a0ee09dc86b4597974a2edc5988be50fca2f7a167c59726ce3aaa162c2c5059508f6390851e840f2e3c5dd8ba3059e2f5a04ed83f065101a611b8241013a081c11e85dd0bc61944329894308fe15bc034921d06fe004400a936f0c2a1a4c70d90ed15522a1c47e86011bfa24a44d38a2c8d275ccc12946158d7a1bf423498492cea06a40d5869280d308dc120809d040e08f42ee86530c2a43b44ae8ac911420e9caec80690816496c59c4615846e090404e8207047a194c30a895d11425764564972f04a52b2635e88450dfa2ace34f8c2092bb4ab451f94e08c2b250c11b8241013a081c11e85e30bba194c23f8f7d0c2a5ccca7687b1027e1afca608dfd1e4518561298bcb0d7a3c8c6e58dfc847b250cbee95530c2a164c14e837f0be24b3c00985a9047a43b44809787057623f40d48caf080108f6967823c8c2b1854876925b2f0d18568ba813f047b5cccbad4207840e101c04e86510ca6090411b8943047a178c2ee847f0bee2acc024847108ea2574bce892903f25ccc129863f0c2a55bca9d91849567250c11e85e30bba194c23f8207080e02743288241156601944508ac904a6307c70d8425255a1afc6fe4ac99286178c2ee865308fe194411b84252e66) (ReplayFast.packedGroup 6 0x23be0d888ef0132196482b4f41a7c6451486a91370db63d025b6c03d16da4efa85fc5b92766126a85ed4e301da03ac85e8d0702fe10aa85ec333066e525485dcc211b9542e6239842a973703ac12184412bd6169c3198b9b010a020c84e90a50b2259f485c8943005942e601489c2a14b03ac220808501da020c3b794e3048651c444c91d8a13b08fc04049e993d24db25cdcc3501d611041218b9b0be53c56b828f14a1373c54992933683832bec0e08ad49f1b41447c6962120814236c128ddc83b316340ec908b8ffa236c34494a10cb242a2677ccef1af141d63518efa8f5312143d4488195ee2b9454e888115e91cd63be87349a6734ccb0850738bce0062435c4fb08aa21ac2a4875f2c9941c629782a916e12dbe01a94fa96c72dbc5b48b628227068c0895053855a07e222ec45d207d41261bb804aa08f18345944ead8eae61ca67ac04919912da627a84e916d126661218afd15aa2bd43108998816f1d4405b4cc98b260dfa60acfd904fe46422d7cead230110de2d7843682f711140bd42279992089c60a4a39947233d281fc24315bd07c62cf81f0819322140644c419bfa614a61dcc431882183461d50398e9a1b825ccd0bb173140ce965907e9fdb43cc0d88f249d83083c1068ec09eeb026c1f346e58b921b927b7c56d0aca17ba183d071218a09d47f6426b860e09aa76fc1cf00d600b2765d6ab2d293ace76f8eb29c7b08b471e4ea187623f125eaced713be3a8a5a3cd41295e22825a0cb41168e2f525a0cc491682311a66eced704ee3a8a5cccea519ba2e6413b83ad1db90fc628083f10851385e34f9650824351a434c878b31561d9c77d812099e741f4a3444cb89964bfa662cc6b16c649046544c5184ee33125f6c51f020d2f9e83e979697a720fc11889af2d5d2d765ae8bd2882b2f9c79f8f75082a3dba5f3cbe72282105c8cf4be78836106489d46f58dea513a5eacb4b09e231425dac75b0be52e6675082771d952e4e84e827722b92e162e497b896bb2d749db8b9296bb2e645f68bb5026e2f9a0b1cbc702c52d565ea860d17b128e62998b85198528de2998b5509e22d7212cc2591c2d28d651a8a370c1a28e2089c1a9022633ca7b6cba1273e2eb24d0c0af25e91a1e22686868aeb2684120857505e13b6e3298dfc9c0f096470b8adc9ac31dec29f4a4f949a293c2728a549a1b3db4a234bb78d5e381a4edd1471cb5134e95884d31db526861478241075602041ec83d10bd2179419186530ca2090417783371fa22684040823708fa250c141904713b6358418c8461003a51d4190826d1a1a2edc5434d0d9a1a4f8c91349dbab36276a748cf8708323b9a22cc02308b23a42360d41b0d81358619b852f098a04e46b04b75a22213bc5ba502b9ec209fc7794e17837e284a268ce1709a1402e0b9812e98c714642404c4f802200741cb4c45a9b229a211ec23d06512a965528c629717326c22f47778eee1cba5c1c9ad1c612dd688884e319312a968718c4509c6313a020caa500822dd45c584e91705400e23484d894e729cca218a769ffb07e4bac928928192d1e27784f5168d116e28f845b21491dc63b883d0914b22947f8c20d041e3b4a725cf23041e392a76fc20d041e3b7a7f4c9970e02178423f4dbf846236fc68e4fe7872a32ba5aecb5d09c62d6a7f1c7bd001201f27f0c5832da6175a780c493081505368a78ed1029a462266ccf012dd12a9666c8aa49ef31d547bc4fdf8f0a4c4a1ccc6c5073133e62998cf898531e4c6144dc783a2371a7cfc20b1f3d0d761ad835c96f718845bd4deb839e37aa2f5c66b0bd53f2e0d492a6804f149c0134fb386464dfa244c1b909113df69fc96149ef31d8496f4f77a2de45d27b5c61d0c3e1fd2702c3971c093da612d8e090576254c26b4397872e38627b2d1b128bd326e0d081a919353d8e04c94c5253a086a7a8ce5b04223d72128c09904a1234600988d09e9b04a4092802c9e935d248654f4389260ae279ac03d2e7d3c9e2b486c32d192c762718b1c98631d5c6184f1da5ae0f5267acb8909d633d278dd6eb1e025bb278bc4f123813c0636d86dd23212e1627884e317093be688290f90dae4402463c8c709352a96b548aa487330e6424d41eb9cb607ac7664ef7a4be4b741184ef184560af2764c3950c6e10ea75fce7b1f9635da729ce5304fe398a758d0bf1fcd38de71b832894df29bc5354eada31a1b5c8c44d99887e57646cc4eab92ee2022746c49b093a1d5cb174e85807e00ec7794e819d9a452c0a6917a8e9352f43a442ff85fe0ca2735c17902e61dca730c0152c6539468e2880311e2414c0f68ff29c87068c22091ac9c470aa4180852e9c3333cc2204e17866a098a707cafb09562bfa702c02d19e63bc2181c329066a0c0a6f7c78f26450d261a4879c99ef3a9484583b1213501de01a8076875f0ebc750430383660c0c297410788ee041c2304cdd9d8a09dc74f4aa599ba13ac67b44a79542129c5524107820e120254fc74f2635129e2538a9e9ba314342404dc99cca0bba6d5c19b28b134462b48e6f1a21369e36b86849b3310f421d80d72e893586a5e82bc9a9b0eec1da90849a835acc6a083b9077e3af26a0d12707763b4a69ac381276134be77282032065346610882051d1534369f18ebc94df29cc2528a6e99fb2ca42798a7693b7276c15e4cfb952a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1262113c0c9047e02040768235048617cc041808507562264014814329c603ac2dd806f0af61644876822704724cec3ae91d90286090c47c823f010200a4876806f0b76538c2f983ab010a03b411a857b0b22089c07580c90472151499d875930124b4c3ae875526a621d406e80930046126692a849919c62664683826d0a3b5d240d88f1e8933506c74684a10bea119c0d09056847343b42c8857b048617cc1d5889911f216ec06e81c10f3a544457e8a872a122b547e386e9287e5b443c38093109a213c40588e3042a1474220861b0c8e14ac2fd82391e3e431c86b88ef00764f4c0588357093114ae8218f09208214ac909451daed60ff42979255250d089e12187570ece4cecc0481c115fa2a1ca848ad52da21e1c4268849109e202c40c88e3042a147411389692476304a28ec0dd219608e6021836710ae218443187cb2426314c79040c9847e020407682430be602141d5889911f200a40a194e301d616ec39285470472164487695111f8e0324960851d0646341c55786c11dda3e342b98dfa8193151c56a81c104862bf4b68884f11c61e1ca8887250192126c220861b24f60c8c3238467155e1b047768f8d0ae75b644eb42398a8e090c44c88f910ea17b465785a921da0326a888e2709420ff464d4029828600a42b98239028600a44fc82bf29c603b407594590ab65e747e780c90b4e51dc04280830bce475c016873d1fd24c1c3d4473d828600a411c85a701920afc3ab878b0f2a2ce4202814301da5164a3b85e1010a27e4a718235089a5a341908f0105124b922d3c2bf283640043ca8b38819300a40a185a70d7e03222d3c235089a0afc11c8fcf30125e740769459028600a44fc94e30b7601bc37e878b0f2a2ce42028845056e096c19082890b4e3e3c44045a7a5ca180a11cc143005208e42b9c23f2f0d11760428f8f1bfa2e2a11cc143005208fc34f8404819308fc59c4029857e050ca7180ed01d6245492580c90b2208e4226845d0dd658342b984412b76169c31980290c7b59fc15b866b0af100a607680eb0ede164412196950c661bc415f8ddd00523fa22b9c6f10dd6090c2e885730c7a0ccc559463d9bfa2dca2b9c337125237f431e445d8b220afc12185f310ea23e444c85030bda59f465792e9080211942d483990ba206cc6fb852f13361cf48dd42398b22492c48a82bf0486087c19c8239286a102423284cb217e06cc22e88f9120259f496387d7133511762e8821f08120ce42c886eb0de21ab4a3f822d12a637dc33582b6819308d4a71924b057e03b40758243089a15cc43a80c908ba08fc480445d908a509c18c8d30819315cc22682bf019249bc99d890122621d5c3e640c9848615cca71924b122a17cc92d90c90db60afc0a180c9214a0fdc13e8abb064604ac28f40c9848615cc47c814329c6492c1fe891508ce113422e80c88a070ccc19b890088bb090c2f983ab24b6432436d875704fa2aec22e850317fa41d43068bfe8a070afc1008d6f08324042064d4e32496090c2b988f902860ff448a84670be60eac92d85bb09365d5c281823f019115cea71924b122a0afc0a180ed01d63f3cc0484cb11e6538c93482bf28b211349258915246626ccc2c90d92aba1ffc42f8b9b0f2a0c842b98f6c97370afc2ad91d70f5126ce15f855b29c61e2c800812091e7050ca71924b122a0afc7e798090996156c07680eb0a621ea43c580eb01da0afc0a194e3249624547e798090996156c29887a90eae1dcc022808d0bce1784a2c979d089a119cc128f331bba07446e388f307f614142bc96d51a0d23ce23392068193496c86486db24960f6c48a80c9059a119c93490c924b61174479912108323d5a479c6590d1223cc42f889d1ea63d1c483910e88bb45f47af8f352251032681f845d08ce45f48a98649090a239c64280c918111ea67e7979d0ab640044948ddc8ae708046b79027120e4042262d0451e4a02647f644998b4a19f49d04405aa062a1a0a1d4e3084a2e6c80a8c01010615cc78787a929c603b407582430932131447c9877080a06cc01189b3028527fe1a280809367090c47c8875269627fc2c88d6b25de0a2c963899a898b12645cd90150ae6300479d8f0f0f52538c07680eb0bce17844d9802307e6028c4e18ddd18c61d242628e1d1e0602049e749b381da2e6c80a8c01010615cc0428f0f29c603acaed8d97005a1ab48eb44999736405460080830ae602144d984988ae715cc01284049803090c60049b38bce178484a4499a8362e6c80a90071e1e1ea407680eb048623e4c3b81b31366119424c94e3048621d447c84050046318c2f98fcd012603b407598770366101c93482352ed608fc040879d1202594483c8f1105e641644eb82551bf63bb48fd85fb1f75416606e8fec9367090c47c88990f52538c24d89b30b2211f282bc2972d4d40562809007a9c610aa7a0d74921a13ceea71965692bb25748984f399f9e59f2799c9a921193c3ea718f0f0666020419b90ba9e1f378c1368daf880e4a823d4c23f0f510e0e95090cf20ee401c86390cd166a0e0a3d4c235089a020485e826d1736101ca71824301ba0a54144842b084a4f5423387a907563006b05947d08091ea69348f4127c623bc3d48c0120364174100962491df3c7c6d790408f531ea482c90152c4a3cea3d4c6db11de3ce479987a91e1d) (ReplayFast.packedGroup 6 0xc9416982bf0a062404898894312262c4c3c389e71636057c12189890f0e0b4c6be80a52f0e0fdc4178bb92272188432584ff208d279e41e8527065a24043879229048e279c24983db13c64d6489c97cd1651279e4808503057e06cc15c80a30d52366446086211771244e36491f30282259c12381b3122605144d68b1b13ce29da192c085010603ac07688411222250c89882431312240428182bf15060c9454586c923e605044b382470366244c0a289ad151a29844f3c70f267e4f6417d4325846a210454986af0a4e090c4c4877f150603ac01381e1128644c448082bf04b629ec9b9855d1fce2a245b98dd3064a20645308849267d244648889e71501244648889e7861a44c2013c84122620c345c2802712232b441698aca804f2e1415f884112022d9cb0a824313120cb448882d3310a2b64386802705a618843118bb9135e2a6a488cb6710822ca411a884115c21c34121884113121de45c282bf120258549d18b130c46149c4f38905122220f4a4588530d520d0c15b8183272d279e15f8841120258545c28b130a4e090c4c486230ef203b45c5820913ce44e49a995f514ee5e1c27a948093cf1c3499b89e71092063441e948b05f61aa49c44b8b848621044c486230e1a1de45b3913117362e2c190873119fa183489c935d2f0d2e6e121884113125204bc38841048626247a296f91e292e2e39683212df25c1a5c2c84115262a0c121884113121dfc15f890116ce585454585270d5e2dce54a91310486262411a830d14f62a04311948b10924cfc1908a6096cf210419191309083250c15f80291c820afc01486ff253603b4042808310822d9c2348d9f08ea3dcc0428083309a5ae415f802930ce03ac5b3920d08824a6c6108e45126a01049e5939f207e2b8c56b83710c42176c2024841857e00a46108085010603b40758841005a08d437f94b3309a1a4423783cf070257644d4840b0986124c18783db2d722dcc1ca8d9b13852dce27093cb273e40fc56b8621085e508c93f4b67922a10ac202425b84b63c9a1cfc7670ebe1d5c0088015073d2cd63af87570ed2414a559c75705521342416c79505c620b251cd29b30ce38fa467c8cf230126d6626849a92d704140e8896b02f238424d9c00923c5266601180131a39144e2b485670a26152427e872291e7124cacd82ba91df0a6488f47d9842201fc3ec48818b1a00d413e820d03b901fe905807e901b167c3e6c5831f3d1ea6019827f0422064a3b8c5ab078e17ba3a9c80d2be10c5e2c182111a4a0edc18b473da67224f2374d6152bb25bca22cc6e908b245b237cc22b1bd5191e3c186e08beb090c2d3c08f006d15d62c48c1c8ae72f4c8e7455b8b26424a298ceed23f514ae01d94e52bf91476a6293d10f31137637c82e6893328e466143a78ac21574a4141219286194c2c983c70b5619b42bc8dfd092a0e9c032950c821b0434090445d848615d21fdcc2d04890f760f08d7b039e52fa1cfc92922310e0e23981ca849711cc48a4239970a24f2113c3dd2665050e1ed937482771de430697ce82430e4c93089b5088100ae015941e821b0e4c3ac87672c6103263b883d8805300a41e58c35019200a41e59597281e0e7c0468045048617ccbc8859128fa582ca718fcf305e27ba064c0c900520f2cacb940f073e0234022802f048617cc36697910b2215ec0d3977f29c603b407580dd080e40043ca96511842043409091fb10c21f2c950825518a63bac13f8f308243435c4ef9076819300a411a931e805303b40a180290192516411381212836055409d815da8ee43b209dc121019204ec0aac2e3010104ee0418085019204840a1822713f203b401480eb01ba210401680931fda020c0a1822713f2021409080ed01d60324420802d0bc21afc19b826d02761bc44e18dfd1e0202947a1844d045a0574a7a413b827608d4226413b81da0324090941b0286089c35f826d010627e404280eb108200b42f385e1066e538c15b813b1a0e05fc23b860f1cde0fecb38413b81da0324a2c81212836050c1138fcf2f3a39140758841010602144fc94e3090211f44fe93e930b2137473741218286089c4fc80ed0192516401494e301d608e41368383213a04eca3b80850106092c2ad91d71bba5a6c016815502be3154090894884975164a3b85e1166a09b465689c30bee11746bd8de31b8a368c1aa858f06ce169412592e088bb09b46568d710a62402c5b3413ba13a08e41368143044e27e407680c91f8e117c09d86c103421264348845d2c161fbc6b8445d81921bc435e8fc70286089c4fc845c893308e413686c1005242743ed4383805227fc8764239844e032401494e3047230cc8768b351e9108e611380ed019251640a185bb00de311c5d28c27047e30bc6a182351805089e01494e3044d032601494e30192089e84e9782819300a411f808121da090c43a80eb1132089c657967d019208fc2f9808511f2050c11c879d2a22526469d89b70e461d4c92a42398486089c43a80eb113232bc06480ed046a113411f80810be6020c04283ab0052050ca7185bb267615143ae823908ca4bbc1368499005a2d3c1c14499847e0374049851d133108e607580ed0286090c2f9887511f222640428083047e020406482270bda4d4c99d87550eba16a4657854525a60eac01494e30b7603748eb802d0126)) (q (ReplayFast.packedGroup 6 0x217c4f389071a7932b62c7804303b61ffc42f890694f30ce419980290489123619b848c93cf378c4c989e71a520eec70d49e7aa2e35ec1019535005234a24c9ce2d132617ec6c949939bc6279c31f80431326184c1d58c0893cf106469e4993860a0cdc01b848d851e3d9a182cde31af60cdc02189e71b12264c18295350c7e32b453c8d4f091a362a656cde31af635a46eb848d840212324f3c30513ce378a4c9c02924ad1d8ea7687628fbb16b44c947c58f0e5a4a3ddc2892c551ee602f8e47004e4b0a08dc3bf139901e608d8079000e0024ada80ac82371eec3dc87dd0f8a600c08d4c9f95ca01d450b4c9b8776461a5e0c41323f9128664d84a12fbe1d7c5e04c9787a217ca642c1b92ab1320e8b5919308263d8263fc5870b8131de013808698ab3a847394925abb24dbc1e942298c4608a2371c77f1249175e170840a86ab1d1c81c42f98b3a0ecc2eb41698132161c1aa85fb02d2059c01891f70c2623dc17c877910ae037c8e295f10c461934473819501e601443714c479eba311c20d846f2311311e7ae841b2322311c7ec8c4d88e24622623c41b25224624231917a98830a2cad94c33807e35e4a5a8fe30ffd07fe14c81fe8c1f1b043074267b0d247a413349d593aa4782617d7f923cd309e3ff803f04fe0df25fdc02517f5209e4138df2983b0d6ca90457381b215ca0d7c1af18811b0e36196d4872f007c1cb4c13804e33c2257c3b5095d2ace3b38ab281d3018c07442598a660962165c1bb05951d963b28f78981300a40474389928607846bd878d26590d761c4835c98070cdcac24c0183a23da25c7c977171d1a7634e87b097ff101ca1e45eb8b2217aa5fed67f1e85184e2c3861280cb16ac0324bfb803635f21cbc011072d2f4e2bf8da693a716ac4e944bb8e16139425d4b8587b64d624f7c4fb2f61174e0c689088adb1dfc3bc8cc68ab306dc0dc8a1288771a6c2f386fe87f705ac537439d87f618dc21d839d17a63b24404819b0ada51642d585b727de094a1fdc63708762f4c2b685590b5616dc8168ecf1faa3d6431b843b0b6e4084029916306b216ac8c18583006a1b344f785990ad2026c0ed87f70ff2200c3cf87a3285e03c407a85d3053242ac31f826705ca0fea2b6cbd30c6e20240cd843b073a16ac2db89ef1d9210fc2b6902d170a45d22b6c559057e18dc404819b13de3b2421f8b8525b22a145498a8f2c120904541455997a618dc404819b035210ec1ce85b30b5616dc4f78ec9087e15b42b3855d1cfe296c5fd8b8522ea43b48c18901150a2a4c120855897f720443808bf78f2a09125f4cbe90f0e1df46704be998fe1de46414bd38c6e27bc764808e973709fc8a14b8b8eaa5a9a5c2c54b24de09125b9c20f2a2d2d9e10184b8937b46dc4de4b4f9db6548a58ec21100aa2dba589c85f296121b6105886c961309bc8594a01873a60924f3cd5b2c4238ca4c0c1a3033606024b5cf2502d63eb21d1c83f135e0e8c5e94967a5ba0ada4afc13d0569255666984ef163924d696388f91335249e3c886fc92270eaca8b409d813a056a488d6650482355a412c2e114f9170601e85c089d320945fd84e917bd2096271910c898b43a46af41038206402a25bceb904ee3a72192c0272e05079e144896a8363325c7f94027a13a009a0bac03b18a503b632d81e70fe620948e640eb8076532cb08408380760814a7340278106009c01483ab01d65e0c87990092f0a3c9487885832bfa106c3fc90ef0f4611bc78d895481d7020c013802901ba5e1479290f12e224112042c10505122804a0e4083804e03b40758083010a0374a488235291e06c41368175108220bc2624175846a576401483cf036205d414b8235291e5764a0d8325004e00a41b8846b21e6436c87890ed21ea12dc875417583620c8c11a95d9047e0c940148243122205d43ce4911846a4dcc0d88323291e16d404281cf1e86020c186826d004e1da463b84c9184a037426241b181da08d49b985b50ad2159caec948f064a020cba19491039e03ac04289111e86390c0d892ed0e721cfc5f441b181da08d4a4793730ace021404180eb292215a448895d92e86073c2da8f431c86244c0d8823f01da03ac99d93530eaa155c82b41b1922603b411a948f26e616d4042808301d652442b48911039e3d0cba195d9088208fc192802904861e743b481b10ba2107c1e741b181da08d4a4793730b6a021404180eb292215a448893c5012647cc192802700521f6c06e8abb0ce2257c77c90fd083606c2489c0ed046a523c9b985b5010a020c07594910ad224448f99743064a009c3a08def21da1f6c3384911839e2d3c4208981098521060e78b4f055e36a4016482fa1e62fdc79245779a1a327a192c235010a020cc2681cf004e03b401495d90dfe104449a929b079e11d4234846f1ee6367c02090ee814b083cc2f4027847e0c9412188411312029457080eb004e07844a1913112020afc11a825b15364dcc2ae8fe7177215dc6e940a590820c9416980a514ee13fe1909130814b0c941698841010a020c07580ed057e140c4808243131244c44a180271222244c58985270f0e0cb499f88511092211c052802d124e259c93286a90eae1b1c58d93730e1e23043108b09087e0f6c8ed89e32271029612188411312021404180eb01da009c488933f109e238c42888471092) (q (ReplayFast.packedGroup 6 0x56fc56e4169882e05a2618c41725551f9e20b87e696f7105c8e548c5882e2312461c4172915065620b81948f5f105c3d747b3882e1eca460c417118522b620b88c091531cfc39c852e911f34d45bd488d9b8e4f12435cd3105dd149e6968c308a4b164433285788a4716ac48d982089f300d46c044f78bf63d8a227c86b0eae366a20bce2f082e357427b844f08da3852227c88d1a7e241c42b888909ee1494293844f2ac603c46d68c4105e61e846ca441789ee223c70a84651a7e22341b285250a46105c710816b09f222b442e8d1e911f34fc44697f5111e21744838e2e911b379469f84f708de13dc23a8d5d1c4238bc0b5841b0a4a148c27c84f7111a22a26cdc75516f9364e44985f0838f071c0c048d590e25372446c8892fea11a470a44f79a7e38d4717888d1c4213dc45688d52a863652446ce351c5e364c6f2803d0b0a10648fd88611002223470a88bb08ce35726c9c88d08c63852446cd931bca2234710847125223572446c41b1119364e01e8419261513de20d84f69adb30c4a1f44179a7e388420b8de4962f1e4c8004989807a161cabb48419a8e404228ac2bf2f0e2ce435f97c6818f0c6c12240a5847e02946c980291081029628a8d93004e00a406e8165057e2c5c02380a5080a09b410780c68a2b366c6c980270052090c15f8da7131235b42e68da92c2a14548ba91828a2b009c28a87571b4536a66c9802728722c5a063d7471eba031c8354da79b36364c01382bf0d7e368ea1c94789b27364c6cdc23f06420b1a6c9c23f046a364c0e18ff107161d8a6c9c321057e070c121895d2406102c192840b03520c3c26181a71cfd362e481822d0eb53626396868a9b0b06f4bd34d7d8cf25ff26bdc1a70d72249a6b4c22924b21f12642c783303232126b3c5f10e72224a6afcd5f1fba09d48594d5f84ee3e6a17dc14905f5356e0b58a609aaf0a9482f4d4f90825e126a3ceff0832409a265c1a309964ba42b78cae908308041079024814b0294bc1419d833a21025a7c19d169d34f60ce8e6a8243067409049b5833a26d251cc19d14711be60ce86f89a7706748384d31833a38f24d0c19d1341134e0ce84d29a5306747114d27833a4baa37ac19d0de92ed60ce8bb49a4706747fe4d1b833a422260fc19d183d130e0ce84c2891f067424740af833a02ba5cfc19d173d345e0ce954e82ef06740bb4d15833a548a685c19d2b29341e0ce8dfc9a0b067471f4cfd833a4c42678c19d1bb91d060ce874099c306747e8400f833a003a669c19d202d331e0ce8e38998706746f543a5833a0e9265bc19d1bf131160ce8d84986706746e749c9833a27224bfc19d12fd2dc60ce8b7096070674581494b833a252a336c19d0cd919960ce86649273067449c48cd833a2332449c19d112522460ce88908d6b067435a4869833a21a23f7c19d0fdd1dce0ce87728e270674389475b833a1d6a36ac19d0da91ab60ce86ac8aaf06742ab452f833a14ba0d9c19d03652f1e4a892f5004e5dfa5bed43108aa5d92598c19d128648243898694960f09bc13d8fa894f309ec7ce40db833a565401180da93a75764ba298088ebf00540968e16898f350426388a081a7034c7a6416382c62f1c5dd459b8ebe166a478ce6304063c1a43fc34f05e1208e0ce865116f902deb8c85c9016d1dc60dc8ad48edf2abc1608ac280b30164557476ba7be531c6b8475d8d7a50c212fc01504be4f1239ace0f15c91c468fa86990e2a1c440834719902a23c2331c3e90885197eade8eaa8a9318bca1a8b068a0720fc38c8ede897f164c3b843fb845a4dba1aac0491c210cd631789d3311505c6276870b029606e4428884b0fd2211c475856b02e24d5c25f8735254a03dc3314333868a3c92182c3550e610bd6275887e8357083476841a5ab9a5bc20cec19d034a0bd4281830503561d743b5870108c6127c70d833522e90bae3968550833b0bac17a81a52a36140c3ae819d1c361524bad42eb834a0bd4a5941a58cbe069419980811a090696175830508de067423a81a503021dac0d58469093e197c3b7875d033a152470d85031a160fec691476f8666020232fc2eb1af6080caa583050a0611d417a81ab0eba06743b5846f08d2152424f8e1b22ea1b3419b8d671b761dbc13a8822866f00d410183bf29cd0bae71982eb05ea3892175c3330102346c6bd859f05ea0cdc1998e1b29260efc36b865f04da0baa3b7c0f501ee36c217ac76f24ae0bd2436c58d04fe30ca19ccc271af10bd63b783050b26140c6bd8339066638b4122863f1a3634f410196110ff6234c53c8475243a21b4719840705ea387a53ccd7b0ede346c1018d3d2c2200d41828d5b14f211bc2318e33184e384a53ccd3d2c221ffc3e4819d034a387c0c0950508362cc4203953f1b2521b623883048f4b0d6404d87a48edf538c182450390da01bca97876f0eba19542f48a790a06372a53cc33706660bba436c3051a360f348ef80272a6915662ac8c44866b1d740ce91da860b0c144368a791a4e378c19983351ace55240408dbb1baa09bc6a392a0866b378c53c83051a8e588472683351a2e36ea53ccde31c360ee465b8d7a866b0cd419b954c90db378c182886d1af6080c6a384b890db21b46bd49e7882e4e7a4c9c243006e17a4047448d840632b2182cde30b1e010c1828993091a29e468a81db0ffe) (ReplayFast.packedGroup 6 0x49a401684932ae63c8c0808d0108ce39d47e5812d2652347a080c5ad00ce07f40a087b90c320b3c876402d8a2e16b4033936f046a08dc11981fd055e050414c87b90202345c30c8199039e16ec1f783f308ce39d44b983f707e200b21fbca17155e2bf456a9541024e0fdc57a43f38c32019c3dc85ad03fa050487682cf2ae649a415782991a2e5e0c68042cf875652bc167402da1da00b401783f3024e57d433843f3880e43b493485e7295e0b3c5c68d0087df019c2d6936f046e145c93481fd055e0acc0a08299045a1ee40808d170c32073c84989350af20eac36a946707f2101c1f983ef07d600b4700802f1a010fe61d580c907f20fd40168461005e481c4b98d008a2f16b4033936f046e07f41578d170c32297c36690f51e4a145c83d4d0183be5d243fb90771a02433268bc5ad00ce07f415782b302824dbc30c81a9039e08b468b8591046e07bc2f786f10b6620246908d4d08ea03226a6d04917f934862d6806703fa0abc30c87b91ae1347eb5383290eaa1c840834d178b5a019c0fe82af0c321f6a67fc17302f206ca668cad516023fe457c4cbf95aa2c046ba8af899630bbc876444f89f6113a654cc9f150d2fd6944889296471e2c77d4b15962a129459147838f061df467f4bddafc229f25d7c72d19a113a62748bdd175e2fd25b4c52f0602252a5b1cb6916c613b42758cb096d332a45b48cbe99ef0a24b034b7fa99a0bc2584c27d16112b263a0847a81f303e457f49a7927643b24b3c803103a555ca17490ba87a578c4aa413795122a1453d8a8b04a604dc53f48ab952a2a443068a86904702fc0739317279120667798fb708323f6a3d7d4b50ffe0024850476d90be347a3a6c22d2ecd1cd62c484f88dcf22a497646638cb6010cc5146258b56224c33192888b671bac68385248b4f43644d343a9a3e60ea42d98966853f090c2f285930b4d08962c988a0842f0c8410b82412261085e328865312860afc2ee85e3042e23b41128237053e2dfc2cdc651128623b43298b710eda208a14fc2bf048208dcb468c20844b085c15f869f0ca61bf210bc6bf04820c84610414991565da439a40f981f2488453640f9846e2a7467b8243046e2a7450b81bd0d9a0cecbc39559109220644288847109a23ec418880b0f06166c14f8acf02920cec2dd8243142e06f436697872ab2212441e8819109a23ec4058a870f060cac4b180bf0f5e04c407c81e31586085c354874d057a091c17d42178b76090c50b81bd2ab2212441e884d11f61e0c37093f509c2494429680a924f2517cbe68b0081f302fc10a865d044a01cc03887510e9e189431382170dc20bec2c6865b01f24ad22cdca9d03c257642a48dd315e90a7e2dd8243142e02fc3669787150e18fc2cd8ac305de1ac40f1900d0dc20a7c10a822504ee01cc564459b8f2e250c2ef85e50b361b34c1391d50d521d9c3648e090dce242c30197cd09f60f6c580935915f133de1218a17037a1b3419d97872ab2212440c8a870f2e19548ee92710c362bd432e97d303c22b0cc138e64921b13ec9fa46e78b765e1c373490ba7ea5442322c55d0abe41ca182c779121623ec18286e1121a1d44322490b8ef223844859828997316ec1eb42218e5a0882639c6d7007e09fc6bc92150ffa155446d838497e702ac5344b0d8eb21d9c5864bf1ad463ee2128ca97156e2ae484d8aaa8163037412880b0975f13bc5f8410788ee19b40834b7f83f21a748ab46fb8df637a435f92b096672ccc1dd83b91dc52cce8a083bf1d8528be72d83b51e8d254e1a282831e7924ee8c291811d9e45dc8c380351a411da625c91228e7f2bfc2548af68913030424446c78a5e26e468b44a39d4a353467b4427806a5c9a132ced70e5a3b52084c26f26562dfa032c01f0022164c1e385ab097e0a7466487911f9e4004032847e81b72eb40848327176213bc06d4109975a2ebc5c88b2b09e21f0c517823f1ed9036e5d78b910c46128a048c28b0d3202447348bf28123254c36386990d420994335828b2c561d0c39f873903a2036c1b8846904864c8c11f8091084e47a41938311046a09a4898801d02121da452d88f91cfe5d5c5438b3321f11b1e132802717e509963a1873923ea0a2c132893b11520aa4363828b0e861cfc4a980db264645d418e913121d92fce06d895386220a347d9493b8e7e19ac145873912760c443b38269003a04243b482bb068a399249dc1d112d91b1e14591e9062248ba213c28b04cb0c44a6340db884e19ac145831104ca036c45482b112760c7463944278cd60a2c1888265245e47a4134801d01b622a436383a905621cfc39c89291a762fcc08497cd063a353c898909921d9036e3a185950cd60a2c1888269002a24ec0e889773112008caed842712a61cfc06d8265245e47a400e96c717e60424193854307ae32e462bc3470399109e213837e97e724ec539c7390e7e224c922493b8cd60a2c188826904ca48bc14685952c561d0c39f8739064e074449d8929115234ec6cd801506fe4fd415886c90212008c18e8c57079a0f1c8988da31eee29cc84c8bf30a9d368e5548faf21f2356c7944c5783a249c462b959a9b37099436381d1127624a41b885f123b925ae4b590ee9b2b1afc4bf4d818b22224c2f747698ed249326aec2b10b6a07f4581c01d160534fe4a1893a9a6b087c2048952882f)))) (q (q (ReplayFast.packedGroup 6 0x2b942ef85e528aa245ca8884e1090a1e3423f448592aa1df4a1e447f8bca177c2dd89871b6e2cc433c86a90dc10a4e35e86bf0dde0a4c59c90ec880717742f1879112c21b5429789b912aa4e7a0acc7050e6503e656a80f915aa5e1c4868af90486285c0de8aff2ab2214442387d3109a202c54385bb0f2e2584572808f19525f7423f8eef042a2a7457a81e30c5e2b0c8ed93f5246e066c2708a6d301611041ed8403053a4ddc4728013003600dc56787051a52056223fc8510fa621344058a870486285c5728ca91dde085457a841183c226ba00ccae50486023c75d8ca912c2104457f8791251a195493889c90c56006449c4411950e173c76943dd811e32a475a425780aa51ca043ca8704ae538c04387970caa18c4bb38d4e84af021c00b926f114a164cb998257259d021e0438a8729a6090411b80172f0e43b46069510810f2a1c1218d4f114a017c023808684d72f7c5f284e909e657845364257802e057607c8ad4802f005c208815d0d3e27e423f8377090a0c8c2f085e9078e095c23d9825025609ac87690ef21e6436c87583dd21e909ae08a982513f25e74191831517d22ce435f828914da0adcb4681f31b3e01041358b5484af057434f89f908fe0c8c2358321052e29b44b58315048e2ce412b8b0115aa27a4567447f88fe1e54270848515f612269cf8ad488ff005c20883c708c6609423884e102ba1a7cbce8b0d090a0c8c2f085e90b2611fc494848f091208fc14b81c117d22ce41238ad5068221344288831117214f4666941318b5123e69c83210a3d122627085bb15fa2bec57a8e0b142d121600b815d082217a4bdb96790f2649bca2c8471033611bc5869467061a091414b8d5d04611046720815c8447159c68384de82bb005c0ae926f0446534c2f485e113f208cc557841127be1444375866b1f1e08fc2dd8afd15f62a1c50b8a9d2e66188c0fc869d274a61c4185943c88230574937822329a608cc3ca847508e25e7441697bf06360c2495897330b2d088e0ae87950dfe4a6cb20847504664ac46a78ba506121daa0aec15d08d21014242815d2536104423797b721de088c931448582ba11d400b83c70a22101436090ed21b62bdc242846921d5057600b815d022a11ac37f83c708e25e74c1284052f7e43b46a890db21d643bc87983dd890a2eba135d181273e2ef4666415da7be2aba00bc017199233d4008815d2f6e5f3493793532cf25164231846f09f629b40cd968f1f9e52bc2208ad51602285c26a8af915ee122457a415d82ba09ac3aa878b15f62b54916939f121651da135c0171992005467a826b08d21a7c348869908de123c288439d92ee0e741ee45119ae22aba247d5b304ce51aca3b8afb12aa4602135c15d002e332437e90010d721afca3b90ed0ebe1dba0aec0171992005467a879502ba1a7c5868297105a21a4135415d8f2a005ca698cf5199200542c9815d08de40047e7882d28ee1344288415d8f2a05748008fcf105a123ca3b85119aee2aba0aec24121262abc6b8815d0bd60c2c536415d92d65cbc54340178dfe1654234869f29a20dfc34c846f0026005c288815d0f2a1c0435e94770fc20c6c184859682bb1bfc34c8679253605743ab840521da51dcc248b7d19ce3344536415db0ce4a6c38089290d7a1dbc0ae45118dfe16541bf801508de1a6434f929b28c655ec28897b12d86065cb534b7b8b1a16248c94b5f88ca38da5aacc7d035a31ea3b7c76f15a91b3e3678b7a954b3c144d447db9742426c5c84095812e02540ca4637af0e3e5459c44a39732128c13b8edc8a47177c973443d96121f6a044c04300763cda017c3c70a45007e00f80350076396a00fc01f128600bc04486330c6e270c4ff8fce8113250c62783de803f00bc0448029019e2a9400f806108792a96017808c81132a9406b8088954b5e7c4a18c0908792a062ca866b1a7d29fe05080a30365262e35f89948d171c94345477d9372578a2b8c77d303a15c24c1c70d260525165aa8bca91eb29f45438a9514fe298454084f504923d94a40481f903e4bca36cccfb00ea30fa334c41b128910f621e9501088115562ce8da08a2f0fac1b443fb931635e21fcc8f50aaa3f82004c81d10060a6c10491cd001207c21f9cc2321e508ee0fc823b05d10fc62c6827d0db6529c44043ef84fa1b64b2243df98ee02321eec80907be2e3a167c649253e30e2096c40b184100b630c812d0b5a019c0fe82cf0d9a00b41578fad007e2d7c87a42cf805a04b42d6806703fa04e40a0936f046e297c43a8ce30c32019c68b85ad03fa0504157802d025a0a5c33890ec825b04b423785911a2e019c30c81990b5a073c0f783fb26de07f44e1869f30e25ec435682370e3a156c1b88aa521dd0ace334846508c215e42ff8982825b164468b80670c324dbc10f823721260eacbc18100805b16b403381fd05664dbc1168d170c3206640e78237005a164434686f10d5a0f7484989b90b660eac24980491e4611cc14a84291e825ec4552402d80ce16b49b782370c3207f415782b3005a21d437e8ead08d618642d6806703fa0acc9b78237005a21d4a338561039e08b436a82af025a101c4b9817f08b504b6033936f046e00b40d383ab0c32087c68b8101ae92410486a927d1e3d00b603385ad26de073c30c81fd055e08cc0a08299045a1ee468b81a10a2e) (q (ReplayFast.packedGroup 6 0x70c067813509c225540ab8f55025203bc0a4c77307bd04d607d811f82322b540348afb150e029448b40fb80d2006450b805916022bf430281650232070456a8afb0ef2258c99b92fb10a2212419887290fa620f41878acf150e0c84557811f026a039c03980711ec6596417e80fb029e4d9209ac18d05fa00ec7b1411fa706038c0c680bd017600d417e93d7043609340a34119862a0c245678059160201a457d8aaf0fca0c6c5364069a4de0164580935314da2b549b6884b11d6046403482bf00322bf43bc8637080a19e4399870d061a2b3a08cc11909c2072cbc3806882331384bdb4069a6a629b402c8b01016e1b34b3c8a1724de01a4136811f15f213b408c411f816e13ecbdb411980b22c0456a936d109623ac42887e900322bf43bc8af9197e334438595650ad6488c05494c880d34d4c02c926f06522abc5808a6d15aa4db442888850fa601a457280b72cf25f5450b801915fa046457a80c12a824ec499985bb07020f6ca0580172af219e4237934119a1046602c8b0126a629b49378ad526da214442387e900d22b9405b96792faa285c216810d2f6e2bdc2708117023213ec57c956502964d5c08f80a9017a1e9208fd36d10a2211cab2814b26ae108c05481350f490466270935314da0164580926f15aa02dcb3c97d5194e046205bcaff26a629b40348ae500b22c0400c8afd12c249bc56a936d10a2211c0a480b715ea043408f85430a8a1d640cb819b189e202422083db072a4d6457c89bd06ea05742e58a8682bb01645808ad526da214442383db26b22be457f8af70d5e213447d801912c2321486f867907ee0c6208fc06915ca4d4c536926f029202dc57a810d15ee285c02c8b0115aa4db442888470fd21dc427084fb15f232fc668956502964d5c653856b089219fc05483e510f2047a0a4d35314da0164580926f15aa4db406e935b02e2046627d8af8816f1dc456a80591602006457e8963016e285a07cc44706b902de06086210ef20cac9b6898d2a82542c4c78d8510a221242e185bd0c0a02a444284332a6e1ed43db87f5070e1aac4564069816e01a4bc3806901f202dc3c98405147e2ce2034c0f900d2285c05b8ad5037a006457e893d10a21f4c8768119153a21541df8f14823301645808a1700322bf43848af5037a0eac3bc8a87195217342088d8281f302dc15f80f928c629b40348ad500b22c0450b801915fa0afc0de83ab0ef22a1c65485cd1dea51846c1932f153a02e40f0861b046103e60348a1700322bf405b8ad5127a213c47188510fd2213447d805916021de44b18aff0b9208e4b8b86490e7e1d4430f861d0c12113c37090df15f219ec3968aaf0fe203e465f95650ad602a41be40f9864229b205bc79b016e48dc53640b780d2285cbea801915fa0164580877904662a1cbda8a9c80d3006457e967915fe172411f8ad526a629b43b88f15046a2a7202cc31d15aa006457e8a8700b22bfcbc385cb00d219e4be6832715f6070453689912dea321457a86b102922b0a034c32300322bf4543805915fe172c18e978715aa0c9c536877100d22b94be68afb13222bd405b80f915ee5444b0940f9804e6104bde83930ece49ec31988c708c60f4205bd7cd15f60c7402c8ad500322bf4bc3832714da1f1442888b90f0e285c9db92fb308e54442708af92582389a034c31d00322bf402c978705e20c9c5368771150e2bfc2e583ab016e17cc57d854707b9016618e83230f1601a434c900115ee0c44567987100b101a634c831d06461014543801915fa01a457285cd15aa1e1c193831126be29b4567884f11c603e430d864c81f30c7456a801915fa10149af8849107a0b9c35f8aaf0f161e1c49487410e0a1c5417d8af9048e03e427397b715f503e6296811514e23ac2034c06906222b3a034c3270d3225844b88b2323ea2be4270832300d20c7456a4069955e29b407c8afb0376006457e92fb267e212441e806928422b0a07cc78b12c21a6428789710e8901a6034832714d901a61918aaf266e21443f49871057e211c35f801915fa258434c979712e22c8c2dd875b15f225a430d870f1a6e278c675970702325f1202ccac315aa006457e8aaf0ede2fe4a44935e8033090402c8515003101660ae8afb15aa01648d388511172090ca2b8a1680b3057457d8ad5234e214445c80190f12090c50b81bd05265444034853d12c213844aa940508aa0e64a35848500b20dd4352847680d303e40ae8afb00320a4ca88878d15aa469c42888850f12090c50b896124e22bd44c6806f046e2a7403493c907020f6c1ea966106ee0dd4250429392c20064785879101f2195200cc24301f232a400c8243142e057457d8ae515aa1e2407c8961010e0afcb0493b7122e263457f934d15ea1e44be586bd0d3611a4bcb8a010909057607c8243142e2b540de829315fe2a1cbc3955910a21f4c0ae8ae51dde5fcc57a415d82ba0a4e07c89610f2e1954315862d1c0503e614980f9080611fc15f9687080911fe14980f90bd2518c20182431952023c57285dd0bc62a1c56a8a1712c23abc41088510fa6211c7778af50c5e3e9435a88ed2f6e0f6c2648acf09c24ddc57c4403848617a4654808f0d7e1bbc59c8eae85272b5457d865108fe100c2f4829315c911fe56a8afb0f122a1c1218a1712c22bfcbc397e5109a214447d88b92c12) (ReplayFast.packedGroup 6 0x228441f91b32bb260b40358bef13d61af46828717063a1d04bdb8235028217cc0e681b3021e6122112c3ab053e16b411b95d926e60e7c11292ce873f0a7c11b87b11286365214fc24312861e341d586510e621cfc3a3829f0bc617744d183f7130a39146de897f0646090401b831116e2180c20f8cf51992053c1cf812d17ba3aba14fc73f053e0eacbee86510e8e1cfc4a1878d1b2617c439d85ab0eaa5f3421594e306465ccc3b5846b27be29f23b5c9b5179e269a3aac3ab0f1a364c39d873f07564fd417d808729c6219cb99972a8e8f1e342c88d671286268c356473f8ca2250c67e834506460bc2399c02d05711cc62b4856f0ac230ccaa94729aa8a491a38ed2c10df91c2627891be8e031d1c3a7864c8d8f0a4445483288d7334a441340d7850a307a069c0d701a6260235acb1515e51aae6fa8f6086d310fc35583690b6e373470e46aba3563e4a31ccef31fb25c447c845ff95a627a4566400d903a473432d800d0fe914c676b827f19ba581c739426584ca3b42297c5250de24cc2265cf7d23d110e63ca853088031e5407e43af88020ebc753440187620ef484f435f8536259c41b43518b121ebcb9240b794d2279453040af80524a5460483cb015e49bc0148245286a02dc02f874d06a210041ff88f90e3a1e4c6824351a9a60d3e9258018816f02dc60483cb015e49bc0148245286a25d420082311b5623e205bc34f015e49bc014824529a6492c1af924b12860d4405b435fa4de5e1c9378c1b28b10d46a2c819b019a08c21a7c0af24de0202057c02905be4acc05742df80520f2c04740af8052023ca698019122a492c0148943015e15bc43a86b925d24a5444595ed08026044a1a844d048a18e43ca852f087233c41a781c0815f534c044801907562454925802912860b7c987884106a2179c7c784cb1a2a18042ff97830d5a080493490c903b61ffc3ef827d122a02bc40c986b000a0d7c50440afa52a250c3f780af13420c540e643518032534c92d8915249600a447c92952bda1004c089757040227fcbc142dfa9a6006448a924b0052506c16f844d286a17443a6835111f24a542004351a9a600a4356924b252a1ee40f442dfa9a60064925802912860b7c2f381550bc2102c7c786bf252a06a44e385ff17ee1b1a16fc01929a6245492580290d560b7c94a83511342222c68d8cde8d57534c00c884124b65e0c352c2012ead1a2e7899835216118e62f382e30d7e20b415b840b0cd631a2264c3710991033631a8fcf0c72270a065c1c30346032c0668f4d030119eeb088d25231d197e35c86768cab004400d81f313291916310878528491526aec85488c6f01141ef8d3d0a4118ce1078a928c631bfc549462f8b123a1a316c8a521265cca315ccff0a4117d6a5296108bd7083c1068e5e8ba71c3445f45c38cbe32ba2dec4fd2f6d165e35e9680844309dcaea803503be1fdc3fe87fb238a236c46982211eb636247af422184ee165c836822120d1165e7b882f30d160ca22b5c2a520be362a2b2cfd71fb63bccaa18f90829f357c13e814e8a63265c380434185a6172c4c783410ea26062288c511064e14c22a3c21f081225b445445318a622a542778a8e8a634d4c288c51114c1144e30691848a23144427a8a948a231444be68a8e8a2313c4530435186a2020226fd36d2c4e4d62264c5012771128628c897123e9123e3bd85d32865122e54a8a8d0ae22a0a244d42123622742242c901196111feb818a5a88b70ca47448c1905e653aa096c12d2261103e3c08e5d158e3b821f3c40f07cd1156b99924327dd11262b78b0f1a0d10ee3c493c684e72c247d3400984e60022219c71f0c05109e2b2864488471d5c6ae44118b1247e2201c01317f50fde2f48c0887bb1e1c3c143998d322c8a1cbc0912375010e021842684bf008c12f4395803a0e5a1c3c56908b50df644c893486bb01c44d942fd86ca14c217dc5f50be50a4e0df880e84e32c2430a424d8eaa144a11cc2bf12b9084e1d58b46838310ec7f441bb89a20ac45b4415d9f5a083c1008f84829f3f7485982711abd04d65848f0c825728240558a60823f526cba641198296242207dc4ef2d89033e5488a930b922a12052d74b12f501a618d946c80b32f74556401980d22bec02c8019287a0464244401980d204640e08ad515f6006457e805916021de44b080a5019e070c07d84e112aa055c99b81811096213c094812b11d6238c4918aaf13ee06cc57a974d0c921d3c31185bb0e623e2454e867915fe26bc37f82ab1ecd03ee08f80cf80d2046456a8afb142e4bec0348019142e029408c8ad515f62bf402c8b010ef213844aa8157266e5eac916892b1096213c198874f15ea23ac4718a9d0e6219244d786790dae16ec57f86ff19aa3fdc04084db28ee0c8433a83d9155e11ac18340a582322b54195806903822bec00c8afd00b22c043bc8961019e2bd431080a5142e030407d89550e524cdc91688511092213c3e98885115a491c9d8848b15ee32a49d88381111e0ddc1ba89b681f701a408c81c115aa2bec00c8afd122e564c4ec8213150d0296034811915aa2bec4b080a50346032c066939f09c23d347aa40a58386006403480cf15ea016457e811915aa2bec4b08235153a2a1c91580a51586469c48b885109c225544428157279206cc1ed8fca819f01640348afb01f6))) (q (ReplayFast.packedGroup 6 0x8e4bdb839d12361a4c87641ab9ad6034411b89430b221bc437586510bba38a4292869f0d3a166a0bec0d11ad6264a077c4750c8d035653d957f1411034607780d1062a0c2418e831b01aa1ec40be81ab015e06bc2f0845511ea2a420d7c019015e1bac3788d6b0b2217bc16185ab17ea50fc93784c708de06bc43341ab82fa035407780d1062a0c24a63834b063a35ac37586f10b22070460489c10bde360416185ab17ea0934a1f81ab0c5a131c5ce84751ae106ae5fa8501035507066b589430dd61bc40e0417d81de034418a8309063608fc4a180d50f6205f40e180190de21bac6b581c18382341c9ba41c381aa03443d88d6b01de08fc18d831d06120c540be90ed06961bac3788591181217bc6c08eaf0b562fd4654943f049a06be3168252835718941f481a3200610a20bed4c712861bac3788d6b0b22101c0578eaf035617bc02c85ab02fa29ac5428ac11d1220a4c1a80ab0492290a0d5c1c11a0e20ba077c0d501a21bac3788d6b048a00a40d58223064230840e18f4501de06bc417801884471bac6b5946901a2091401481ab04460f1cab983ab01ba03543d88d6b0d3e3084bc1825f2709088e34f86eb1ad651a406a8c210356034412283291ad600a4757967901ba1bac37886911826250c7c785f71a0e2d7c17993410082412c8818f2b21ce00c42098dc08357034412280d50f621bc42c885ef1b021c1411185ab0dd616444e088a90d3e3084159830f28c606aa159c0291ad63abc0be86eb11521bc433c8329243e2d8c1b142238b2217bc2d586eb138222a43788d8101a2091401480dd01aa1ec46b58679080e59e4c04869f184206ac187921f2d72088c74288170916097e22d882884472f844688d96835735ac87680291d5e1a7c2d586eb0de22fd4a1f832902ca559c12984751d123064414930124d505f66b58139a1da042e1da90da81ab35ac37886eb01a203542f0968d2cfe19ac7c7869f1a0e164408582450f8e04e42dd817c8273342c34e8139057505f6b46866b2c560244b3f82452cf2211412f8433061e186c15996b9270e05f4aec924d182614840208949002e20bc9e5939f2b262b7a0bec3250575042e3758d6b2d1a19ac08582bb033206a418484c282171bac6b583090d39035634f86eb1ad6164484982bb027226a437889c116d103463758d6b0b22034408580d52126135c15d410b9a6a08b435940d581a2178406a8d6b0dd6195408580af035605f415b91f301d208b440480c882fb08cc37885910dd6087c20485e10bca03546b5866b05163e3c69a8b692c5610cc00a80232db60ca4479817d0df106ae6b580d10dd6042c05782330de2164410f84090bc2179406a82350cf2005c417846908c219ac1458f8f08de58ac11197b71c0e4f2c4aa81ab091511866b580d10dd6178406a837717f9042e1b885e1084a035610f84090dd61bc46b585910b66341c116863c81a3087c2048d6b01a2035438d846081ab35ac11a821f0812164406a929529c65e4405794350216118606686ac81ab1644375821f081203442f085e50de208cc06a822d2fae1a5c35686650b6600744dc84612fae1784b0d80e91ad61a7c610862b065205dc23c93a7105e005a06ac0d11ad608cc2c886eb043e10242f085e50de21a7c4e180cd1842531c4d789c71a0e06a406a8ef70d1e1c5c4d883288e2f41246df468f88d20f4206ac6eb1ad6117c24f83c708ca3c8c210801881a3087c20486f11ad6164460489c1212617bc6c082330e7208c40cd81a901aa03447e4868f17ea1a7c19485051e9a2602347c30d060208e487694590d2519c6328967c8c8f35ac01b45e58d1e34d436a4449862a4bba1cfc9171712336c52e88391f1626fa1c4c6472abe556215cc6af1909044e0899296853f00d451642638b124ada0fec0c10c4247249b441e98c02194c44882b10891043e0e785ad125a17c4849837f19fa5a2c1c441018202043c9b7801d00361ec418e83230622164c2b0832705e214842f185e7271a07f476581e91b3107f60808323063a0bc4087936f064e148400e85930f620c449c686f4821f0c8c080831d0ac2157c08781cf1f1e0bc2087c10103fa08dc1168bb5021e1c5408085f30f160ab43a0831d0b260c9c2a18915085633120fec32302020c741734101853e00b419181fd02024dbc031862a82030c442b0832303fa36e41cf85e507560a7c3928263043e164c08093e3080e41dc86b80af18a1098e0fe856106220c8c6dc843c83fb0a7c2c9857b0b5a1c947d6871704c607f4776822d0572053c158874112e609fc8858f3120a244140b5851c85731c5c11685ad04c607f410f829f073e0eac18e83230b260ae415887308573073c2b0855f1f1e0eac15c91f3258243b4287867084c71c5c0f9832306220074131814f043e0e7c1d5829f0b2608b438e87318e8225cc080471d8e2e073c2b0855f073e3e3c19181f306220074131814f00360eac14f85ad25821b2c10f85930abe16e408084072bda3c8a38bc39f0b261a1a1cfc29f005a0c8c2c985ad073e03a411b936f2f0618aca74439f8be61e2c38e84e1073e0a7c18e8593021e5e0c28c8c6a873f17cc28792c128cd0a7e18e83230ac2157c0e7829f021e0c7419194e0857315842af81cf057200b4a70829f9f1e44c2087c3ab044a156c1d58c09075608942f9878b064e) (q (ReplayFast.packedGroup 6 0xb72131c109050907fe0c5912b0026449c0ff821f2be247143fb8d2504c507fe2c481fe850b1194890426393fe3af212fc59f077e1f32126c03b224a24548f741ffa2560a441a28013224e020475e81ff2022167c6a087cc83ff44ac00991272bb2443c6a58b1c83170bcc2c4824d1f6e07fc843810504be0a145598269283a19cc14c82a520220d140408ebd1942014c39a818b0fee087c4019581224e224496c81a701ba0eac907425f83fe421c1268fb700760bcc2c490cb04fa077c3fd88d32a8644948658105051205fc134865712a2448c1f88ebc83ff09347db809900760bcc2fd858904ee0bdc32d81df24fa1fdc3fd8801043e20744699543224a098c865825f192644843f98c1d196a4f0c2cc804d03fe4042131c17f0b12077c3fe88db1bc20a3c1a2832922461c945e982630d0a188c3bf86ce84bf09dc1268fb7007616240ef87fb11a6550c2339124849b09fc93e824d0566087c179825f056a0adc6c69086856f48bc14190cb0db6448a15ac8bb0ffa236c13f855102ca22ec3fe883b04fe0bcc392832902c20bcc84389e929aa0a0c14c82d921950ace948912084bf22ec3fb881d068a0d341a5831d062a432c12f8c272241097e13f922f210e03d48e68299053640442698d22849b09fc88b88ba828f02640a395f08493443c8938d4b0aa908e6999942325f1021e0438a6f21d9029e0538eae844711c47d640a7a1b63c941f990ef08e2118c7d680a721d501961e384bf00ca1aec49341c38e660ada0e0c4f5023d06bead68ae283571064a01417d84f609bc7d5411385120d52077c5eb16f1034637f8f1b087a2aea021c04303bd021e5328a690582299a036c5ff15e5009653a8b27163e351455140138026021c5394013810e03442c880131812538c057842b0bda4bbc00d850102260c343ce8bf4802703442c88397022600940d5801301a2021c0d08fc90d19004e2dd867901a201b40898d6b0b22021c96381ab2c2a06bc14a80ef02fa0e5c0099049123211640e0839b092a38c20e0cdb307a103be49f895712f203bc4a741af872e1a9c194845703423e4a0d5c11300da03442c88397010e19e40d58b2514ee2ca457087c5109623ac4e78b1b0e422b442e984e109ea13cc00c8b21302e10aa0d5cd6b21da044c0be806d01a216441cb8087258e19e42dd81ab0efe06bc37088ff10a64b5420b8ae30036267c18241af8d520adc5db41ab94ea2c4415c8ade8227021c068844880db0344043806d0642207a036c06d29c6044a036c0d10b220e5c0098087258e06ac14e846906ee11bc23a95dd130201b44a18b828227021cb2b80ae804b021c0688d6b0b220df4480401b86e22dda009cd6b01a2021c2c88013072e0df2009c01301a2044c18a82c4802706bc089801b004a008c009808701a235ac2c8967d258e240423f8d1d048906be04380d111f105f606880870be5044e0be8d6b00363abc08981c107a211a40d741c182fa4d4cbe68d6b022643b400d8eaf021649bc04380d10b2219e42dd85f10b5229ac5698af1038206e41c4943f0d5e2ba20e0ca6b15de2bac5698af3037207042b687ea8383444c5758ad315e605ac2b841af8a6643b423a8fad21b612bc875417d9ad643b4089802501a205f420381af1eee0dc42c897dd08d226d20d7c01b0357044c04380d1192d006e00d801307bd05f6089808701a202bc64b8d6b08de309400c4113810e03442d5868c81df1ac464240c58a8615143ab96d6810f194c12189430ca2199406285230b22021c6b5803701de0344327842507b60f2c28b840700de0eac11b82411c0e10ac270811304da05f47a4890117ae44e4a0d843b03564aec71d8bb9177d06ae8178823094d05f604380ef0e8610aa089d3e519a503be043834f1286194c3288665018a148c6838d6b010e034411b82410d0e03bc48085150d92496c420817d056a06648ed86a481df021c0628d6b046e1a1c12086530486250c32886650a46341c354803707964a5403780d10cf216ec876978301de1564089854b0336110448683fe8227544456a8a872c2a0e2466d8c5d1a86305a077c6530ca219940688591064e0c843534087928603442c881c308d2031432986510cca0f1c6b58371010e1a9c2378543035e09041e6852307560c84089882f01de341a089c90122722ffc14c9733204646048a78bbd0bb103be35480c51ad6164432986510cca03440e186a7061a0c841218943035611a423a83c706ee044c1b8808708de150c0d78241046e19e42dd80ef136e07020e1c65308de150c0d781ab018a35ac1208237078e090c4a186510cca148c2ef80d10b2219e42dd8713130e0c9c18886a906460dc423a913108d2021c1bb8113038226dc6cf895f0d9507067038c2b071212641cf41af88de03440628d6b046e04fc12086530a8606bc10b81c110ce0dc428a41c1a27244c420b8f770d462ffc9cf41af848603146b582411c0e08dc0d587dd0d5204fc2a481e10756034433c85bb21da105c2a784a715ce3ddc1c480bf0e96048c5909899082643ca0d5c0d102fb16441cb40ef9ad643b406283cd01a25cccbab40c58ca603446b585910be24b3c17d85a90b5611bc1208543018a0e5c15b40c59202031430840d18d3e35ac06885e9046e1bac2ee81ab0fba05f460489430b221bc432880ef048216cc332846f08d2) (ReplayFast.packedGroup 6 0x5fc67f80e90b62600406592d8829b01241478103068a11d493a8cd52d4d009600693ef068a0a3c024822b004a0aac67f82350aae11d4abc81cc804b00349f7828f08d60d148d982e90d9a3a0423a8471004a053432c821b043a10c47a84025a322084476b400d801a22943dc8d4e801b538cb9981e90b26009410f82370c5a12fc52f81e521da029c00641e5841a09f4aea4025a9c65ccc13181e90b26004c9b787b12bb2019c012843d05aa42d41be85f70c7e07941068ecf1cb63a8c36d89e083cb538c75790ed014e0a7a012d36f00ce16b40748cff0225005e07f846b22fd00361b880168017062c00580470492062c00594e30049002e006821f0016229400993df04c657541068aec801700340c5800b03d64fbc116821f03c907ae73982111fb1079610e821b27de07ac0f28ed70b2a57541368275049a3a8a0f2c21b27de08448c8859503ca09b413a90af049b0a941cb905f196d086e9aa918e83d709fc0f2d27d1ea1002e006821f0316004c00580f12e9e27c40f282031dae09fcaea41e5a05209fc93e8efe801716b41168593043e102411b92c7212612fc37b875b0e3607ac0098593258e1b348d48bd5218609345bd91a903be1ffc3ef87f7238a0794858903b236a17ec005821a83cb430c12691a913be0792126cf911fb649f477941eb854a2c0cac140f58d1642c4208903a801b062c00694e3049600964ff8d4e801b062c8d4800d2bb200947398f911f8a083410880551f5a3f6407680131fb63bcc7d190c31fba4bdc04c87f70ff630744698fd308c61592012c02503d203b407a41e9914a004c12640f5804a57648d481e5002603d413a8ea3042242ba07ac013043a3d44aec81eb0ffe1fec3e488d302c203d40f441eba5ee36448c741e98132004c0f48ed31daa36440f587f6843b41ac1088e9283d7026400981e91da63b1c1ab859d295219842348ecc83d30844a6d915083cb46a48c98ed720de45547b090b3218602641ab805529e24bda012d1a90cf209fc2c6802503ca0d1445d87f70ffe1ff43fd881d0f92236c46981611a1e0a64a9482ee82c342c4345903b1e261044629863f02c10796aec81e1011622943ee82970b264dbc3d887672b36004400e8e1907b62a5c0918ab0804b163413f86792bb246a404580ed114a164c2d6936f0f62098c074804d003a0ac40f2825b0af232bc45d85f70ffa04fc41d9291062a0c8419180250c7e224449381e9145a26e4967882f1cde0eaca8f8ecc804b1ec414c936f009a16ec96390931e72091436694672f3a0eac30180dd2d720f6cb9a80251d5e575478a82d883cb0ac42c985bb03c64b1ca33882d04a1078e328865316d103b61a282831ce100360c591a927de5ccc009974f01e203b400a82b7043a3a0c7498ed703d6396caea85fb01322dec0ef81e303ca1fdc00691c505663a8a10ec0f12e665d3c9f7801323522dec10181df1fea40a477f87f70ffe1ff42fd8099238a1f7c46d821d05e609a47ff80f5236909a61418ab30eca48bc1348891056a54ac43a42b781e24fbc00982b681e30b0c73940ed81da4fbc00980f1056f09fc67442b38506363c10e40f1ae664fbc366974f002646a407882b282c3037496c40f196f6080c0ef8ff520523bfc3fb85fb01320584a4e91c5251e3ffc32b80f085673a4c76b8e5b0bf6026497b8161293a1fdc9478ea30cae4714078c0f105064e4c10e40ed83165ccc9f7859301da0aca15ac203203d03b69f78653053a5cccba783450b26004c8d4808b13f60bc414c826d061a0a0c4a98323056a3a5415b959b1c1217dc15c80190d160b047418e731d263b5c7638e5b01ea2dec1ab85a5013203b2160c2c10587080c7c042c1a4f203d49478f608573101c20f85431eed0ade2c9834505e2254c328829d112239944dc81990352124c2a58441169e19041fe42b58b2616a42ef945d17ea32241bf81a908050ace1a292d90bda5c0c17785a91cc90a1600983d684c744cc879424d9dae083487a424b808e092602f83de8317062c82a41ff86760b720c5d12904923af40ff818b1e6e530c8e287f725ee09b431b42499e6e00d40ff818b0b12530c8e287f71a4a13e40ed92f7224e4044106826d002616b486584bd020a0a943b281f9068a362a0ffcfb703fe449c1248ebd042234943ff87bd031617ec3fb91c5043a001c08d912283ff062c009912b03fe22ea124c9ff1f6e00fc0c58589219609ec0ef81ff8fee4714a618f3683173cdc17985fb007602640c5912b0026449c0ff90cb041e58443fb87ff0ffa1fec8e287c91076234c10d821f04920a34843826f04960cec159424b852a026401d824b29465052124c18b2256004c89381ff2196083cb0887ff0fbe00ec17985891f6e09ec124824d210e310407891e2849b09ec90b4249850a062c89580990026449c0ff90cb041e58443ff87c91f6e09343a185fb0fee471410d821f0ffa20ec3de803b05e60594194828b210e0adc131829b056a0b2480885b70491098e8438013224e432c1078262856f3edc84390cb04f6004c89382b385661b7489142b585320a6c80894ef26e6443c6898ebc8567449c10782d704920a6414d94ef20210a160c5912b0132004c89381ff2196083cb0887ff0f923edc126874309c209ec2fd87f7238a086c01d85890676090418a8bb11522188c32188c50da6))))) (q (q (q (ReplayFast.packedGroup 6 0xf46ac40d19cb63b5474980990355032e0e4824328b217ca062c08124d9022e54f8020810b06cc67f82ff0579020e30a83bb096d019e0bf823c80cb0e645ad4063931223dc72b4061ae0a1922017c5012681009634f899c803f17242e68a92801f49a40099746801b55ec35f801328cd00260c5800b001200bc23a801f08e211ac0128631001a538c00740258d9a009200fc46b08ea00348bb91870cb2018400f84710d9a0192030c00d08ea11ac3dc828f0b7203b441f84512d762e8a017c18b001600240068061005e0a3c3dc9183230a0f5c2be85b708ea461c1a280e92bb24f0492e821f08e233fc11090aa805f062c005800900c2018c1e4802e80c7062c0058009001a43b423a847108d624ea030c00d079a0184238846b001d0186030806700c633fc147852080c300341e68ecf006a01846b5866f08d65f5c8c390ab11de45da030c00d079a3b3c01a859300925f5c9b781ef0d7e087c8c2888d0b12024c0ed90670fee17ec0c2402f8f720f5a012c01f1e35003623a8025001a1b3478d8593258e08dc09f975708e2032a012c00d0d9a07a2006c00d07562a4c238846b2f6e16e4129401f8b264b3a00bc5930be10036006846b0f720124238802515265edc00b817902a6007c1eb85ad0c32251c67f401fb04a094a00bc049001a11c43dc828f08d611d40128a93005e5edc08181cf11a2044c501801707ae094a00bd7b7039e164c2d695a7003e005a017c1cf25825efcbcb89a50b26043a012c00d005e2a4c024828f025e044c46885b700d611d423581cf004a140c2ab8375068e0532017c5b700d60124006828f039e05e492689b1180646ca012c5b730d2497c926400d88ea003454980250dfd003623a863108d611c423a81cf0b2616b401781732b4e0032017c5ad0b2611ac2388475039e0124089802f2b4e26e40cb81a102061514368806104a62a5400b8371242209aa030c1cf0b5a26e451e8399258d00be23a846b08e2003200fc04106e2256a00bc0832319003654985b901965e74bdf8253152a0dc42f484e9150e624c54840098016062c004800d002e409423a90290dae409c235901f0cb23bfcb0887fd11b648142389022802f11d4006801f002e0a3c144802f232643d4859829b08d604248bf402f851e0a24136858300c2196432d802e80c33c6ca6b4017803e018436b8337002d020e856827703b1005e2358475002e0d140408e5b1d9a3b54b0886590ffa236c23892051da1005e235800d0dfe2aec238827d21d643bc79290f30cb2005a030c01f08ea00340418f1b00c211c48c64083868a097c0408ed680c311d400f8061066e3b5a030c47508d645fc1ad9193003e167c0248f6120de584420d80832e221fdc1d583b301ba52a48aa88c9128201846e3402f88d642a200fc00d231e11d48c8906b1eba58443fd88d32a863132004c18b001211d48c340098316002c004801f08d619e48c2845108e245dc8c0872d032600ec7ac401f851e00340248105230646142bf8471025e46040b28f5910ce1cb401d851d20cd005e2fa9204801319e40c5800b001a002414486ff1e36359487640098cf2062c005800d01a2062c005826d001a0024000803b1e4a3bfc7898f5d0536474c40281f0801342ac136858d03ba1fdc006918320420024876400d801a09b414782950512538c00b902121da3b3c8c390ab006a0a6cab580ff08d645da00bd4e3002e021414e86cd08d600bc00f858d21160772042c0851d5e3a0c7518ec71cb60a6c01d96f110ee53f2042c085006a16340ee87ff0f7a022ca0c901c811716340ee87fd1076236c3ff87bd01165064ab0909681171634a50907a810b1b6c8048eaf02160f8200bd4e321ea3b5c81490b3006a0a6c00b86cd053a45540d29418802f005c1af4065a30e46048c28f590862419a012c0650539003e8768013127500362c9800d08e216ec0248013004a08dc11989af15223ce400782311a3a06a4082812d087a2a0c5d389691759009600994e308e216ec0248025048608fc0f3935b152210f43ed8bac804b11ac2388013004a044c21e8a7c804b004c063830f0c7e194c3288217183e43cc8758f2521ea43bc21e8668801f040c062854326c24fdc0428b8a801b003437781e8801b0d14a718049001a079c124400d9ad601242358593128607a40f5822f049a05fc0bc93611ece594c412815308a2347412985e925b1002e0c5800b001a0094a7185931ad60a3c23581e519d2022c1a281e90dde07ac0078249045e093614781e904761bbc02492d91a3a008c6448f6684930b9cb8182bc84771bbc1a2916112fe0ca2007c00d004a538c0f281e903d61bbc74a974f051e11ac6b58593009205fc0b9817926c23d9cb2982bd02a65c0c1178d1d064e031c2f485dd0d6a003c132872d056a01648118b930d0642b2117cd6b0ec2194433b8d3525b107ae37786f7051e538c024810503ce078c5b492d9045e044c67f82a71ecd07a614788ca83cb0034147846b004a35ac2c981cf0b5a079452f92cf04760a94156896f0c3216b40e7828f01d221fc3298345112233fc4c3830283cb009400686190b5a073c1478d6b0b2603a41a280ed19fe0536024810308e238746de832881975edc9fa8a5e804b00944ff800c804b00341478f67001a4fbc155800d27de009459a80ed051e0d1404582f1029a) (q (ReplayFast.packedGroup 6 0x291452c84df14ad01eebbe92d080af3f5c8c6917900ab16341fd404f8b1a18ba026c3e31fb1011e00590c31ed900e6b2884d0806b1ac4460400f84023a2a003c039009a00d42708007008e08d411f800f009e062c06580550776094c75b88452559015692d8768809f00e4026800f008e01bc12180071ede51f42f98013046a5c0c25f85932efa265cc0494670be6156c20584bf08be04da01cc04700de090c0268a91001e001c2f980130b7608d411f970301ba0afcb3c804f06ca12fc2ad85932efa0024b91845f2a8e60241298599172e461c8108f591faa2d7401c827f0bae036a027c243001e011c003803509c2013411f82bf0be659e475b818b0776496c25c404d806a1384007804700de001c2dd8235047e0e2c0279733300a1d8c0e48055041a013202ac00b06ca01bc106962c809f002c1b2803509c2090c007804700de001c2f985bb046a08fc15f9679009a0eec45098051d290136027804d0c46301c48b8c10809f090c660903e809b2b4cb8a87a6806b00d40058365122a10ac00c403581ba003c023806f047e001c2dd801304862a4402684bf0ab6164cbbe9809046a2e5c02795470b320d9400492772e46015401a8f611ab63f7201ac0dd008e001c121800f009a156c25f9723006a1634a7c40559eb6463481180391fad013e288918d20461634a7f404d922a013a003c0072e8e062c0238235001e037402a83bd00ae2e54a9e89f30fc65c3c0268d47004e48f44e981231799015e023821100ab001cba3818b008e01bc06e985f00ae5ca4c028ebb00a9015e003985f009f12e40c54007808e015c003836500123f6403791a9001604bc3ff87df08c645ec07b846f182a46d2003c047000e34943ff87bd0b060374a9e8365001608d40138053230a046c03d40078afa001c203807b008e090c1b2800b1522183402b8235047e003c06e807f17762e544a287d9241e1f8c193804f1ad22cba03fc3bf08c645dc3d4846f230d01ee1b28009008e0374a9e8fc5300a3e047ea83bf0fc5001e023806f06ca00248d4800b01ba01fc7798d2501d61ffc00387bd00f60efc7ea407f808e0d9400580dd00fe3494a9e87ff1e8e1ef4c028eff00a6046c7ac407f80ae011c0378365001246a40238d250ffe1f2400c841f0161015e023800f06ca08fc11a800900de49dc121800b15224d6c5428a6114f62a0c5478623265e0efc91640559eba03fc8354047818a015400580dd008e396c02b97111d25015e02a800b0486011c5488e5b001e00247398235047e03140c580dd1da6156c00984bf0b26551cbbe8e831dae3b1c2cc980900ae2e5c01cc0390b1a04cc68196252b3a5e4c9978bbe808f0344014805503160314005800901ba011c7af918f1fb651342c1816b1a06462c20f9168808f034401480550316031400580dd0226107c0238f5d1a66459a023c57d01a201540c58113083e003c0048e850052011c062800b23ca1fec469812d1e9e01fc8fe412d80aa002c004818b1d0a47943ff87c901a2044c20f80c50161044e0148055018a002c00480dd022604b47ad971120d104b602a80090016031401480dd0c720154004800b018a00a408982431522002c007800903163a148f287ff0f92037448e8029008e01fe11f8c350496582c1ef8f2500fe01740968e41003d044e06e8f5d231235547ec40d18032031602a800b001e00240c584071d0a0344a6994d10af61654062846310ce076c3fe87f911b61e8c089814d2312512c2d7918d027e0e120a6c41b1eba3d8481586d705d5044e005818b018a118c288918a818b062c203800f29a21654004847b0316101c00794d10abe16542bd94d300123a1400581db018a3f6c7ea8fd91fba3f4c1c8920d1f8903163fe88db047e101c0899177230e23f4617827f2e72376c25a83fb0e4a05941fe8f1b018a147a089c7f90f461ff446d811322fa45ec8bf86d704fe1a2409fc5510c1a354a089c00f01ee309c6f38c3521e9034602a818b0016002473985111da2118c766846f06723b5a02ac05501a20d94925800f2c1630d411a813f080e044c1b297831a8e39243fc87a306ca00a4c2f845324b504fe1b2800f2c1630d411a84070052392c6a7811380be49344e9950681a301540148365001e12e461a823f1a9e5d1cc028d4b01a20dbcba440d181ba3c9407f904480ff4ab44c5943680ab03740684027a2a65764813400f804e0eac06e8235001e044c1b2800b00fe3f6c73985890fc6483c7c080552bb23f1203fc11306ca002c013800f23520eac12180dd027e12fc0a6807f025d05360138235027e57640898243097e0d94005800f23520eac7698ecf1d0631cca738ed70d9a1b746ff8eae827f044c1b2800b004e037409f8ed51cb658443ff87c9123a3b442318ecd25220a1476b413f8756037409f8b7b1d3104fe0138284825f076c33d8dc28227009c11a800f0226062c1d5970f025e576407893ef199e004c674412f804e0f42089c18b004e0eac09788192bb2333c1e980132191003e1d5810f03165fc4013810f001e02240c58235047e5c0c1c583ab0486044c492812f06d621843e5813f2e664fbc17886f70dde0f44124810516d210dc05889da827f0eacb87412f804e003c0c583ab01ba48d43f18d4682272334290410f86ca0022084c36524d2161c2c08013231d040e0098f6081ff) (ReplayFast.packedGroup 6 0xd94044823700523b5c8c980772dc257642469028806f0224014803700d6004c76b8c9b00ed037606e802880d70d94035403786ca00dc035c089046e00a46a0803b0c7e01ac06e821b083203d630985fb043903762c7863f2bfa36943fc918f023a454a035c58f070257649f795fd1b4a1fe48c78027b0c6009a01bc365006e17a4035403786ca0224014808d006e10647d04037a5420d9433c8037011a03741d5955304ee040c07a8b671ffd03d613680f52c0d040e136808919ba14c407ac1050552078a06ec089046e5764450408d806e163c014803b011208dc31f808d06d65c3cba4885b04ee234c06e87b1054a03d206ed74f23f227c2046c03706ca0224014841924920234ba79516811b245420382370a922cd42e88890806f0d9401b80898486037404694e30026022422e8c0881d718fc7ed91f91f21022604694e30112062c31f810301d643ccbc186130bf64112075c08d29c6062c11b844d07ee03ac36d827d15265d241008d4682070234a71818b21da03ac13e925b2e9103ae04694e3031608dc2268013219256ac814408d93fe090c04680dd8756023a062c029083237b41dc9184811b08dc31f8029011a03141b2858f083237b4bc1820f1c921fe43d180dc818b023431f80290316002c06290f107e600ec8f290ef0ff211bc3d18f1b0a990316046800b03164774288881115263c6c23780c510cd023611b863f005200ec046800b01d641b4835858323ca093c41a40eb81d62ecc8c740eb8b0657f43fd87f911a61e8c8fc80ddaa1e20cc013408d8b1e0dac430885b1002234c04691f9231e43cc10791e4811b41aca89904480ef18fc8c98ed727fe41ba035c23707ee062c0358037068a01dc92582e704da4a8203bc3f700d600dc1a289430dde224432887910c022614173828f19c101ae2f187910bba0fdc009926912861afc4c982bf05c60b84328897f112245844dc938d04760594a31806b066a152430089851be219b495790a703523202035c18b128600a41d088a100d636d44578093080e2db2035d24b084a4392014c0291ec201dc03580811cb602347ac80dd1eba4a34474820f025a0ee43a68f25196e1ee414889031de61fb478940dd8052040a046c0291ec2044c035951700d60ee47ac4081805203ac7b0402980ee01ac1b280890cf200a472d808104da09f481586ab1e4a0414559808d10c220040f18f51025d02360148e5b011a01aa040c0291cb601ac04087ff10be0236af78f58810355b4035407781023d84046806b0b1e0d94044811b1cb6048c09b8133041a22047a387ff2bb21ef477f805310b201dc1d5964f01ba17cc12286cd03fd04de0468007026d048e00380811ec209f40468136823702047b08029805209f44ff8f24805300a4047836d00d500a67ac806b005227fc7ae8f25041e4b8a040c081000e046c0468123048a04b47ae8d6b089a35ba096c20f0665048e25c806a810301ac1b289150e8601ac08d8407015e3d7409183ab025a020408d4123800e02340918137a5b23c92091c06b06ca046c20380af1eba163c044820f03b61fe43d181231dfe114c7ac412380d60d947af811b080e02bc04695d91a96251208dce5b01d73d6409f814c811b01ac1b280891eb204dc7a383ad296221843df80eb011a396c09f9518811b01ac0468ef31eb204dc7a383ad0fda3c4c075866b29622184400858f06ca022408d8f251ad60a1c0ed83cf11d255f484e8e60823703ac0468ef31eb201ac09b8f47075a61ac107811281d701ac7ac81371e8e0eb40468ef3199e3d82046cf5900d604dc7a383ad043e046c075808d1ec26294a8e8f2501da1aaa046c0eb026e02340098122811b087c09b8f47023601ac1b2808c81d7087c09b8f47023601ac1b280eb027e396c046c04500be023400983ce827f01bc1068f511ad63c92075cf5900d604dc7a383ad06ca3d8409f8e5b02aa0f447a8961f01d504fe09b8f47043e1ee408dcf591dfe046c101813f1add046e03583ad023504de09b815302ab3c940358f591cb608344d54153826e3c947ac806b02a63d741078b8082a704dc792821f081201ac2d59597015e0f2c21f863b080e0fac2978cbb1ec104de09b808181020afc1994137826e3d640358e5b0776163c6b18eff0b6e49740a68f510d1a1aac9f1414d935601aa09bcf5900d60d9409b8d6b1eba0ee40a68f5107b22a120a6c06b1ad63d741dc86cd06ca02240aa91b31dfe23a4a7341379eb23d8409b813f93fe396a09bc06b0d9a0eec69586631dfe497478941338762095a096cb731e49048e03583651a963d1c0448e5b2a321efc43094b0823707b4589880681d701ac33182031e2603b477f406b9eb20024779806b1ec2002c79b80eb0d9a1b5c7ae94e3053a396c517886c81d73d7c0048ef300d63d840058d7920561ff446d8c271eae3cdc2a8872d08c63d6a035c01300123bcc08d8f5d1e6e00247798f5904ea3c4c03583bf0766396c9068f4680d719ac0e885831e6e16540048ef3007e002c1cb828b08d21b34133962b01d63684a738de70b32167477f8f2513863d1c03595a325ba1bcc3768d0706d1046e08d80eb1e6d046e00594b50b06044e0098f5c81d703dc2348f5681b70d9400540d386ca002c12940d182ae1d74a0881992bf1032e0db81bd16a5031636e91888163034c404407f9456))) (q (ReplayFast.packedGroup 6 0x250c21c426792861002131c00725b1097e0038c5684b7250c25042599286145a07ec94301f9031e00380c684af250c2934251928635b2127c9430b85093600385588497001c64f4249800e33b2122c9431911090e0038e068483001c527423f800e096211ec007059508ee0038a34846f250c1c3423592863812117c9431335049e4a181268443250c34a421d9286387210dc0071951085e00392b28403001c2a741ff92861c6a0f8c007198d07be4a18c4483db250c7c741eb928625c20f3c007104107964a189c282bf250c0af41e3928626c20eec9431359076600396e283a3250c4be41cf928625920e6c943282107264a186d48357001c12241a5800e07320cac0071441064e0038920830b001c497417d800e28320b4c0071481059e0038a1082c3250c2bc4155800e28ea0a9c007143105460038a48829b001c512413f800e291209bc007146504ce0038a14825f001c528412d800e2822091c007141504860038a26823b001c50f411b800e286a089c007141d040e0038a228203001c51440f9800e281a07ac007142503ce0038a4a81e3001c52940ed800e2952075c0071439032e0038a4c815b0dc400c405584fe015204fc2112211023e13f90d6811b424c009810080c7161c031400f9cfe004c807800f1d71014e0298b16811305f46fd407d8506355a03bc0110be501b68858277210501ae166912c80c30ebc8479085076e3a7a02bc1bf01964d4c6384053802630a2028c1b92aca137c2098ca6808f0dc40c5403b93ba2b6a01bc06d14d5009e04c84190b0e05a45b64023837a018200bc007011d00460138013005200dc01d8b7b001657f43ff87c900221444023816b298a41bc13f8d86802300a401b800b004e004c5bd95fd0ff6234c004818b0112008c31f918b1da23f5c83491f900220eac03b807c8023008c8c580290c7e00dc005802700262decafe87fb11a6002483491f9080e3f5c0448ed1031608dc664801126de408c029801700ee547c8774017804e00dc00580090026008ca25863f16f600a4afe87fb11a6462c5e091650316005c3668057004e022401186510242233a00bc0270026008c8c6918b005200dc0058b7b2bfa1fdc0c5803b0c7e0a7400b8a93229e16641ab90690bf658042ba4047804e062ca7180092352002c011863f1fae3f6c2668fdc8047022401184e1004e090c31f8029002600dc01d8b7b0316002c00481db1fb639cc7ee87f70ffe1fec8e287c911a62f042318fd31faa0d6c32c83f11f2203ac12086530bf60264af894c30fea15d43958727008e02ac0708051165a48dc2828bc502a22f0a028c6272c06567c42485a31185011e518852d0159008e044802309c2009c0148013007e011c0468e2b1daa464c01b8b7b1176062c00587f70ffe107c8e291c711121f248b489f506b214ac04d80e101be059c02887b3032a41b445388871086367494994df013e17f40359666811b011c01480230c7e00dc0c5800b083e20d42fc85fb20c501ae9c5922901f252b2028c05101e61e7a023c0190047009c0118ed50052004c8c98b7b006e09fc45d800b0ffe1f7c00280ab13a9008e01380290832062c009802320de118c9489064804716240148419001600fc0ed87f7238a530c179806b004e194c3288241080e002c009811509c20c8491b80471eda252c9ef827f004634ec4458c8280d700a420c800b048604aa013c0270c7e463c83585fb011200dc769818b0016311cc574027806e00240148037001616ec2c195fd0ff21e8c0c58089004e18fc0468e731faa0efc9fd806b01d90236014802701e2106c2c18037001657f40c58089011a3b442318ecd08de309c76b408d81e202341df80f1006e062c433846308de1352046c0370016062c2dd808d004d03c601480370016160cafe87f90f461fec4698089004e18fc41a91f90aa63a4c2ea83bf20cd0236035808c804f00dc00585830c7e46140148237011200ec76a83bf23ca0c5c01387f881db0d940048fac811b160c03ec11500522dbc74c80ab06ba09ec9ef83f308de43ba035c0290c7e58443fc87a30b1217542a988350ffe1ef401b80090076023403596ad00fa02ac1ae408d805258443fc87a30b12022411b863f1ce63f6418b88331f8a57647c0407780d600dc00580292c221ff446d8589057e062c4a1859300ee023436685e90bba1bbc7068ba306460b944488bd9177626e45e883211aea29aa046c077011a00dc00580292c221fdc40e8089068a0bc417782830532343c751408d80d600dc005802900760d4203bc013006e002c01496110ffe1ef40c580891dae01dc14e8d7322a901de2f48a8480d700dc00580292c221ffc3de808904fe09d403b80131dae27340358053205101de01b800b005258443fc87a30b12062c11b863f011a576403b88330a9a40a47ff86cd01bb16541cb408d806e002c01496110ff21e8c2c4818b0c7e01ac5238077809a4644540859530020e5a035c7fb11a61ffc3e48029007608dc0768160806f00a401d8089046e18fc1b2806b006e4fbc10d95d90832352c07a4037805232b40358037011208dc8c78fdb1daa0ef406e951d04da09ec87995d9068a2034813406b80ee0234035407780d600dc1b28089046e00a403b81030832588462a95d901e1040e75495d92e9d01de1b28089005232b47d0406b8026) (q (ReplayFast.packedGroup 6 0x185c46b885f06ce002a10ccab7157612ac5958ba91746139c1b88bab0432583a179c31715562adc55d82cb157a13bc00c8a7d295626449a38ab085bb4a6c009979c85972adc11992fb15550aee28c88d885730c9c0f78b3e84af01c4165424581561c2210cc5470d42095a0c0c181129a1362090c121066e4ccc5a1408981123aba0e8ceaf0112005a0dbd7c924c2109c0e841438286137a074c1a901d20aea067c5cf019d062e6bf847a8133188c7cc403fa8365942002c08919b2022486c86ff0756001401f8633226900fe002808907560f248c39183229a3f5401f82b8800b00147ee808921b20eac04c820f07f102667ec8005811200fc02790d90dfe0eac04c83650c66077c3ff87fd0fbe227446d80050966002c8c882dd26f6154204cc03f21b21bfc55d8297009e077c9f187f70ffe471c3ef889d2a5a12c42418633228244bc73784b50632447415a8f3e811306dc1d583a11e5e3eb4037818b296221844008857238a22ec9f1904f232609b4044809907620bcc1848245043106de1d5806f031652c4430880107423eb40db88bb27c609b41d78f2d22123ec482687a105e60ec610b95b2875f0e8414d41b7875601bc0c594b110b6234c0db83af082241121d7c06f03160d94bc141b780de062c1b29783075e0814037818b075652c443087cb10ae471482281b700510ebe037891303150eb6af8831504890e861d5806f03165fc431b439f97363ef21cece5519910e5e11881aa819f007c1c540118022033a03fc01100fd07d600881f48477004411d408d802202321c8c01115dd01ee008807a815f0044057438b80222a42052c01101490e1e00883dc870b004461d437d802222aa063c011018d0dee00884be84930044124437980223ce21bbc0110ab5058e0088162869300441a443738022424a1b6c01119f10a8e00882a286d300445f141a78022069a1b1c01128f90d7e008887486bb004447c43598022377a1abc0112d810d4600892c6869f00442f64347802217ba19cc0110f3906560088194866f00445a443358022302a199c011190d0c960088b24825f0044097431780222ae2182c01116210bfe0088c9485f7004458c42f980222b7a17bc011164d0bd60088ca285d7310c1b88c4881ff186c3a040e19312216c46988610f96215c8e284190b0a47ac07f94c3298a1e64070940684c7004413140c18022030457142e985d25d6c17242e980ea0b2408e960901e90b9654193b7151d0b7e68c8d2e85b301d476c42d7a45a32aa16ac323223505260d28148859702f407342c980ea040a0cec1a50339088e00b8eae8317062c02aceaf21e6538c878857d001643b402a90f508de088c7d6896b2c460b24a7190f10ff21e8c17c920d21b50b267d685950d9a0b241cb8d7085931b342ca95b1072e41ea111d4e31a920156878800b21da1b5c02a90ef0e5a002433c8fad27be33ba02ac00b08c643ac02a8222858709fc7d642b588263dd2114d5f10eda20520dbd5f102ea24cc05f8229036e4e420ddc74d037501861378060855b0e0465c4245843e06aa11cc239044b0f6c9d341ef83d647d2095d5510921035e27880ab055a2422062c5cb273259243a89032813b1a643c5850681030c8c04083ab064e1a641cc809d0a322f9c83e82c324f60b9c062837b06f2156c25f81ef2836344415a847b11a20912062c6990a3249ec5f3878b18c61c4406b808d2ca5027600c812b018a02740c583bb24b5031600c80c5031504ae1938365003200a4005812a813b08940579234810f1d443d3408187560c9c34c878b2f3a1bf480087450d7e02742878cf3010e00640558080813b1a6437f822507561a643c586fd0d7e5e743a290010dfe143c67980af1d5e027476742c38646089434c878b09ba1bfa067c0750329029605280ce80a313ac02840d78d72035a02bc1bd00ad06ae00881aa8297157c0a540798ece108a019c03300f108de2b0823685830414262422f980208ba15cc20f07dd09666bd9552829715bc12c410d829a01d454a40c18c1a2b7a01ac035021a2b4c0a59237049a29a4327801901822b8c2878543029700d40868ad3089e2b6c31f878f0f262b8c57085c926a6093453484ed0182006428685f32311030607a860d01564f745414035a6a6113c56d82b90f1e2b8c385879315c21d5c3ba8ad70c4203d4060824d14d2052c01a844523d2127c55f8131065e1ac461842b9a46e29a4be68ae301ea2b5c2278adb01821c2c17a864f003100d62278adb0eea1e3c3c98ae315c21c2cb7d862101ea228c423888327620e04a0d8abf065e00d206ac0d5151d0ade11681ba81072c240418272856b11dc1aa847a83eb07d40d542b38a3611ea061c0c32f8505b60b682ad831a46fa14fc37300950586333871f02c108ee0378a9106864e7c9168851109e13843e9888511c62a2431089f7053e3ee411d85bb077e04dc1b88429266a0f5214fd39f0a221384bd493e7266627dc01883db053e2f649d38be4853f026c27288d507cd0a6e00994e3002202bc16f829b04da430c14ec6c10e910a6ea71818b002236bc05740a7af060f1c05342959922323c5ac8c8d161614ea143c04507bd0a162128a7f235d01fe11681aa800f001c03f40d192860342058c943016109ae4a1845881ab001c06a40cd92860332095c00702550166003805884d3) (ReplayFast.packedGroup 6 0x16b42d885b504d21b9a010c297029e0162000c021029a000418e80f4800304b4010814d00560064028811d000203e44e2832300b100860ca802b0032014408e800101f208f4010944901d50146be6814d24de00ac00c802101d6000407c805101e900ae068802b1caa0472015c02b01ea02749cf40d1832a00ac07a8787013a000407c802101d6040c06881d92d2605c40a697cd122e0472068c02b01a20c8c0a640d1820603d4000802101d603e40b8936c813b0084075800101f2139c276811d2f9a0532015c30902ce000407c831d029a4d0c068811c8043000407c802b029a027408e81950042048c311812d24de03d41269381131e183408185bd00310276015814d000203e404e80d10612059a068c7e5062a016204ec00101f24dec07a402b8056034400c402b800203e4be6823d023a1c540ca80210246188c04e831d020603d4b8c813306e20c8c0ec93b70402389c696960f0d8a0882010c02100560062010c021029a0346be6811d000203e41cc831d01ea0c8c0ec92fc805700840a68715063a03d40ca97cd013a040c08e934702a6264409640218042047427d81950056183400080f909ea462a015c021023a00040ca801909fa4fcc0a986212f6e072c08180f5049a263c0964021800203e49bd823301e900060ca8001004206049a9831b04860714193814d01ea047418781670e1a03ec00c934702a618842848785266e48b44288849110a230c06893a702360f6cc18402183020004193814d063603d49a98243023a06540918623266e176c42885050032221426493a72cb6054a000c001064e0532000c181032a00043068f45003100069a9811d01d6139438581c5032a008433c802b0f2a041cbe580010b765c2a083c0eb004219e40e281810e164d4c08e84e5005620b4089832f0f2a06543c2811b0d6e05f40c4851b06e2041a0c4c70b26a60474272802b004219e40e2832100b220b4089819500321224111417d8c361f9a015d353023a090c9b84001838a0604190805901d60084340867d26a6047427286cd0756064c0ca84830962225c44d88631ed621740be802b085a165c1c986c103121c1c000803d071a3d2a0c4c6790312118c233909104f23efa0c4cfe508d644f20bec3ab080e146c1b88367227900ae0a99353023a03ac0ca878500560062010d353023a1394010851b231500869a9811d09ca1c2c0108183032a1e14397890f108e4c2422288b90a6e090c0c48905038a060400c881302a6165c08d848702f907160c0819526a604743c2832100b2040c193814d0cfe071400c860d09de0734075870b10262b143bb81530306243c45c8847282e14dc98483db040211141c99681093a1d9c18941cda6a60474193814d038a006427781950c1a0c8402c81030cfe06041d596390a0a468c97986a7233e0dd42e59517227907167a28180830f146c0ab939d039906061048181063e05320c0c20b26a604cc08e832100b2065447088fb0302040c33f84ab0dca0b44096418191ce221445c8219030e08240e293530266065408e8785055a597c29b801909c21394075815701a2046c993815307d20602156c20911be23ac10c818326a604cc0ca811d0a6a129408d82ad003218348c5850513a203aa156c8dd107a239c423832100b203440759309088a47a4089898304470c2c0b34219a6a604cc08e8195043212ac25281030236082c47388b928b63e0c07580d1003108669a9811d1ac222dc471820b841204cc9a9811d032a08cc0968fdf0245082607a8327029a4d4c099811d06420164c3e922d20264e7c08184a50032139408d80d101d505f645686230466048a090c38b00323e2c306890f0e6d016602c82091555022603782ac80b30224be68abd062e022402c812102fa29949b68d09003214341b8939b08422ac41ed83e909be2ad202cca7d062e082c0be80892f9a06f419d805915760da496d9559131e30dc426861b070a202c03a94011376078405c839680b305f404497cd043224f442788e300b21cf415c80ab058e088c5a542c7a8c6022215cc20b0031088e0be8d090c1a5c8459f4219857e022419d800d058d082e0be81bd06760224be6820b25b61e4c18b878704324fcc9a28abd156a06ac53293e109bd086618b817d155a3394558420b8112395419d82f100b2088a104d26f011104869a9808982fa08640d5831b0242022455b81bf062e1e1418e8b4b0f8631245d893af2f6a4be4175961c82430864044831d180902260448219152d022618d82b9017e0c5c3118ab7037e1e1459597b502422cfc40d88e70cba48e4371864d0416082459e8abb05c6022215ccab7037e0c5c3c2942d275e29f2090c317156e22e444292f9285a138415c812116890866119821885730c745a0412182424e9c59f412187b60fa4090421995560b2c2708ab704320ae427382f3156e4dec55e42f3873202040f78c3c8573086416584e105e6020415c42f385e652ac16542f394ca0b2c55b82f3157a13bc00c42f3955608640688319062e2adc0df922d267a162c42894e1110a0bca18cc317156e24f49db88510b16221455682f38596138418b9347274e0f6c9998ab084330bcc193821915562adc8988a6525fa006210cc40705e62adc0df82cb15560c5c55d83270e4a1e14916933d0956213c4718219131e0d04633861d0b0a)))) (q (q (ReplayFast.packedGroup 6 0x1c5400c97bf09c200be29c88b324a651ec5344003805e2b6c17c803d00760d6400d80312d7200bc686853b116221f454180030c8a089c1ed80c50031000e02b8ae3007a00ec1ac801b00625ae40178d0d0a7622dc47187d11162227c45a886f1506025c05b97210b9a01d41e28419120e000c42b92a926b1025e01d8359003600c4b5c802f1a1a14ec45b87d1150600f412b809710c6215c00591850c1a614204bc38f10ca16845f8405783562a0c01d801b00625ae401e805706b200bc686853b116221f49d88ae3113e025c5ab935907b64604062851e812f2b8c385803b005e00c4686801b2d720d64541843f07b627748c2860d012d015e03a9440807b03b4097803b003600c40178d0d007a006428f860d233100f601780cb0062040401d835900365ae4686853b1162227c076935907b60314541403180ae0594017803b06b2006c541803101da032c12085371162227c01e80c307b60316b37800a8187101c38583ab26ae060c04b403d80760d6400d802f0062090429b88b311d603b4065811d05f100c617c802f00762a0cbe188b110fa227c01e80311932030c00c8b75044e322c06c863b12624ddc1878c6481873d1402b403d80ae00bc01d803d1e8a2dd201ec02f15b62a0c17c803b2f8622dc0df87d104ae0d6402b83ab018a00640058029007a030a062c03b1506101c38581bf0756059404b40c3a8b622c444f870b081a106425d9357158a561c3814057805e00ec1ac8a8300ae030c00c8b75001614dc45888b7113e1f4447180c5025e0bd417f81bf00ea02dc073840d031a4d5a062d7210c1a106405b80ec8187015c00d8165005e00ec5418407018a0a8c12097c30b9a01d445a88b7018621bc3e888e301760f1405b8c7f2e410316203805702ca00bc01d8359150614dc45a88b710de1f4447180c505fe326406585cd013601d405b80c3078a02ec2e040c5807608fc203805702ca000c01440b780ea038a001c03b06b214dc45b87d1116a21bc5418003025e0bd403a870b248e039c19980b9031a02fc05d84c1066a0f6c31d844307020f0c1e085c70b81000e01d83590a6e22dc47188b1113e2a0c2e68fdf2e42316431080b7030a03b4001815502a2026c3e091c71ed60f9425d8445088e03cc2dc89ae816f173462c861d0c4214dc45b88e30e0222d4437807501860f140c680bb09824efc438953280af006c0b2802f00760d64541813f00ae2bcc0fd8c6f0e1602dc2038096813717143048648812f002c014810916da025c04d84c0816f02dc1c840b380ea2b4a017c029005e06aa018c35905ea03b46078c4b2f8500be018802f268e00645f980b3020100be00d80312d72087c06284b500760d6429f88b110fa000406f8a6915c60be456b824526d200641ed8c79117a00bc5654031818a12d401d835900362a0c0b280310486061409780ed061e05a4196870d01f6101c9a3800302a21f0429f86212642218c8e388b118b222b43048605056a21f42df87f506c210ba07dc70d01f604ba018c165006212d41ac81bf0a7e22dc4718ae305f20c3c565870d02562b5c9a380fb81f60062095c1bf0c425094990813b11aa0ad2062c2f9007600040d583591c76031400c934715ad031601d80012f8622dc3e880e31506002c20c9184816f144c00c40b381da04bc918803a8157002c1b293d480e7187c3d287ad08961fc201dc01b15b900d617c803500362a0c57085cb06ae00ec56e800115ae382c0fe84e101560f6c9d380188077006c56e803b0032006c570835705f22a0c2e58243000202ac93f9319275e01cc54d40ab89e213bc534832715c501ce00080350076006400d8ae106ae0be454185cb04860304039976907264b2417791cf064e0f6c53484f1048a02acacc818d1e561d3c26096cc80e7030417c86070c162564000801b15c20d5c54185cb0486105c56c97c318b20314bdd86af116a22dc30f8327016e22543e884f1048a3c5c0558257032202ec039812b02d900ee00d8ae106ae0be454185cb048600d4264934b03563d1421f97bd0aee0f6c20b8ae3230a0a5435780b30dbe02dc393803a82470894999411d93a20062044ce0b2762022492340f5887e06aa078c00b083200a201ac2f90036005c256816300ee2a0c01a80f105b231d201ac01b15ba006c1ab8243002e12b40b180770a7e316445a875111f641fca1b80f51db1006e01a801b15a603d6541807501e900d601a8e55006a0be400d97cd1506006408e85bb0b9a04fc57980570ef218343948c6d28c62d4c0558c39275a13d43e787d3180e21ec47588e7083a192c1ed874f0ae635f4397411d80360be400c80352f9a048c09f8af3023a518c5a9412385f20064be68153024604745714123824604ccbe680ed00320be430680af1da9054e01a812305f2054c057946300320d94be68b610c1a3e820a9c1330245053600b8ed2806b00d4570411d8c1a0b3a01ac11d006904ce1b2985f003100d600d807702c60be476c8ad3095200d456c412d835601fc0fa8d3102c21b1a091c00b1505047600d8016823706ac10f8113a4fa416a00dc11300360062089d35300022fcc0144107882a0844207410386e24f5207cc32100b103ae1c994350355031611f8a83018a2b82068c2751d45033e36680ce813b2ccc727406d961201b2028d0d90586442a015c55d0ace) (q (ReplayFast.packedGroup 6 0x1e4c1ce88691252005401c409f80ee5edc08794e300f6027c8d4830d00ee0c8c13680890316538c36683770532102cb0a813d295e02a476782650d6902a603281d70ffa20ec16d8138813f01ec04dc10f012f4f7c02c407b8112043ca71809700b201ec1bd8ebe80f701ec04b80770dee043c2c9834706f6224c23d86c10c1e133c737407b812e01dc37786f7011201cc02c810f29c60dec03d8ebf0e8202a204bc07706f60d8c2c983230dee0d1c039807b061a2fd412882bf06ee0d941318231033627bc005825305c9022603b80730b26022404b86f701362bcc04f8363068e0dec0018893061a0c845fa80ab04a25edc06940ab80e60934382839109c24ea4306850109f60b5204fc09f013601dc04b86ef0dee01cc054c10f0b260d1c03d889316d20c0400a811106520acc1bf409f80ee025c37b80730b26098c1a38893250a0b9a04dc077012e1bbc087832306220164861922f00f62b2204bc077021e0084bce8fcf012e2bcc3c58323062239145b8409780e6043c1b28725006e022e0048058806f0084123803681130e44039837729c616ec04482bf06f6000c06d81372a822f34a1a826281132aa4542403786420c3401b4087a1b243b2039c59300260d1403b836304cd01864cc81aa80af24441c3836d193900ee7788cfe80470184294401f9d5e3cc488590d7013e3692008c0010076015c1d580770022007c18a81ab043e000c136802320d649f401440578756005c03b80a51da500f627f8c36807700ec1d58017007a232c757403b807a016401d97cd0022019400f8a9300ae000c000810d037a19fc039405780b200ec3cd806515265f34000810d039648dc270850d0242298201ec0590756005c01d97cd00ee0afc89882c50466029418486e9007a0044032810d152629ec545867f054100f613e827b1dca0e0c73b403b8756005c01d80cf00ee3b4c01e803b019e0eac00880650466015a01ec3ab0076033c03a913905d20eac01e40759792000a039c0870711019603a8000802300441c54057aeb6035201ec077029900ee1d58a9300ee005c1648325003e3b4a01ad19304fe39e2004c00927bd00c67608b04805f0bc489889728037006c1c58391094a000403a83050716000c00b832705ee0c8402c802f059a0b9c48b940509ca0bea00dc0010006006c01a82bf122e13843c4803128c202e419082e70282506c8f482ed05e2016400b8cff061e48fc9178bef2fc616dc73d86f303ca341c058403180060afc48b85330076086c01883270db100ee48b906109c6144403a8af30a162baa01ac003002e0c9c01a8019007600f448b90610a2201d4579403d8006005c01a801900760c9c01e82cd01f100f61be8a850a220efc98c403b864200ba01ac003064e005c2998321006200bc36c92fa8063146c0c3815703324ef2017ceaf061e5b7c610401b800614cc00b8253064e1ad400d832100b24bc4166934d25f600bc757401b8a66000c19386b5057e41849a68253127a213c471809b00060afc48b83270a66059400d802f81561b6200dc2bf0f121cf4a3080bb0b82002a001c03d007600040df802f0006006c01a815b15c600c456d82f909ca4be445888b710fa227c3e8808915ae3d1407a8b8514d100d601e803b000206fc0178359006a2a0c02b801916ea14f445b88e300ca2b8c17c80c12632022cb9085bb0cf22b4c24786ff2ed229a419082e680cb06fc5ba83590a7a22c443e801915b60be41138ad680af00ec00081bf005e0d64541805709c2019429e88b1116e21f43e8807305f2022456b4073837e02cc9238ad680cb015c28d84e1007a00ec00081bf005e0d6401a8a83085a06dc059853d116222dc44f87d111c6095c07380e3031a2b8c56d82f912b22b4c534829326ae026c2e6972101524e94302807307c9015e01a803d007600040178a8300ae06dc00b80b3035e3b4202bc03d000200bc00d8a8300ae005c059800b1da20d94b2b857680af00f4000802f007606bc17c823915ad00f601a80310a0200f402b86bd280a2df417382dc80af00c4280803b000206fc01783590006006c541815b09922b5c17c93a707b64ccc443887d0faa23749a7403d8062000c01a801b0d3e00f4081815a807b140435e943f2c1e2df41bd8cd4806300bc01d8019000206fc01e84ef05f20304018403d805e2b8a018c5db0e9e4c12017c001006a0c9c01d802f00620e6417f403180ca1e14040803101ae0062018c6990f16401412d8c6e805f00d4193803b00362a0cb5c83230622016417c80810d321e140178b5318c206b408c870f022a006415d963a805f1e140f7825b03d6138400c92f911624ebc41e887d044e04645a88b3716ae508431d8e451699000e000801b000600d419396b9005e00ec018803d00ae139c00c85192301015e00c8081012d00f6271803c805f00c425a800300360c9cb5c803b031a015c00c8a37005d015e01a8003064e020402b809784b62d4a02bc0350006020401d8327006202ec05e80bf031a006cb5c84e70a72332c45888b3015220f444f92530076139c00d83272d720c8c1888059022e015c4e58c610f564ddc38c937c80af096c01a40318036000c01a83272d7200ec0188adb0d321e2c802871500325efc270803d8a7222dc3e88bf301c900c601a800300360c9cb5c803b031a1a643c58adb200a) (ReplayFast.packedGroup 6 0x2e1a01ac051006e0a0c02c834500ba0eac02f85bb0356000c10f832b006a545c101856b00d1017601b834500a20a0c02c805d00be16ec0d58003000200d410f832b040601a41d3837280d301a47488ee71f0e08a47bd406984fe3c1c81a80271ff5017e02e8037068a01441418059006a545c108820300be001416f8ccf1f0900d60d5821f0069017601b834500a20a0c02c81ab0002087c0328035800a00d4729890710ae4714af88e6704fe3a6a028c03700020d14141805900a2084410181ab073e15ac02e405f8cea11f202ed01b04fe3dfa028c0051cda09fc762403780be00dc1d5891327c600142d390d900a208447d6827f1e62376402e405f80be016400092692aba01863fb91c500ad017e86c82c31f8100de00280370b4e43647d6805104fe023c7988dd90832021c1dd818f042201760139050806f01649348001062a55740d587f70ffe087c8e2885f006e017403294b080bb001491a92a0806f001402d8065006d016e72c8ec32be23a3a01bc315064600da02bc057041a3c7c86a83ad2081015e0028e591d860eb47474031800a00c2029cb071f6100160028000805b3e5c0168205123d00fe8a081131e7d00f600893e2805b3fbc102903c802f0854bbc81e6800b036c01e801700de00143dc828713fe0a240e8802d12be0c544804005807a005c1d597f100de27fc0e8820f007a09b4002801322823cfc18a811a800b005c14d8004807b18dc02c806f007a09ec4ff81d0807b016410b806f13fe074410782cd04de43640018013069a05740dd8fa8805b0084720400180a600f4547802d150a000403a8a92800300b45428003007a2a3c0008081152a4dec530801b245900b6001838b000200f4547922d273e13842888019007e07bcbab80eb005900fe01e8a8f07160004001939f0a22006499b8a9519f60cc401f9347005b00b4544403da4de0e2cbe68a950ef20004001803d00ae580c9b18a6100b6050c546405b8716000427e93f327362a2202bc0032f9a016a01ec001000606f4be68a95071601741be80191a12298402b80a50079015ebe6800300ba2a541c580010032342402b405d8716000454280032f9a2a54bd48a8927e606ac5468011087e3f0c1ed84df14c1016e00081bd152a0e2c1be80190a22047a02bd46314c100ae0158d4f0f2a017c51c402b862a1e541198e7f0df6590401581f880a70c749378309062a01a2022c60d0372070201fc1ab24de2a840d5831500b20c2418d831d154e298c3f28a98805f0c540d5402da66e4bec42884e1110a048a012c021002a004c93480250eb248dc06381e319fe04c40bf8021002601640b2835f07560054193830f063636e40019131005e015c1218271026a0cac19f8b6d012a2142012c129024a031c18d81e31a3a44c40168cfe804300fc0098021004a0c847e7830f063605e40bf97b1018e00540f18477046248bc022403f8026008401283211f9e0164187817302f2031c0b2801524d20eac20381e302524de41188cc3245e024c09a8b6d04e100960098021004a06ac18a8795105a0164160843c804b005401283d100a6004c7e780210bc208cc01f90010d7a5ef41cd878b00b615bc02e83a901d205043dd81a50365017611982dd0d2e33dc11880610346049cb53405b802600fc7e785e10bce07b42658697046206a422b403f804a08cc00a83d100a6004c7e782dd0042178492f8ef7087e30b41ca86bf1c8a00fc0f6805b08560fb42338127034a197cab487d680b7016cc2d82370d86098202dc015122a006201fc56f214600fa029c02505ba004c2f3801524de1e4c0068053035603f41e88c2d1675011600a80210026178402c813504e20114beb961b0c55011600186bf038610144f393ca807f0fd45f64021808a00fc0128013002a0c8c01083150642012c1e8805b00a6125a02dc015004a0f440d580131f9e178492f8ef7101208c46168395001a0672022c013007e009418a81ab053e0c847e780210bc2179c00a83d1084a011402986bd073609ac0d280a1014601843eb97d6808b497c77b824f04ba08d201fc013012d00960098015079602bc012803f053a008201fcf45178d009601f80450bce004c1e580af00e600543dc828700ba016c0128e55062a06ac0d28149138e0a12039c14b286a099c0d5403f842e004c01080af079600543a489fd007d00e65708a77165227a4568401580720d94009808b0b2601cc1a8835d00720054a718315035608bc4808485014e02b2039c039002a0f1c2c985bb00260de403d830d062a0c8c19081ab00e65164bdb9467033608c403c8471004101ce0d59435049a000c1b2800b00e501ee01c8013013501ce1c5878700022a245478a95261a4dec11d40398b2601cc1a8834503560d3c2d4803903523722039c345002a000c1b2800b07161e1c1e381ab286a1bbc2f082bf0b2616ec9af884f11c61934324861b0c4207245f5860d06e22f6a01cc3510ce208c200ac01300e60ddc08794e306ca01dc044807b2352005400480590642069400580390816585404f81a121da3abc5cf810a807301ec0878021002a0d94004805900160c3401c875729aa1354129837b0935027e366829905b620ecab84039813e01dc03d8fcf2f3a043c010859306ca03f443489290c06107c66480090ebe016200ac07700f63f3cbce810f0042))) (q (ReplayFast.packedGroup 6 0xaf41b581a1033206a409e886110ba087411887cb11b634d432b806b02fe05940e98407001200140e78093016a18a478c920511e101ae12d832880d3001473e975f2062549449b4065801240ec13b906e80bf00240028ca504ee317a02bc0092b5e275c12a83071fba09dc1148ee88093001c00f8047800a0f6201fc0051cfa5d7c8188229126d00e600480051fd6084473d4033800e0eac203970f008d007e1b88007803e09b40038407000a0c540d5821f0002008c00a80132ae649a40ef87f7238a4a8402b4023800a03bc01f80391d5d007e00280492ae6016400384070012008c1c8803303aa013400f86cd0056004c584806d026a09c4139806310ae218442e885b238a1f2c44d88d3006a57c4a6281750f320264259403580122c248288277206d00ae02681d5000a55cc01880ef00560dac00181ab10ae0b3410f91c500bd007e02c804d00a60754002957300ee00c407780350fc20dac42b91c500ca08cc1c1831b003d019603b81ab040e087c02fc05f220d00ce00380590092008c203970f0066002485c82708047012402c8007001200140088001010619e4009800f00462a948d94049800e01640248001009b00141078872801b01940004007857e0d140018007002a35ac006804d06420a3c19184811ba211f4280817a809b0d14003800d00ee1b346b5801504c6087c203805900d201342038263043e001c00a8d6b00ee1b34006805900d20d1400182bf07224d7c42788e310a2221442387870dde16ec0048391085605fc03580ff0c9901a600495af13ae09541838fdd0452198c774400d802a35ac93480052ae6098c10f8407001a09b414781df000201943fb87ff238a217c17e805a801b35ac00a8263068a00240028059216e0034026c3a3171a59aa006c009000a128a003c263043e101c002800704da0a3c14891a9009e077c3fb91c500a20034ba48025000100361368263043e00140088ebb013a593c17091b324fa39f4000400784c600341d188cb009a0d1400182bf00d20e449af884b11d6214442380090856109427083db2cae27b457983910f0e0ca4390800725f601bca2c97fd032e19e40ac96a680df2dac9ac8cbc80d3098c00683a3000a3504026cf6723d211ac2348068801b098c1a282bf000a014475d88cb17ce000c1c8935f10a222144238059001210ac000806b02fe0134108800c80d70ca43908af307221094a1a83db000e4ccc5b29359196501a602c8009000a39ec7f582110001017eaf8904c806700cc0048a7920ed0176c1a8ee88093014c00a804880a700240a7801300a5015682095f121a9012623a803580122c24840403384de3ed2006c009000a03447394009806a00340048033002a0374b208309298d00ce004803500b200341a293df06360d52004c0090cd600342ca81ab1a6a087c0018035000a11d48d4846900b200541b280dd08de012400080ef059a3acc02a8fad02d608440328033220e413487b807106b603dc0a34049812232dc03e8301046226041944009801200d4006801503560b9c15482a7054a0174024810508e2281468e927b010a4b4443f405d801200d417382a5001a0054002805d05be000202ec009006a0b9c1528059001a005413f84350001002601a8059001a0d94004405181b6000201fc005041e083474b927d1dc500d6006828304da00541b283150356087c01a8055000200e600280ef0422441c93e904c806b003418a800306420c8c186828b0506005412386ff00020b4c01c4027845a16b4beb8697003b007437a4025800a016c108803e803f001429080011cfe3c74aec96b103ed00360138289001a3d9c00682a7068a06ac013801f001a009c0f48025001a009c144834503560a944d781050eca001437b89290a4218d401a85e727fa032201ac00d068a06ac01381050eca009437b89290c360a9414485210b760afc00181e7109e238c4d783a50d8200d41a98390806b00141094025801a0a9400293ef0001007e0f18cfe801b009c1448105000a00341a6830904660c6c1468db9129615a42b08379000214849268e7e801b009c1448003001a43a467b941d0ad21584188801f004a00841a74025800a067c028401f80b2001412c86ff006a01ac579801f0cfe2294549400d8356000c013828900b2041408a824700ba00341d58021004a0d7c0358db92c56079c188884d10560a0401b822b045a0adc3eb83390a822ddc4b98018806f00147579573000200dc4148e8901c23062006c05d0356009c14481a700ee36e4b15800d019a0c3c2b1822b034a1f5a02ec00507b2009c144805d08da47a4335962b051a0c0423984db000a0c3c048867900b25d1c0d5821f000655cc08a824707463aec1c88af30f0e017c115822d0fae06d41a1884d10560dbc140405f800a39fc0ed9517165e2f443fb8e5109bd017600283d9000a009c144803500b2000c37f806b003e06ac02e822b045a0abc1588cff00be0c44579867f15e1017e91783290e8211da02ec00500a339fc000403580b2001466b827d2e59009e013803505163d9c0138001006a0a946b5800527dd009e01a8013000a0a2c335962b012219e4013834b000200ac119800f25da349a013c0350026001414580590006000416680ef00621f8475783bb000a0cac1668eaf1f5a08448838027209900de00292bd24d6) (q (ReplayFast.packedGroup 5 0x49a40ef87f7238a0d140d5821f0002002c008800da7c60034aea4011800a016c101806a8017003c005800300b20b841478015068a009c0d5400b8006000400893e30015003e1a281ab043e000c02c828f000a46a41488001009e077c3fb91c500920144012800f05c246cc75d93e2801f01641478291000a46a402781df0fee47141a281ab043e00f4012400384da000400483450356003c00d80151ad607a417386ef000600ec155801c8007006c007800103d21bdc377826d068a0b9c2dd81ab00060afc0038009003e5f34194802103c234c400b81ff001a092c1c88af3008a29aa010c2bd0332516200fc6f70dde09b41a282e71ad600540d5825f003a1864115807f003e34c200ec005003a03c4ba7401f860607ac046401d843e001402f802900ca08a4ba7401b84da003c1a281ab043e00040e981d50012001400d801f1bfe11cc17386ed0042007401d82ab1a8201a200ecdff0dda1bcc34c801c803f006c136800f068a000c00082bf000e00240f482e72af2335496886bf04862dfc19e88510fd2007c0338020803f04541a281ab043e001c004803f055600ec19496a714da1c840a2804102dd006e087800f803600546b5800e80370004028802b0036002440c82750d15006e0b28001068a09b41738005009606ac10f8007003e08ac0f982ab03ba05dc0e38d4107b2000c655801b05ad00ae01c8dff0dda1bcc34c826d003b0d14173869b003900860028106803f074c0048005206224dc27b802c803b0d140d58009065204b4b41928502c1003e00495af060e0d147ee81ab04ee087c02e8056800f007400383ab080e007c0078021000200acba48030801f001400f9573003a001c1d584070002003c13697490062004c934806103bd003e00e8001009a007c00383ab080e0024002805900a604540078033043e08cc8988047002601b409a8271006a1d4c0314033809a01640298005018e3c74290936e801f0014007827704fa00da00ec03300de092410f800105c2101c00383ab04da5d24002828f0522007c93480430fee471402d802504061784035921b0d2e08b400e4049800a0122037c407000e0eac019826d2e920014147829106420c34191826323520a7c10f801f24d2077c3fb91c500b600044fd8025040601ac0f9835f06ba3f341158345069207c4435815f0e4501ae00281b1203257c477e40499cfa40c4af889368067007c4658059000e101c1a28263043e01246b586ef0dee179c2f080571ece00cc30c822b045a34c467f81c903fe0ca2019cf67080e016400f8263043e01246b580570012232c00385e10bce1bbc1a286cd0066074c0ea83ab00be) (ReplayFast.packedGroup 2 0xb0006001c0048001002a004c0368271026a106400c40018002000c00288a480170004005801500260164017821f000a55cc93481df0fee47140068003000a016c10680551e3d002e0018059005e087c01180008007000c02c828f000a46a4148800f002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40070 : (runProg 6 (evenMask 217) (s40070,get4 s40070 0) p40070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 39] [30] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h40 h76 h84 h86 h88 h94 h104 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s40070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7328,(R u1 Z3 1)⟩,⟨(R u18 Z972 18),Z4710,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1920,Z5420,Z1920,Z1920⟩,⟨(R u113 Z2743 113),(R Z6596 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3683,Z7575,(R Z167 u12 12)⟩,⟨(R Z1311 u30 30),(R (R (R Z4925 u12 12) u76 76) u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5723,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z2983,Z6769,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z7682,(R u65 Z434 65)⟩,⟨(R u94 Z1480 94),(R (R Z5028 u12 12) u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u106 Z2379 106),Z5930,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3122 u108 108),(R Z6928 u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4122 u84 84),(R (R (R Z7823 u40 40) u104 104) u108 108),(R Z719 u70 70)⟩,⟨Z1765,Z5179,Z1765,Z1765⟩,⟨(R u49 Z2544 49),(R Z6276 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3559,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u65 Z27 65)⟩,⟨Z1141,(R (R Z4748 u12 12) u76 76),Z1141,Z1141⟩,⟨(R (R Z1971 u104 104) u118 118),Z5505,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z2814 63),(R (R Z6639 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,Z7604,(R u65 Z233 65)⟩,⟨Z1364,(R (R Z4962 u12 12) u76 76),Z1364,Z1364⟩,⟨(R Z2240 u108 108),Z5750,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u106 Z3008 106),Z6809,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z3975 u12 12) u76 76),(R (R Z7748 u40 40) u104 104),(R Z484 u42 42)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z5052 u12 12) u76 76),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨Z2401,(R Z6012 u108 108),Z2401,Z2401⟩,⟨(R u127 Z3166 127),(R Z6973 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4242 u84 84),Z7850,(R u79 Z747 79)⟩,⟨Z1812,(R Z5224 u84 84),Z1812,Z1812⟩,⟨(R u49 Z2606 49),(R Z6348 u85 85),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3318,Z7099,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R Z7424 u85 85),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4838,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2028 u104 104),Z5548,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2860,(R Z6676 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z309 15),Z3767,(R Z7630 u118 118),(R u15 Z309 15)⟩,⟨Z1395,(R (R Z4981 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2319,Z5783,Z2319,Z2319⟩,⟨(R u127 Z3056 127),Z6845,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4052 u12 12) u76 76),(R Z7766 u118 118),(R u79 Z557 79)⟩,⟨(R Z1629 u30 30),Z5106,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2496,(R (R (R Z6076 u40 40) u70 70) u104 104),Z2496,Z2496⟩,⟨(R u94 Z3219 94),(R (R Z6999 u70 70) u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z768 15),Z4480,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1840 u40 40),(R Z5262 u84 84),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2656,Z6448,Z2656,Z2656⟩,⟨Z3372,Z7136,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R Z7460 u85 85),(R u65 Z118 65)⟩,⟨Z1274,(R (R (R Z4904 u12 12) u76 76) u84 84),Z1274,Z1274⟩,⟨Z2135,Z5653,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z364,Z3828,(R (R Z7660 u40 40) u104 104),Z364⟩,⟨Z1424,(R (R Z5010 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2348,Z5815,Z2348,Z2348⟩,⟨Z3093,(R Z6879 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4086 u12 12) u76 76),(R Z7796 u118 118),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5147,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z6148,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z917,Z4578,Z917,Z917⟩,⟨Z1885,(R Z5282 u84 84),Z1885,Z1885⟩,⟨Z2681,(R (R Z6541 u40 40) u104 104),Z2681,Z2681⟩,⟨Z3420,(R (R Z7165 u108 108) u118 118),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R (R Z7336 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z979,(R (R (R Z4734 u12 12) u76 76) u84 84),Z979,Z979⟩,⟨Z1929,Z5458,Z1929,Z1929⟩,⟨Z2764,Z6608,Z2764,Z2764⟩⟩,⟨⟨(R Z189 u76 76),Z3697,Z7591,(R Z189 u76 76)⟩,⟨(R u94 Z1320 94),(R (R (R Z4929 u12 12) u76 76) u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2193,Z5730,Z2193,Z2193⟩,⟨(R Z2989 u42 42),(R Z6777 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,Z7686,(R u65 Z446 65)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5034 u12 12) u76 76),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2383,Z5957,Z2383,Z2383⟩,⟨(R u63 Z3126 63),(R (R Z6934 u70 70) u85 85),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4147,(R (R Z7827 u40 40) u104 104),(R u15 Z729 15)⟩,⟨Z1783,Z5188,Z1783,Z1783⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6300 u85 85),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3274 63),Z7067,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R (R Z7382 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R Z1154 u24 24),Z4757,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5515,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u63 Z2826 63),(R (R Z6644 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z258,Z3742,(R (R Z7612 u40 40) u104 104),Z258⟩,⟨Z1371,(R (R Z4966 u12 12) u76 76),Z1371,Z1371⟩,⟨Z2250,Z5756,Z2250,Z2250⟩,⟨Z3018,Z6817,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z503 106),Z3998,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u106 Z503 106)⟩,⟨(R u94 Z1549 94),(R (R Z5056 u12 12) u76 76),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6022 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3185,(R (R Z6977 u70 70) u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z751 79),Z4404,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,(R Z5229 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2622 113),Z6416,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,Z7104,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R (R Z7429 u85 85) u108 108),(R u65 Z70 65)⟩,⟨Z1236,Z4851,Z1236,Z1236⟩,⟨Z2096,Z5558,Z2096,Z2096⟩,⟨(R (R Z2882 u24 24) u40 40),Z6700,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3793,Z7644,(R u15 Z320 15)⟩,⟨Z1401,(R (R Z4989 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2329,Z5792,Z2329,Z2329⟩,⟨(R u127 Z3063 127),(R Z6854 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4064 u12 12) u76 76),Z7775,(R u15 Z621 15)⟩,⟨(R u94 Z1645 94),Z5112,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2504 u104 104),(R Z6098 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3233 63),(R Z7006 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4514,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1848,(R Z5266 u84 84),Z1848,Z1848⟩,⟨Z2664,Z6464,Z2664,Z2664⟩,⟨Z3378,(R Z7143 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,(R (R (R Z7470 u40 40) u85 85) u104 104),(R u65 Z129 65)⟩,⟨Z1286,(R (R Z4910 u12 12) u76 76),Z1286,Z1286⟩,⟨(R u106 Z2170 106),Z5705,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2946 113),Z6735,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3832,(R Z7665 u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1442 u84 84),(R (R Z5015 u12 12) u76 76),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2356,Z5835,Z2356,Z2356⟩,⟨Z3097,(R Z6888 u70 70),Z3097,Z3097⟩⟩,⟨⟨Z682,(R (R Z4092 u12 12) u76 76),(R (R (R Z7801 u40 40) u104 104) u118 118),Z682⟩,⟨(R Z1734 u42 42),Z5152,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2531 113),(R Z6162 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),(R (R Z7028 u70 70) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z926,Z4608,Z926,Z926⟩,⟨Z1899,(R Z5290 u84 84),Z1899,Z1899⟩,⟨Z2690,Z6548,Z2690,Z2690⟩,⟨Z3456,(R Z7170 u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R (R Z7355 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u18 Z986 18),(R (R Z4739 u12 12) u76 76),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1933,Z5469,Z1933,Z1933⟩,⟨(R Z2775 u22 22),Z6628,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3704,(R Z7595 u118 118),(R (R Z193 u76 76) u84 84)⟩,⟨(R u94 Z1327 94),(R (R (R Z4934 u12 12) u76 76) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2212,Z5742,Z2212,Z2212⟩,⟨(R u106 Z2994 106),(R Z6784 u85 85),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R Z7739 u118 118),(R u65 Z452 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5044 u12 12) u76 76),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u106 Z2387 106),Z5968,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3151 127),(R Z6962 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4172,(R (R Z7831 u40 40) u104 104),(R u15 Z735 15)⟩,⟨Z1789,(R Z5208 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2569 113),(R Z6320 u85 85),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7075 u40 40) u85 85) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z7395 u118 118),(R u1 Z36 1)⟩,⟨(R Z1181 u85 85),(R Z4773 u84 84),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2001 u40 40),Z5534,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2841 127),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3758,(R (R (R Z7616 u40 40) u104 104) u118 118),(R Z270 u22 22)⟩,⟨Z1382,(R (R Z4971 u12 12) u76 76),Z1382,Z1382⟩,⟨(R (R Z2266 u12 12) u42 42),Z5760,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3025 63),(R Z6824 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4010,(R Z7757 u118 118),Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5064 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6040 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3199 u30 30),(R Z6981 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z755 79),Z4422,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1822,(R Z5234 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2633 113),Z6426,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3328,Z7115,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R Z7433 u85 85),(R u1 Z90 1)⟩,⟨(R Z1259 u17 17),Z4856,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2107 u42 42),Z5583,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u88 Z2892 88),(R Z6712 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3810,Z7648,(R u79 Z340 79)⟩,⟨Z1409,(R (R Z5000 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2339,Z5806,Z2339,Z2339⟩,⟨Z3079,(R (R Z6865 u40 40) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4072 u12 12) u76 76),(R (R Z7779 u40 40) u104 104),(R u15 Z634 15)⟩,⟨(R u88 Z1650 88),Z5127,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2511 49),Z6118,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),(R Z7010 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4522,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5272 u84 84),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2668,(R Z6474 u108 108),Z2668,Z2668⟩,⟨Z3395,(R Z7150 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z147,Z3661,(R Z7478 u85 85),Z147⟩,⟨Z1291,(R (R Z4916 u12 12) u76 76),Z1291,Z1291⟩,⟨(R u106 Z2180 106),Z5713,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2955 113),Z6740,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z3847,(R (R Z7670 u40 40) u104 104),Z406⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5019 u12 12) u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2363,Z5859,Z2363,Z2363⟩,⟨Z3108,(R Z6893 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4104 u12 12) u76 76),(R (R Z7810 u108 108) u118 118),(R Z695 u30 30)⟩,⟨(R u106 Z1749 106),Z5159,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2535 113),Z6244,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3262 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z941 u17 17),Z4634,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1906,(R Z5303 u84 84),Z1906,Z1906⟩,⟨(R Z2697 u84 84),Z6568,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3464,(R Z7295 u85 85),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R Z7360 u118 118),(R u65 Z23 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z4743 u12 12) u76 76),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z1943,Z5486,Z1943,Z1943⟩,⟨(R Z2779 u22 22),(R (R (R Z6633 u40 40) u104 104) u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3726,Z7599,(R u1 Z200 1)⟩,⟨Z1341,(R (R Z4954 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2231,Z5746,Z2231,Z2231⟩,⟨(R u106 Z3003 106),(R (R Z6791 u85 85) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z476,Z3884,(R Z7743 u108 108),Z476⟩,⟨(R u94 Z1539 94),(R (R Z5048 u12 12) u76 76),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u106 Z2391 106),Z5996,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3162 127),(R Z6967 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4186,(R (R Z7844 u108 108) u118 118),(R u79 Z743 79)⟩,⟨Z1799,(R Z5218 u84 84),Z1799,Z1799⟩,⟨Z2594,(R (R Z6332 u85 85) u108 108),Z2594,Z2594⟩,⟨(R u127 Z3299 127),(R Z7081 u85 85),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,(R Z7413 u85 85),(R u1 Z40 1)⟩,⟨(R u88 Z1216 88),(R Z4783 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2019,Z5541,Z2019,Z2019⟩,⟨(R u127 Z2850 127),(R Z6656 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z3762,(R (R Z7625 u108 108) u118 118),Z300⟩,⟨Z1390,(R (R Z4976 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2312,Z5777,Z2312,Z2312⟩,⟨(R u127 Z3045 127),Z6828,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4034,(R Z7762 u108 108),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5098,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2476 u40 40),(R Z6064 u70 70),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u94 Z3210 94),(R Z6995 u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z761 15),Z4458,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1832,(R Z5256 u84 84),Z1832,Z1832⟩,⟨Z2645,Z6436,Z2645,Z2645⟩,⟨Z3353,Z7131,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z113,Z3633,(R (R Z7448 u85 85) u108 108),Z113⟩,⟨Z1264,Z4867,Z1264,Z1264⟩,⟨(R u106 Z2113 106),Z5615,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2920 49),(R Z6721 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3817,Z7652,(R u79 Z346 79)⟩,⟨(R Z1417 u12 12),(R (R Z5006 u12 12) u76 76),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2343,Z5810,Z2343,Z2343⟩,⟨Z3086,(R Z6875 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4079 u12 12) u76 76),(R (R Z7789 u108 108) u118 118),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5142,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z6140,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z4542,(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5276 u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2672,Z6489,Z2672,Z2672⟩,⟨Z3413,(R (R Z7155 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3670,Z7569,(R Z163 u12 12)⟩,⟨Z1298,(R (R Z4920 u12 12) u76 76),Z1298,Z1298⟩,⟨(R (R u106 Z2184 106) u108 108),Z5717,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z2965,(R Z6746 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z420 1),Z3858,(R Z7678 u108 108),(R u1 Z420 1)⟩,⟨(R Z1469 u30 30),(R (R Z5024 u12 12) u76 76),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2370 u42 42),Z5866,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3118 u108 108),(R Z6919 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4114 u12 12) u76 76),(R (R Z7819 u40 40) u104 104),(R u94 Z709 94)⟩,⟨(R u106 Z1755 106),Z5163,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2540 113),Z6260,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z965 u84 84),Z4680,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1913,(R Z5308 u84 84),Z1913,Z1913⟩,⟨(R u49 Z2706 49),(R (R Z6576 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,(R Z7304 u85 85),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R Z7330 u118 118),(R u1 Z4 1)⟩,⟨(R u18 Z973 18),Z4718,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1922,Z5422,Z1922,Z1922⟩,⟨(R (R Z2750 u85 85) u118 118),Z6600,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩⟩,⟨⟨Z174,Z3684,(R Z7576 u118 118),Z174⟩,⟨(R u94 Z1315 94),(R (R (R Z4926 u12 12) u76 76) u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2189,Z5724,Z2189,Z2189⟩,⟨(R Z2986 u42 42),(R (R Z6772 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R Z7683 u118 118),(R u65 Z437 65)⟩,⟨(R u94 Z1483 94),(R (R Z5030 u12 12) u76 76),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u106 Z2380 106),(R Z5934 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3123 u108 108),(R Z6929 u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z726 15),Z4136,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u15 Z726 15)⟩,⟨Z1770,Z5183,Z1770,Z1770⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6280,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3271 63),Z7062,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3560,(R (R Z7379 u40 40) u104 104),(R u65 Z28 65)⟩,⟨Z1142,(R (R Z4749 u12 12) u76 76),Z1142,Z1142⟩,⟨(R (R Z1972 u70 70) u104 104),Z5506,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z6640 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3738,Z7606,(R u65 Z238 65)⟩,⟨Z1366,(R (R Z4963 u12 12) u76 76),Z1366,Z1366⟩,⟨Z2241,Z5751,Z2241,Z2241⟩,⟨(R u106 Z3010 106),(R (R Z6811 u40 40) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3978,(R (R (R Z7749 u40 40) u104 104) u108 108),(R (R Z485 u12 12) u42 42)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z5053 u12 12) u76 76),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6014,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3175,(R Z6974 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z748 79),Z4370,(R Z7851 u118 118),(R u79 Z748 79)⟩,⟨Z1813,(R Z5225 u84 84),Z1813,Z1813⟩,⟨(R u49 Z2609 49),Z6402,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3320,(R (R Z7100 u40 40) u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3595,(R Z7425 u85 85),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4839,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2029,Z5550,Z2029,Z2029⟩,⟨Z2870,(R (R Z6684 u108 108) u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z315 15),Z3769,Z7631,(R u15 Z315 15)⟩,⟨Z1396,(R (R Z4982 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2326,Z5784,Z2326,Z2326⟩,⟨(R u127 Z3057 127),(R Z6846 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4054 u12 12) u76 76) u84 84),Z7767,(R Z562 u76 76)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5107,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6080 u70 70),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u94 Z3222 94),(R Z7000 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z786 79),Z4482,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1843 u40 40),(R Z5263 u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2658,Z6456,Z2658,Z2658⟩,⟨Z3373,Z7137,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R (R (R Z7461 u40 40) u85 85) u104 104),(R u65 Z126 65)⟩,⟨Z1282,(R (R Z4906 u12 12) u76 76),Z1282,Z1282⟩,⟨(R u106 Z2167 106),Z5661,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2935,(R Z6730 u70 70),Z2935,Z2935⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3829,Z7661,(R (R Z376 u24 24) u40 40)⟩,⟨Z1427,(R (R Z5011 u12 12) u76 76),Z1427,Z1427⟩,⟨Z2350,Z5816,Z2350,Z2350⟩,⟨Z3094,(R Z6881 u118 118),Z3094,Z3094⟩⟩,⟨⟨Z669,(R (R Z4087 u12 12) u76 76),(R (R (R Z7798 u40 40) u104 104) u108 108),Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5148,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6152 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3255 127),(R Z7024 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z922,Z4590,Z922,Z922⟩,⟨Z1886,(R Z5283 u84 84),Z1886,Z1886⟩,⟨Z2684,(R (R Z6542 u40 40) u104 104),Z2684,Z2684⟩,⟨Z3451,(R Z7166 u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3510,(R Z7338 u108 108),(R u1 Z12 1)⟩,⟨Z980,(R (R Z4736 u12 12) u76 76),Z980,Z980⟩,⟨Z1930,Z5461,Z1930,Z1930⟩,⟨Z2765,(R Z6612 u108 108),Z2765,Z2765⟩⟩,⟨⟨(R Z190 u84 84),Z3699,(R Z7592 u108 108),(R Z190 u84 84)⟩,⟨(R u94 Z1321 94),(R (R (R Z4931 u12 12) u76 76) u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2197,Z5731,Z2197,Z2197⟩,⟨(R Z2990 u42 42),Z6778,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R Z7687 u118 118),(R u65 Z447 65)⟩,⟨(R u94 Z1529 94),(R (R Z5035 u12 12) u76 76),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2384,Z5958,Z2384,Z2384⟩,⟨(R u63 Z3127 63),(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4156,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u15 Z731 15)⟩,⟨Z1785,Z5189,Z1785,Z1785⟩,⟨(R u49 Z2549 49),(R Z6302 u85 85),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),(R Z7069 u85 85),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,Z7387,(R u65 Z32 65)⟩,⟨(R u88 Z1161 88),Z4758,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5521,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2834 127),(R (R (R Z6645 u40 40) u104 104) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z262,Z3745,(R (R (R Z7613 u40 40) u104 104) u108 108),Z262⟩,⟨Z1375,(R (R Z4968 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2259,Z5757,Z2259,Z2259⟩,⟨(R u63 Z3019 63),Z6819,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4002,(R (R Z7753 u40 40) u104 104),(R u106 Z504 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5059 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6024 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3188,(R Z6978 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z752 79),Z4408,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1818,(R Z5230 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2623 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3325,(R Z7105 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3615,(R Z7430 u85 85),(R (R Z87 u70 70) u82 82)⟩,⟨Z1239,Z4853,Z1239,Z1239⟩,⟨Z2102,Z5565,Z2102,Z2102⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6702 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3794,(R (R Z7645 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1403,(R (R Z4991 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2330,Z5802,Z2330,Z2330⟩,⟨Z3068,Z6855,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4066 u12 12) u76 76),(R (R Z7776 u40 40) u104 104),(R u15 Z622 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5114,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6100 u70 70),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4515,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1854,(R Z5268 u84 84),Z1854,Z1854⟩,⟨Z2665,(R (R Z6466 u40 40) u104 104),Z2665,Z2665⟩,⟨Z3380,Z7144,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R (R (R Z7471 u40 40) u85 85) u104 104),(R u65 Z130 65)⟩,⟨Z1287,(R (R Z4911 u12 12) u76 76),Z1287,Z1287⟩,⟨(R u106 Z2171 106),Z5708,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2947 113),Z6736,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3841,(R (R Z7667 u40 40) u104 104),(R u88 Z385 88)⟩,⟨(R Z1443 u76 76),(R (R Z5016 u12 12) u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2357,Z5853,Z2357,Z2357⟩,⟨Z3099,(R Z6889 u70 70),Z3099,Z3099⟩⟩,⟨⟨Z689,(R (R Z4098 u12 12) u76 76),(R (R Z7802 u40 40) u104 104),Z689⟩,⟨Z1735,Z5153,Z1735,Z1735⟩,⟨(R u113 Z2532 113),(R Z6164 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z927,Z4610,Z927,Z927⟩,⟨Z1900,(R Z5291 u84 84),Z1900,Z1900⟩,⟨Z2694,(R Z6552 u108 108),Z2694,Z2694⟩,⟨Z3458,Z7171,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3522,Z7356,(R u65 Z20 65)⟩,⟨Z990,(R (R Z4740 u12 12) u76 76),Z990,Z990⟩,⟨Z1934,Z5473,Z1934,Z1934⟩,⟨(R Z2776 u22 22),(R (R Z6630 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z194,Z3706,Z7596,Z194⟩,⟨Z1330,(R (R (R Z4935 u12 12) u76 76) u84 84),Z1330,Z1330⟩,⟨Z2214,Z5743,Z2214,Z2214⟩,⟨Z2995,(R (R (R Z6786 u40 40) u85 85) u104 104),Z2995,Z2995⟩⟩,⟨⟨Z455,Z3880,Z7740,Z455⟩,⟨(R u94 Z1536 94),(R (R Z5045 u12 12) u76 76),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2388,Z5980,Z2388,Z2388⟩,⟨(R u127 Z3152 127),(R (R (R Z6964 u40 40) u70 70) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4175,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u15 Z737 15)⟩,⟨Z1796,(R Z5211 u84 84),Z1796,Z1796⟩,⟨(R u113 Z2570 113),(R (R (R Z6322 u40 40) u85 85) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3296 127),(R Z7076 u85 85),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3577,Z7396,(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4774 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2002 u40 40),Z5537,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2846 127),(R (R Z6650 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z271 u22 22),Z3759,(R (R Z7617 u40 40) u104 104),(R Z271 u22 22)⟩,⟨Z1387,(R (R Z4973 u12 12) u76 76),Z1387,Z1387⟩,⟨(R (R Z2268 u12 12) u42 42),Z5763,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u63 Z3030 63),Z6825,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4014,Z7758,(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5068 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2454,(R Z6050 u70 70),Z2454,Z2454⟩,⟨(R Z3200 u30 30),(R Z6992 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z757 79),Z4426,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1826,(R Z5236 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2634 113),Z6428,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3345,(R Z7116 u118 118),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R Z7444 u85 85),(R u1 Z91 1)⟩,⟨(R Z1260 u17 17),Z4857,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2108 u42 42),Z5589,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u88 Z2903 88),(R Z6713 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3813,Z7649,(R u79 Z341 79)⟩,⟨Z1412,(R (R Z5002 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2340,Z5807,Z2340,Z2340⟩,⟨Z3080,(R (R Z6866 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4074 u12 12) u76 76),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u79 Z645 79)⟩,⟨Z1659,Z5138,Z1659,Z1659⟩,⟨(R u49 Z2514 49),Z6120,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),(R Z7012 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u18 Z878 18),Z4534,(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R Z1867 u104 104),(R Z5273 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2669,(R Z6476 u108 108),Z2669,Z2669⟩,⟨Z3397,(R (R Z7152 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z153,Z3665,(R (R Z7480 u85 85) u108 108),Z153⟩,⟨Z1292,(R (R Z4917 u12 12) u76 76),Z1292,Z1292⟩,⟨(R u106 Z2181 106),Z5714,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u113 Z2956 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3848,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u1 Z408 1)⟩,⟨Z1447,(R (R Z5020 u12 12) u76 76),Z1447,Z1447⟩,⟨Z2364,Z5860,Z2364,Z2364⟩,⟨Z3110,(R (R (R Z6894 u40 40) u70 70) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4106 u12 12) u76 76),(R Z7811 u108 108),(R u94 Z703 94)⟩,⟨Z1751,Z5160,Z1751,Z1751⟩,⟨(R u113 Z2536 113),Z6248,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),(R Z7033 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z960,Z4638,Z960,Z960⟩,⟨Z1907,(R Z5305 u84 84),Z1907,Z1907⟩,⟨(R Z2698 u84 84),(R (R Z6573 u40 40) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3465,(R Z7297 u85 85),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,Z7361,(R u65 Z24 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4745 u12 12) u76 76),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1944,Z5487,Z1944,Z1944⟩,⟨Z2806,(R (R (R Z6634 u40 40) u104 104) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),Z3729,(R Z7600 u108 108),(R u1 Z201 1)⟩,⟨Z1343,(R (R Z4955 u12 12) u76 76),Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z5747,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z3005 106),(R Z6792 u85 85),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3885,Z7744,(R (R Z481 u12 12) u42 42)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z5049 u12 12) u76 76),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u106 Z2392 106),(R (R Z6002 u40 40) u104 104),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3163 127),(R Z6968 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4210 u84 84),(R (R Z7846 u108 108) u118 118),(R u79 Z744 79)⟩,⟨Z1800,(R Z5221 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2595 49),(R Z6336 u85 85),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3300 127),Z7095,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3585,(R (R (R Z7416 u40 40) u85 85) u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1217 88),Z4802,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2024 u104 104),Z5542,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),Z6660,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3763,(R Z7626 u108 108),(R u15 Z302 15)⟩,⟨Z1392,(R (R Z4977 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2316,Z5778,Z2316,Z2316⟩,⟨(R u127 Z3049 127),Z6839,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4038,Z7763,(R u79 Z551 79)⟩,⟨Z1606,Z5100,Z1606,Z1606⟩,⟨Z2477,(R Z6068 u70 70),Z2477,Z2477⟩,⟨(R u94 Z3213 94),(R (R Z6996 u70 70) u108 108),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z762 15),Z4464,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1833,(R Z5258 u84 84),Z1833,Z1833⟩,⟨Z2647,Z6438,Z2647,Z2647⟩,⟨Z3355,(R Z7132 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R Z7450 u85 85),(R u65 Z115 65)⟩,⟨Z1265,Z4895,Z1265,Z1265⟩,⟨(R u106 Z2115 106),Z5621,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2921 49),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,Z3823,(R (R Z7653 u40 40) u104 104),Z349⟩,⟨(R Z1418 u12 12),(R (R Z5007 u12 12) u76 76),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2344,Z5812,Z2344,Z2344⟩,⟨Z3087,(R (R Z6876 u108 108) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4080 u12 12) u76 76),(R Z7790 u108 108),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5143,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6142 u40 40) u104 104),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4543,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1871,(R Z5277 u84 84),Z1871,Z1871⟩,⟨Z2673,Z6492,Z2673,Z2673⟩,⟨Z3415,(R (R (R Z7156 u40 40) u104 104) u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z164,Z3672,(R (R Z7571 u40 40) u104 104),Z164⟩,⟨(R u18 Z1302 18),(R (R (R Z4922 u12 12) u76 76) u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5720,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z2966,Z6747,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z423 1),Z3860,(R Z7679 u108 108),(R u1 Z423 1)⟩,⟨(R Z1470 u30 30),(R (R Z5025 u12 12) u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u106 Z2375 106),Z5870,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3119,(R Z6920 u70 70),Z3119,Z3119⟩⟩,⟨⟨Z710,(R (R Z4116 u12 12) u76 76),(R (R Z7820 u40 40) u104 104),Z710⟩,⟨(R u106 Z1756 106),Z5164,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2541,(R (R Z6266 u40 40) u104 104),Z2541,Z2541⟩,⟨(R u63 Z3267 63),(R Z7053 u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z966 u84 84),Z4696,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1917,(R Z5309 u84 84),Z1917,Z1917⟩,⟨(R u49 Z2707 49),Z6580,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,(R Z7306 u85 85),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7331,(R u1 Z5 1)⟩,⟨(R u18 Z974 18),Z4726,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1923,Z5430,Z1923,Z1923⟩,⟨Z2755,(R (R Z6602 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨Z180,Z3686,Z7588,Z180⟩,⟨Z1317,(R (R (R Z4927 u12 12) u76 76) u84 84),Z1317,Z1317⟩,⟨Z2191,Z5726,Z2191,Z2191⟩,⟨Z2987,(R Z6774 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z440 65),Z3873,Z7684,(R u65 Z440 65)⟩,⟨(R Z1499 u85 85),(R (R Z5032 u12 12) u76 76),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u106 Z2381 106),(R Z5954 u70 70),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3124,(R (R Z6930 u70 70) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z727 15),Z4138,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),(R u15 Z727 15)⟩,⟨Z1771,Z5185,Z1771,Z1771⟩,⟨(R u49 Z2546 49),(R Z6288 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),Z7065,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3561,(R (R Z7380 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R Z1150 u24 24),(R (R Z4750 u12 12) u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5508,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z2821 63),(R (R Z6642 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3739,(R Z7607 u108 108),(R (R Z244 u70 70) u85 85)⟩,⟨Z1369,(R (R Z4964 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2247,Z5752,Z2247,Z2247⟩,⟨(R u106 Z3011 106),(R Z6813 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z492 106),(R Z3982 u84 84),(R (R Z7750 u40 40) u104 104),(R u106 Z492 106)⟩,⟨(R u94 Z1545 94),(R (R Z5054 u12 12) u76 76),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6016,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3177,(R (R (R Z6975 u40 40) u70 70) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z749 79),Z4378,(R Z7852 u118 118),(R u79 Z749 79)⟩,⟨Z1814,(R Z5226 u84 84),Z1814,Z1814⟩,⟨(R u49 Z2610 49),Z6404,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,Z7101,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R (R (R Z7427 u40 40) u85 85) u104 104),(R u65 Z63 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4849,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2083,Z5554,Z2083,Z2083⟩,⟨(R Z2880 u40 40),(R Z6688 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z317 15),Z3773,(R Z7632 u118 118),(R u15 Z317 15)⟩,⟨Z1398,(R (R Z4985 u12 12) u76 76),Z1398,Z1398⟩,⟨Z2327,Z5785,Z2327,Z2327⟩,⟨(R u127 Z3061 127),Z6847,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,(R (R (R Z4056 u12 12) u76 76) u84 84),(R Z7768 u118 118),Z618⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5110,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6084 u70 70) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R Z3224 u118 118),(R Z7001 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z787 79),Z4506,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1844 u40 40),(R Z5264 u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2660,Z6458,Z2660,Z2660⟩,⟨Z3375,(R (R Z7138 u40 40) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R (R (R Z7468 u40 40) u85 85) u104 104),(R u65 Z127 65)⟩,⟨Z1283,(R (R Z4907 u12 12) u76 76),Z1283,Z1283⟩,⟨(R u106 Z2168 106),Z5662,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2940 113),Z6732,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3830,(R Z7662 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1433,(R (R Z5012 u12 12) u76 76),Z1433,Z1433⟩,⟨Z2351,Z5826,Z2351,Z2351⟩,⟨Z3095,Z6882,Z3095,Z3095⟩⟩,⟨⟨Z671,(R (R Z4088 u12 12) u76 76),(R (R Z7799 u40 40) u104 104),Z671⟩,⟨Z1712,Z5149,Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z6156,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z924,Z4604,Z924,Z924⟩,⟨Z1894,(R Z5284 u84 84),Z1894,Z1894⟩,⟨Z2685,(R (R Z6543 u40 40) u104 104),Z2685,Z2685⟩,⟨Z3452,(R Z7168 u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3517,(R Z7341 u118 118),(R u1 Z16 1)⟩,⟨(R u18 Z984 18),(R (R Z4737 u12 12) u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1931,Z5462,Z1931,Z1931⟩,⟨Z2767,Z6616,Z2767,Z2767⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3701,Z7593,(R (R Z191 u76 76) u84 84)⟩,⟨Z1324,(R (R (R Z4932 u12 12) u76 76) u84 84),Z1324,Z1324⟩,⟨Z2198,Z5738,Z2198,Z2198⟩,⟨(R Z2991 u42 42),(R Z6781 u85 85),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),Z3877,Z7733,(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z5042 u12 12) u76 76),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u106 Z2385 106),Z5959,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3128 63),(R Z6959 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4158,(R (R Z7829 u40 40) u104 104),(R u15 Z732 15)⟩,⟨Z1787,Z5190,Z1787,Z1787⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6312 u85 85),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3292 127),(R Z7070 u85 85),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R Z7389 u108 108),(R u65 Z34 65)⟩,⟨(R u88 Z1162 88),Z4765,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1977,Z5532,Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3746,(R (R Z7614 u40 40) u104 104),(R Z268 u22 22)⟩,⟨Z1376,(R (R Z4969 u12 12) u76 76),Z1376,Z1376⟩,⟨(R Z2263 u42 42),Z5758,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3023 63),Z6820,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4006,(R Z7754 u108 108),(R u106 Z505 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5062 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6028,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3194,(R Z6979 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z753 79),Z4418,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1820,(R Z5231 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2624 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3326,(R (R Z7111 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R Z7431 u85 85),Z88⟩,⟨Z1241,Z4854,Z1241,Z1241⟩,⟨(R Z2104 u42 42),Z5577,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6706,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3799,Z7646,(R u79 Z331 79)⟩,⟨Z1405,(R (R Z4992 u12 12) u76 76),Z1405,Z1405⟩,⟨Z2331,Z5803,Z2331,Z2331⟩,⟨Z3071,(R (R Z6863 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4068 u12 12) u76 76),(R (R (R Z7777 u40 40) u104 104) u108 108),(R u15 Z630 15)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5116,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2509 49),Z6108,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),(R Z7008 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z810 u76 76),Z4518,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1860,(R Z5269 u84 84),Z1860,Z1860⟩,⟨Z2666,(R (R Z6468 u40 40) u104 104),Z2666,Z2666⟩,⟨Z3392,Z7146,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z139,Z3651,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),Z139⟩,⟨Z1288,(R (R Z4912 u12 12) u76 76),Z1288,Z1288⟩,⟨(R u106 Z2172 106),Z5709,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2952 113),Z6738,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3842,(R (R (R Z7668 u40 40) u104 104) u108 108),(R u88 Z396 88)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5017 u12 12) u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2358,Z5855,Z2358,Z2358⟩,⟨Z3101,(R Z6891 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z693,(R (R Z4100 u12 12) u76 76),(R Z7806 u118 118),Z693⟩,⟨(R Z1736 u42 42),Z5155,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2533 113),Z6168,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3260 127),(R (R Z7030 u70 70) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z936,Z4620,Z936,Z936⟩,⟨Z1901,(R Z5299 u84 84),Z1901,Z1901⟩,⟨(R Z2695 u84 84),Z6556,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3460,(R Z7172 u118 118),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R Z7357 u108 108),(R u65 Z21 65)⟩,⟨(R Z995 u24 24),(R (R Z4741 u12 12) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1941,Z5477,Z1941,Z1941⟩,⟨(R Z2777 u22 22),(R (R Z6631 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,Z7597,(R u1 Z195 1)⟩,⟨(R u94 Z1333 94),(R (R (R Z4936 u12 12) u76 76) u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2229,Z5744,Z2229,Z2229⟩,⟨(R u106 Z2997 106),(R (R Z6788 u85 85) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z459,Z3881,(R (R Z7741 u40 40) u104 104),Z459⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z5046 u12 12) u76 76),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2389,Z5982,Z2389,Z2389⟩,⟨(R u127 Z3153 127),(R Z6965 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4178,(R (R Z7835 u108 108) u118 118),(R u15 Z741 15)⟩,⟨Z1797,(R Z5212 u84 84),Z1797,Z1797⟩,⟨(R u113 Z2575 113),(R (R (R Z6323 u40 40) u85 85) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3297 127),(R (R Z7077 u85 85) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3579,(R Z7397 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4775 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2003,Z5538,Z2003,Z2003⟩,⟨(R u127 Z2847 127),(R (R Z6651 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3760,(R Z7621 u118 118),(R Z272 u22 22)⟩,⟨Z1388,(R (R Z4974 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2295,Z5774,Z2295,Z2295⟩,⟨(R u63 Z3035 63),Z6826,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4018,(R Z7760 u108 108),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5069 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2467,(R Z6052 u70 70),Z2467,Z2467⟩,⟨(R Z3201 u30 30),(R Z6993 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z758,Z4452,Z758,Z758⟩,⟨Z1827,(R Z5243 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2635 113),(R Z6432 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3351,Z7128,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R (R (R Z7446 u40 40) u85 85) u104 104),(R u1 Z92 1)⟩,⟨(R Z1261 u17 17),Z4858,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R u106 Z2110 106),Z5598,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6715 u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3814,(R Z7650 u118 118),(R u79 Z343 79)⟩,⟨(R Z1415 u12 12),(R (R Z5003 u12 12) u76 76),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2341,Z5808,Z2341,Z2341⟩,⟨Z3083,(R (R (R Z6867 u40 40) u104 104) u118 118),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4076 u12 12) u76 76),(R (R Z7781 u40 40) u104 104),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5139,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),Z6132,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u18 Z879 18),Z4538,(R u18 Z879 18),(R u18 Z879 18)⟩,⟨(R Z1868 u108 108),(R Z5274 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2670,Z6482,Z2670,Z2670⟩,⟨Z3399,(R (R (R Z7153 u40 40) u104 104) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z160,Z3666,(R (R Z7482 u85 85) u108 108),Z160⟩,⟨(R u18 Z1296 18),(R (R Z4918 u12 12) u76 76),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2182 106),Z5715,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2958 113),(R Z6743 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3849,(R (R Z7672 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1464,(R (R Z5021 u12 12) u76 76),Z1464,Z1464⟩,⟨Z2368,Z5864,Z2368,Z2368⟩,⟨Z3112,(R Z6895 u70 70),Z3112,Z3112⟩⟩,⟨⟨Z704,(R (R Z4108 u12 12) u76 76),(R Z7813 u118 118),Z704⟩,⟨(R u106 Z1752 106),Z5161,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2537 113),Z6255,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,(R (R Z7034 u70 70) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z961,Z4646,Z961,Z961⟩,⟨Z1911,(R Z5306 u84 84),Z1911,Z1911⟩,⟨(R Z2699 u84 84),(R (R Z6574 u40 40) u104 104),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3467,(R (R (R Z7300 u40 40) u85 85) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,(R (R Z7363 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z4746 u12 12) u76 76),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z1948 u40 40),Z5501,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2808 63),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3730,Z7601,(R u1 Z211 1)⟩,⟨Z1356,(R (R Z4957 u12 12) u76 76),Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z5748,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3006,Z6806,Z3006,Z3006⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3886,Z7745,(R (R Z482 u12 12) u42 42)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z5050 u12 12) u76 76),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u106 Z2393 106),(R (R Z6004 u40 40) u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3164 127),(R (R Z6969 u70 70) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4222 u84 84),(R (R Z7848 u108 108) u118 118),(R u79 Z745 79)⟩,⟨Z1808,(R Z5222 u84 84),Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R (R Z6344 u85 85) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3316,Z7097,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R Z7420 u85 85),(R u1 Z42 1)⟩,⟨(R u88 Z1218 88),Z4815,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2025 u104 104),Z5546,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2855,(R Z6668 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z305 15),Z3764,(R Z7628 u118 118),(R u15 Z305 15)⟩,⟨Z1393,(R (R Z4978 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2317,Z5779,Z2317,Z2317⟩,⟨(R u127 Z3050 127),(R (R Z6841 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4046,(R Z7764 u118 118),(R u79 Z555 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5102,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2478 u40 40),(R (R (R Z6074 u40 40) u70 70) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3215,(R Z6997 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z766 15),Z4466,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1834,(R Z5259 u84 84),Z1834,Z1834⟩,⟨Z2652,(R Z6442 u118 118),Z2652,Z2652⟩,⟨Z3357,Z7134,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R Z7452 u85 85),(R u65 Z116 65)⟩,⟨Z1271,Z4899,Z1271,Z1271⟩,⟨(R u106 Z2116 106),Z5623,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2927 49),(R Z6727 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z353,Z3826,(R Z7655 u108 108),Z353⟩,⟨(R Z1420 u12 12),(R (R Z5008 u12 12) u76 76),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2345,Z5813,Z2345,Z2345⟩,⟨Z3091,(R Z6877 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4082 u12 12) u76 76),Z7793,(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5144,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),Z4550,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1873,(R Z5280 u84 84),Z1873,Z1873⟩,⟨Z2678,Z6536,Z2678,Z2678⟩,⟨Z3417,(R (R Z7157 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3680,Z7572,(R Z165 u12 12)⟩,⟨(R u18 Z1303 18),(R (R (R Z4923 u12 12) u76 76) u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5721,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z2972,(R Z6764 u85 85),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z424 1),Z3861,(R (R Z7680 u108 108) u118 118),(R u1 Z424 1)⟩,⟨(R Z1471 u30 30),(R (R Z5026 u12 12) u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2376,Z5871,Z2376,Z2376⟩,⟨(R Z3120 u108 108),(R Z6922 u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4118 u12 12) u76 76),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u94 Z713 94)⟩,⟨(R u106 Z1758 106),Z5168,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2542 49),(R (R Z6268 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3268 63),Z7055,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z967 u84 84),Z4698,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1918,(R Z5310 u84 84),Z1918,Z1918⟩,⟨(R u49 Z2719 49),(R Z6584 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,Z7322,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z7333,(R u1 Z8 1)⟩,⟨Z978,(R (R Z4733 u12 12) u76 76),Z978,Z978⟩,⟨Z1924,Z5454,Z1924,Z1924⟩,⟨Z2756,(R (R Z6604 u40 40) u104 104),Z2756,Z2756⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3688,(R (R Z7590 u40 40) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1318,(R (R (R Z4928 u12 12) u76 76) u84 84),Z1318,Z1318⟩,⟨Z2192,Z5729,Z2192,Z2192⟩,⟨(R Z2988 u42 42),Z6776,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R Z7685 u118 118),(R u65 Z441 65)⟩,⟨(R u94 Z1527 94),(R (R Z5033 u12 12) u76 76),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2382,(R Z5956 u70 70),Z2382,Z2382⟩,⟨(R u63 Z3125 63),(R Z6931 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4146,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u15 Z728 15)⟩,⟨Z1782,Z5186,Z1782,Z1782⟩,⟨(R u49 Z2547 49),Z6292,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),(R Z7066 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u65 Z30 65)⟩,⟨(R Z1153 u24 24),Z4754,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5512,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z2824 63),(R (R Z6643 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z249,Z3741,Z7611,Z249⟩,⟨Z1370,(R (R Z4965 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2248,Z5755,Z2248,Z2248⟩,⟨Z3013,Z6815,Z3013,Z3013⟩⟩,⟨⟨(R u106 Z495 106),Z3994,(R (R Z7751 u40 40) u104 104),(R u106 Z495 106)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5055 u12 12) u76 76),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6018,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3182,(R Z6976 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z750 79),Z4388,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1815,(R Z5227 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2621 113),Z6412,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,(R Z7102 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R Z7428 u85 85),(R u65 Z65 65)⟩,⟨Z1235,Z4850,Z1235,Z1235⟩,⟨Z2095,Z5555,Z2095,Z2095⟩,⟨(R Z2881 u24 24),(R Z6696 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z318 15),Z3774,Z7643,(R u15 Z318 15)⟩,⟨Z1399,(R (R Z4987 u12 12) u76 76),Z1399,Z1399⟩,⟨Z2328,Z5788,Z2328,Z2328⟩,⟨(R u127 Z3062 127),(R (R Z6849 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4062 u12 12) u76 76),(R Z7774 u118 118),(R u15 Z619 15)⟩,⟨(R u94 Z1644 94),Z5111,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2503 u108 108),(R Z6090 u70 70),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3232 63),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4508,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1847,(R Z5265 u84 84),Z1847,Z1847⟩,⟨Z2663,Z6460,Z2663,Z2663⟩,⟨Z3376,Z7139,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),(R u65 Z128 65)⟩,⟨Z1285,(R (R Z4908 u12 12) u76 76),Z1285,Z1285⟩,⟨(R u106 Z2169 106),Z5678,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2943 113),(R Z6733 u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3831,Z7663,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5013 u12 12) u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2352,Z5834,Z2352,Z2352⟩,⟨Z3096,(R Z6885 u70 70),Z3096,Z3096⟩⟩,⟨⟨Z676,(R (R Z4090 u12 12) u76 76),(R (R Z7800 u40 40) u104 104),Z676⟩,⟨(R Z1733 u42 42),Z5151,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2530 113),Z6158,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),(R Z7026 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z925,Z4606,Z925,Z925⟩,⟨Z1896,(R Z5288 u84 84),Z1896,Z1896⟩,⟨Z2687,(R (R Z6544 u40 40) u104 104),Z2687,Z2687⟩,⟨Z3455,Z7169,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3519,Z7342,(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z985 18),(R (R Z4738 u12 12) u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1932,Z5463,Z1932,Z1932⟩,⟨Z2774,(R Z6624 u118 118),Z2774,Z2774⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3703,Z7594,(R (R Z192 u76 76) u84 84)⟩,⟨(R u94 Z1326 94),(R (R (R Z4933 u12 12) u76 76) u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2204,Z5739,Z2204,Z2204⟩,⟨Z2992,(R Z6783 u85 85),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R (R Z7734 u40 40) u104 104),(R u65 Z450 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5043 u12 12) u76 76),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u106 Z2386 106),Z5960,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3140 63),(R Z6961 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4170,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u15 Z734 15)⟩,⟨Z1788,Z5192,Z1788,Z1788⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6316 u85 85),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3293 127),(R Z7073 u85 85),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z7394,Z35⟩,⟨(R u88 Z1165 88),(R Z4770 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z1998 u40 40),Z5533,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2840 127),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z269,Z3756,(R (R Z7615 u40 40) u104 104),Z269⟩,⟨Z1381,(R (R Z4970 u12 12) u76 76),Z1381,Z1381⟩,⟨(R (R Z2264 u12 12) u42 42),Z5759,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3024 63),(R (R Z6822 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4007,Z7756,(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5063 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6030 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3198,(R (R Z6980 u70 70) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z754 79),Z4420,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1821,(R Z5232 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2632 113),(R (R Z6424 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3327,(R Z7113 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R (R Z7432 u85 85) u118 118),(R u1 Z89 1)⟩,⟨Z1242,Z4855,Z1242,Z1242⟩,⟨(R Z2105 u42 42),Z5580,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6710 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3800,(R Z7647 u108 108),(R u79 Z335 79)⟩,⟨Z1407,(R (R Z4993 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2338,Z5805,Z2338,Z2338⟩,⟨Z3074,(R (R (R Z6864 u40 40) u104 104) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4070 u12 12) u76 76),(R (R Z7778 u40 40) u104 104),(R u15 Z632 15)⟩,⟨(R u88 Z1649 88),Z5123,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2510 49),(R Z6110 u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4520,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5271 u84 84),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2667,Z6472,Z2667,Z2667⟩,⟨Z3393,(R Z7147 u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z141,Z3654,(R (R (R Z7473 u40 40) u85 85) u104 104),Z141⟩,⟨(R u18 Z1290 18),(R (R Z4915 u12 12) u76 76),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 Z2179 106),Z5712,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2953 113),Z6739,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3845,(R (R Z7669 u40 40) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5018 u12 12) u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2362,Z5857,Z2362,Z2362⟩,⟨Z3106,(R Z6892 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4102 u12 12) u76 76),Z7807,(R Z694 u30 30)⟩,⟨(R Z1737 u42 42),Z5156,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2534 113),(R Z6236 u85 85),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),(R Z7031 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z940 u17 17),Z4630,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1905,(R Z5301 u84 84),Z1905,Z1905⟩,⟨(R Z2696 u84 84),(R Z6564 u118 118),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3462,(R Z7294 u85 85),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,Z7358,(R u65 Z22 65)⟩,⟨Z1037,(R (R Z4742 u12 12) u76 76),Z1037,Z1037⟩,⟨Z1942,Z5479,Z1942,Z1942⟩,⟨(R Z2778 u22 22),(R (R Z6632 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z199 1),Z3725,(R (R Z7598 u40 40) u104 104),(R u1 Z199 1)⟩,⟨(R Z1338 u82 82),(R (R Z4952 u12 12) u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2230,Z5745,Z2230,Z2230⟩,⟨Z3002,(R Z6790 u85 85),Z3002,Z3002⟩⟩,⟨⟨Z465,Z3882,Z7742,Z465⟩,⟨(R u94 Z1538 94),(R (R Z5047 u12 12) u76 76),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2390,Z5992,Z2390,Z2390⟩,⟨(R u127 Z3154 127),(R (R Z6966 u70 70) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4182,(R Z7842 u118 118),(R u79 Z742 79)⟩,⟨Z1798,(R Z5214 u84 84),Z1798,Z1798⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z6324 u40 40) u85 85) u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨(R u127 Z3298 127),(R Z7079 u85 85),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,(R Z7411 u85 85),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4781 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2015,Z5539,Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R (R Z6652 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z273 u22 22),Z3761,Z7622,(R Z273 u22 22)⟩,⟨Z1389,(R (R Z4975 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2300,Z5775,Z2300,Z2300⟩,⟨(R u63 Z3037 63),(R Z6827 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4030,(R (R Z7761 u108 108) u118 118),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5091,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2475 u40 40),(R Z6056 u70 70),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3203 u30 30),(R (R (R Z6994 u40 40) u70 70) u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z760 15),Z4454,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1828,(R Z5249 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2636 113),Z6434,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,(R (R Z7130 u40 40) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R Z7447 u85 85),(R u1 Z104 1)⟩,⟨Z1262,Z4863,Z1262,Z1262⟩,⟨(R u106 Z2112 106),Z5607,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2912,(R Z6719 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3816,Z7651,(R u79 Z344 79)⟩,⟨Z1416,(R (R Z5004 u12 12) u76 76),Z1416,Z1416⟩,⟨Z2342,Z5809,Z2342,Z2342⟩,⟨Z3085,(R (R Z6868 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4078 u12 12) u76 76),(R Z7785 u118 118),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5140,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2516 49),Z6136,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3249 127),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),Z4539,(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5275 u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2671,(R Z6486 u118 118),Z2671,Z2671⟩,⟨Z3412,(R (R Z7154 u40 40) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3668,Z7568,(R Z162 u12 12)⟩,⟨(R u18 Z1297 18),(R (R Z4919 u12 12) u76 76),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5716,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2961,Z6745,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z3854,Z7675,(R u1 Z415 1)⟩,⟨Z1465,(R (R Z5023 u12 12) u76 76),Z1465,Z1465⟩,⟨(R Z2369 u42 42),Z5865,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3115,(R (R Z6896 u70 70) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4110 u12 12) u76 76),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u94 Z707 94)⟩,⟨(R u106 Z1753 106),Z5162,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2538 113),Z6256,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),(R Z7035 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z964 u84 84),Z4676,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1912,(R Z5307 u84 84),Z1912,Z1912⟩,⟨Z2700,(R (R Z6575 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3488,(R Z7303 u85 85),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3555,(R (R Z7377 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z1129,(R (R Z4747 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1955,Z5503,Z1955,Z1955⟩,⟨(R u63 Z2811 63),(R (R Z6638 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3733,Z7602,(R u1 Z213 1)⟩,⟨Z1363,(R (R Z4960 u12 12) u76 76),Z1363,Z1363⟩,⟨(R Z2238 u108 108),Z5749,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u106 Z3007 106),Z6808,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z3974 u12 12) u76 76),(R Z7746 u118 118),(R (R Z483 u12 12) u42 42)⟩,⟨(R u94 Z1542 94),(R (R Z5051 u12 12) u76 76),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2398,Z6008,Z2398,Z2398⟩,⟨(R u127 Z3165 127),(R Z6972 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4238 u84 84),(R Z7849 u118 118),(R u79 Z746 79)⟩,⟨Z1809,(R Z5223 u84 84),Z1809,Z1809⟩,⟨(R u49 Z2598 49),(R Z6346 u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,Z7098,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3591,(R Z7422 u85 85),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4822,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2027 u104 104),Z5547,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,Z6672,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z3765,Z7629,(R u15 Z308 15)⟩,⟨Z1394,(R (R Z4980 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2318,Z5782,Z2318,Z2318⟩,⟨(R u127 Z3051 127),Z6844,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4050 u12 12) u76 76),Z7765,(R u79 Z556 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5105,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2479 u40 40),(R (R (R Z6075 u40 40) u70 70) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u94 Z3216 94),(R Z6998 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z767 15),Z4470,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1838,(R Z5260 u84 84),Z1838,Z1838⟩,⟨Z2654,(R Z6444 u118 118),Z2654,Z2654⟩,⟨Z3359,(R Z7135 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R (R (R Z7454 u40 40) u85 85) u104 104),(R u65 Z117 65)⟩,⟨Z1273,Z4902,Z1273,Z1273⟩,⟨Z2128,Z5647,Z2128,Z2128⟩,⟨(R u49 Z2929 49),(R Z6728 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z354,Z3827,Z7657,Z354⟩,⟨Z1421,(R (R Z5009 u12 12) u76 76),Z1421,Z1421⟩,⟨Z2347,Z5814,Z2347,Z2347⟩,⟨Z3092,Z6878,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4084 u12 12) u76 76),(R Z7794 u118 118),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5145,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z4554,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1875,(R Z5281 u84 84),Z1875,Z1875⟩,⟨Z2679,Z6540,Z2679,Z2679⟩,⟨Z3418,(R Z7164 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3682,(R Z7573 u108 108),(R Z166 u12 12)⟩,⟨(R u18 Z1308 18),(R (R (R Z4924 u12 12) u76 76) u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u106 Z2187 106),Z5722,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2978,Z6767,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z426 1),Z3864,(R Z7681 u108 108),(R u1 Z426 1)⟩,⟨(R u94 Z1479 94),(R (R Z5027 u12 12) u76 76),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2377,Z5872,Z2377,Z2377⟩,⟨(R Z3121 u108 108),(R (R (R Z6925 u40 40) u70 70) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4120 u12 12) u76 76),(R (R Z7822 u40 40) u104 104),(R u94 Z716 94)⟩,⟨Z1761,Z5178,Z1761,Z1761⟩,⟨(R u49 Z2543 49),Z6272,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),Z7058,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z969,Z4708,Z969,Z969⟩,⟨Z1919,(R Z5312 u84 84),Z1919,Z1919⟩,⟨(R u113 Z2738 113),Z6588,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3495,(R (R Z7325 u40 40) u104 104),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40070 ok40070)
