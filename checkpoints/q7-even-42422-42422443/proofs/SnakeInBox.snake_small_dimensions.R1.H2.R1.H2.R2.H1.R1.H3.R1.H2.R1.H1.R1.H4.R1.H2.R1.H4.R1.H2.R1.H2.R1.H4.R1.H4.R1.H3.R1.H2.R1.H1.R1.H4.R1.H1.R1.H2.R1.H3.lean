import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s25244 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1134996726765027356) (lf 1098979471933276216) (lf 90117)) (node (lf 127005338443943) (lf 756690504405811228) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027664488512300269574) (lf 102262098264122) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980598971) (lf 11408850952) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403029131) (lf 119859854393408) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 774711502937882664) (lf 130303739125901) (lf 130303739125901)) (node (lf 104576584825608357357895706) (lf 105015708942344) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 1062926485121695756) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 92364077334544) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 810742498443296812) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577781927) (lf 90166329573412) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 11006410788) (lf 3440961) (lf 3440961))) (node (node (lf 85837127663781805736230924) (lf 92367030124568) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064487979) (lf 95665565384750) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990771) (lf 12818645052) (lf 1990771) (lf 1990771)) (node (lf 3539313) (lf 93464662868010) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1597575) (lf 783720904101576748) (lf 1098993765584617532) (lf 1597575)) (node (lf 57727112241189) (lf 783712105122873372) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 7516880960) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 114852675792889672658419804) (lf 129749620326408) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 81000834017453136196747268) (lf 138549404860492) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384971431) (lf 819747496258879528) (lf 131403384971431) (lf 131403384971431)) (node (lf 12839492372788973043788) (lf 860280996711710732) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3490073) (lf 738671708923527188) (lf 3490073) (lf 3490073))) (node (node (lf 98966516703364) (lf 95663283355664) (lf 98966516703364) (lf 98966516703364)) (node (lf 1098977826827436180) (lf 94563235102764) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15906726091) (lf 105014769811498) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 90166127984676) (lf 3162443) (lf 3162443))) (node (node (lf 778263) (lf 95663149137944) (lf 778263) (lf 778263)) (node (lf 35738222026797) (lf 98961147297844) (lf 35738222026797) (lf 35738222026797)) (node (lf 9224480056519836713138) (lf 115461539381318) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506557) (lf 12348784696) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630683653) (lf 95668451000366) (lf 945866978596896842) (lf 4630683653)) (node (lf 32438747504683) (lf 837755297698627612) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 119852807929932) (lf 50033618231379) (lf 50033618231379)) (node (lf 1007735) (lf 8707529812508821061644) (lf 1007735) (lf 1007735))) (node (node (lf 5301723143) (lf 119859854573658) (lf 5301723143) (lf 5301723143)) (node (lf 102816619602099) (lf 1134999473396121640) (lf 102816619602099) (lf 102816619602099)) (node (lf 1876163) (lf 765693306889125908) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 134150351650836) (lf 3162407) (lf 3162407))) (node (node (lf 10330428900450345582600) (lf 5100797968) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9076653869361651925142) (lf 810743594733699118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62129722466349) (lf 1564764) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490135) (lf 1062939679261524004) (lf 3490135) (lf 3490135))) (node (node (lf 352291) (lf 100060658843672) (lf 352291) (lf 352291)) (node (lf 68723570810925) (lf 98964100202548) (lf 68723570810925) (lf 68723570810925)) (node (lf 139104664461493) (lf 115461539561554) (lf 139104664461493) (lf 139104664461493)) (node (lf 10939367440) (lf 852036) (lf 10939367440) (lf 10939367440)))) (node (node (node (lf 22541129293831) (lf 981884785264377910) (lf 22541129293831) (lf 22541129293831)) (node (lf 8633913990596238000266) (lf 1134992876326453276) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135158341) (lf 12818571272) (lf 64327135158341) (lf 64327135158341)) (node (lf 8658034801) (lf 115458116829196) (lf 8658034801) (lf 8658034801))) (node (node (lf 3422773267) (lf 5234688016) (lf 3422773267) (lf 3422773267)) (node (lf 64325255864371) (lf 92367030501416) (lf 64325255864371) (lf 64325255864371)) (node (lf 7047258149) (lf 1062930883168428052) (lf 7047258149) (lf 7047258149)) (node (lf 3309875) (lf 8707773011286746021908) (lf 3309875) (lf 3309875))) (node (node (lf 1286173) (lf 783712100156669976) (lf 1286173) (lf 1286173)) (node (lf 66524816023605) (lf 95663149285422) (lf 66524816023605) (lf 66524816023605)) (node (lf 1957999) (lf 97862910967858) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 801731997163995174) (lf 3309923) (lf 3309923))) (node (node (lf 99517413499013) (lf 5637767192) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241696) (lf 100061195894838) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528440393833) (lf 76970377445384) (lf 66528440393833) (lf 66528440393833)) (node (lf 13086916632) (lf 16375513180) (lf 13086916632) (lf 13086916632))))) (node (node (node (node (lf 155655) (lf 92369916002344) (lf 9002956965054864048184) (lf 155655)) (node (lf 100617059360903) (lf 9297915703657241051164) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 5637767232) (lf 1663051) (lf 1663051)) (node (lf 16846250171) (lf 491528) (lf 16846250171) (lf 16846250171))) (node (node (lf 13624270987) (lf 13087211584) (lf 13624270987) (lf 13624270987)) (node (lf 1062944631225090188) (lf 783718699776720936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 137453651968154) (lf 6375899144) (lf 137453651968154) (lf 137453651968154)) (node (lf 3375377) (lf 8707773006888699510796) (lf 3375377) (lf 3375377))) (node (node (lf 83418980732527781374738436) (lf 1134999473395925008) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973740181) (lf 819749695282135084) (lf 101716973740181) (lf 101716973740181)) (node (lf 66528037642281) (lf 1062939679261450276) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 11006607396) (lf 3547567) (lf 3547567))) (node (node (lf 10537353364) (lf 819749693805658136) (lf 10537353364) (lf 10537353364)) (node (lf 94905178124558541550665754) (lf 95665565597742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986896947) (lf 6375915588) (lf 7986896947) (lf 7986896947)) (node (lf 3252619) (lf 1062942977796309034) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 94568939257900) (lf 129749620408388) (lf 1335443)) (node (lf 31338833158153) (lf 810733699129049116) (lf 31338833158153) (lf 31338833158153)) (node (lf 59929625469003) (lf 119854821228608) (lf 59929625469003) (lf 59929625469003)) (node (lf 114852565098911132447113276) (lf 134148203773960) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 774704907278172292) (lf 13087146062) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 837761893963087912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778331) (lf 105012756250636) (lf 778331) (lf 778331)) (node (lf 3522845) (lf 93468420816916) (lf 3522845) (lf 3522845))) (node (node (lf 5838659603) (lf 1135002771930857488) (lf 5838659603) (lf 5838659603)) (node (lf 30239992635415) (lf 94565516804140) (lf 30239992635415) (lf 30239992635415)) (node (lf 16846250187) (lf 12819300408) (lf 16846250187) (lf 16846250187)) (node (lf 3457359) (lf 945846087204765732) (lf 3457359) (lf 3457359))) (node (node (lf 1269903) (lf 95665565057048) (lf 1269903) (lf 1269903)) (node (lf 33539064504349) (lf 981883680853590068) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528306159669) (lf 12818645062) (lf 66528306159669) (lf 66528306159669)) (node (lf 3408255) (lf 557116) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 981880387217866798) (lf 1062964968028864594) (lf 11074183301)) (node (lf 90068884532267570048622626) (lf 9297996768450533867548) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 102157552558725185994768402) (lf 8053981260) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974943) (lf 738667309266403340) (lf 974943) (lf 974943))) (node (node (lf 95667109314694) (lf 10939727984) (lf 95667109314694) (lf 95667109314694)) (node (lf 133603213615283) (lf 92366493548584) (lf 133603213615283) (lf 133603213615283)) (node (lf 1892547) (lf 860285395295158292) (lf 1892547) (lf 1892547)) (node (lf 3244331) (lf 828743699860488212) (lf 3244331) (lf 3244331))) (node (node (lf 6107389979) (lf 7516717072) (lf 6107389979) (lf 6107389979)) (node (lf 35737953558581) (lf 819750793988456494) (lf 35737953558581) (lf 35737953558581)) (node (lf 110016382146554406048989228) (lf 15838576703) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3440987) (lf 7453250308979743342630) (lf 3440987) (lf 3440987))) (node (node (lf 1400995) (lf 102259682131992) (lf 1400995) (lf 1400995)) (node (lf 95509714830349899919687724) (lf 1135006070466052148) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 134706416615604) (lf 6980100188) (lf 134706416615604) (lf 134706416615604)) (node (lf 10939662352) (lf 753734) (lf 10939662352) (lf 10939662352)))) (node (node (node (lf 9740061028098481635332) (lf 107214866579514) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 24741897609229) (lf 85769423847452) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 12818571332) (lf 51132995510293) (lf 51132995510293)) (node (lf 3187075) (lf 134149814779916) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 7516389392) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 1134999473396580392) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852564549) (lf 12819136548) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 1098959680724336660) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 85767007469592) (lf 18143888187405) (lf 18143888187405)) (node (lf 35737953443865) (lf 95665565204526) (lf 35737953443865) (lf 35737953443865)) (node (lf 7584210991) (lf 105015709040696) (lf 7584210991) (lf 7584210991)) (node (lf 3309929) (lf 1062940778772791334) (lf 3309929) (lf 3309929))) (node (node (lf 8412490009117514285188) (lf 8053686296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 102260219052090) (lf 581699) (lf 581699)) (node (lf 13872528070710259515448) (lf 1062930883167813640) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 10939727896) (lf 828760191998033970) (lf 10939727896) (lf 10939727896))))) (node (node (node (node (lf 1106053) (lf 92364614205475) (lf 6174572604) (lf 1106053)) (node (lf 6715398561535624495238) (lf 774704902915325980) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829040082955) (lf 8053686336) (lf 58829040082955) (lf 58829040082955)) (node (lf 68727732019261) (lf 753672) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1155085) (lf 13086916684) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 810740296198815784) (lf 1433647) (lf 1433647)) (node (lf 51133398294557) (lf 12818546696) (lf 51133398294557) (lf 51133398294557)) (node (lf 3522833) (lf 1062926485121892364) (lf 3522833) (lf 3522833))) (node (node (lf 83418980840616371656237060) (lf 94563100622864) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322573461) (lf 837764094328520748) (lf 134702322573461) (lf 134702322573461)) (node (lf 7449976939) (lf 12819185706) (lf 7449976939) (lf 7449976939)) (node (lf 3260741) (lf 6789203550022498926628) (lf 3260741) (lf 3260741))) (node (node (lf 270359) (lf 94565516541976) (lf 270359) (lf 270359)) (node (lf 138001260109979) (lf 819754092523339828) (lf 138001260109979) (lf 138001260109979)) (node (lf 16846332147) (lf 115455096930372) (lf 16846332147) (lf 16846332147)) (node (lf 3506553) (lf 11946131506) (lf 3506553) (lf 3506553)))) (node (node (node (lf 872488965) (lf 94568939651116) (lf 6980075588) (lf 872488965)) (node (lf 101716168335525) (lf 810733702350274588) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458639373) (lf 138546787582016) (lf 51132458639373) (lf 51132458639373)) (node (lf 139105000128748) (lf 134148203970568) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 774704907278172292) (lf 13087146068) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 63225878454323) (lf 837761897721184296) (lf 63225878454323) (lf 63225878454323)) (node (lf 942181) (lf 945832893937762316) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 9932603412) (lf 3490079) (lf 3490079))) (node (node (lf 100065692762246) (lf 98961818288144) (lf 100065692762246) (lf 100065692762246)) (node (lf 101717107957927) (lf 981879282807193644) (lf 101717107957927) (lf 101717107957927)) (node (lf 1941613) (lf 1564740) (lf 1941613) (lf 1941613)) (node (lf 3195219) (lf 1098968476817063972) (lf 3195219) (lf 3195219))) (node (node (lf 2214830105) (lf 98961147199512) (lf 2214830105) (lf 2214830105)) (node (lf 68723570860061) (lf 98961281613876) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528305913909) (lf 134153237332038) (lf 66528305913909) (lf 66528305913909)) (node (lf 3539327) (lf 753724) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1543577607) (lf 98961147199523) (lf 1099008059235991656) (lf 1543577607)) (node (lf 96218878664843) (lf 981870486714056732) (lf 96218878664843) (lf 96218878664843)) (node (lf 133055538421954) (lf 119852807913550) (lf 133055538421954) (lf 133055538421954)) (node (lf 2056431) (lf 93467883945996) (lf 2056431) (lf 2056431))) (node (node (lf 1224996691971784716) (lf 92361661284368) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8929061901273753084066) (lf 92367030435880) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1925283) (lf 81370236354580) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 9002839851673342902292) (lf 3359023) (lf 3359023))) (node (node (lf 12550643867) (lf 7516815376) (lf 12550643867) (lf 12550643867)) (node (lf 35737953558569) (lf 837765192497971246) (lf 35737953558569) (lf 35737953558569)) (node (lf 139104127639725) (lf 860288695843356722) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178845) (lf 11140628518) (lf 3178845) (lf 3178845))) (node (node (lf 88255274414894044227608610) (lf 5100797976) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 516155) (lf 1135006070466281524) (lf 516155) (lf 516155)) (node (lf 8121147507) (lf 134153237332060) (lf 8121147507) (lf 8121147507)) (node (lf 107213926793240) (lf 129755928952906) (lf 107213926793240) (lf 107213926793240)))) (node (node (node (lf 5033271307) (lf 981891933633462330) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964941) (lf 6420241649148895789096) (lf 59926403964941) (lf 59926403964941)) (node (lf 47834326425623) (lf 134153237332063) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293443) (lf 945832893065166860) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 783712100156669968) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286613) (lf 9297942734051098345516) (lf 33538930286613) (lf 33538930286613)) (node (lf 15906676901) (lf 105014366863396) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 7453232293481722200100) (lf 3391803) (lf 3391803))) (node (node (lf 51129237020685) (lf 774711497837576216) (lf 51129237020685) (lf 51129237020685)) (node (lf 101717107974313) (lf 95665028431918) (lf 101717107974313) (lf 101717107974313)) (node (lf 16040911023) (lf 105015709237304) (lf 16040911023) (lf 16040911023)) (node (lf 3211631) (lf 11408998442) (lf 3211631) (lf 3211631))) (node (node (lf 30239724216359) (lf 8053751832) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 102259816497210) (lf 1728707) (lf 1728707)) (node (lf 2056315) (lf 90163980304392) (lf 2056315) (lf 2056315)) (node (lf 783715955829489692) (lf 1062947375842558002) (lf 783715955829489692) (lf 783715955829489692))))) (node (node (node (node (lf 1597573) (lf 92369916395560) (lf 111056849027132) (lf 1597573)) (node (lf 8486322024707295297670) (lf 9297933718055750565916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 7516831808) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727329366109) (lf 1062947375842476040) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 42334217707533) (lf 10939662412) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567594852390) (lf 810740299956912168) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 68725718556749) (lf 129755190755336) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293461) (lf 6567779561946705330196) (lf 3293461) (lf 3293461))) (node (node (lf 85771907383428) (lf 837765192095219728) (lf 85771907383428) (lf 85771907383428)) (node (lf 134702322458773) (lf 94563637657644) (lf 134702322458773) (lf 134702322458773)) (node (lf 8255266859) (lf 105014769516586) (lf 8255266859) (lf 8255266859)) (node (lf 3211591) (lf 828752498369429540) (lf 3211591) (lf 3211591))) (node (node (lf 221199) (lf 819750793317302296) (lf 221199) (lf 221199)) (node (lf 1126004372998078618) (lf 837768492375031860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577880243) (lf 129755190755396) (lf 16577880243) (lf 16577880243)) (node (lf 3375485) (lf 12348522552) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1409392645) (lf 837765199141748782) (lf 134148204068932) (lf 1409392645)) (node (lf 101166412513444) (lf 819740898383806492) (lf 101166412513444) (lf 101166412513444)) (node (lf 61028197556295) (lf 119852807913548) (lf 61028197556295) (lf 61028197556295)) (node (lf 1056891) (lf 6789068428839538032652) (lf 1056891) (lf 1056891))) (node (node (lf 3154255887) (lf 13087146070) (lf 3154255887) (lf 3154255887)) (node (lf 92484965266054652776169490) (lf 92364614402088) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 106994141370981130044981282) (lf 1062926485121916940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 115458653700116) (lf 3227941) (lf 3227941))) (node (node (lf 31338296188937) (lf 100060658843664) (lf 31338296188937) (lf 31338296188937)) (node (lf 135801968418983) (lf 94565516886060) (lf 135801968418983) (lf 135801968418983)) (node (lf 68726792478797) (lf 13557555274) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359063) (lf 945846087875969060) (lf 3359063) (lf 3359063))) (node (node (lf 4362346521) (lf 98964099989528) (lf 4362346521) (lf 4362346521)) (node (lf 35738221912093) (lf 98964100186164) (lf 35738221912093) (lf 35738221912093)) (node (lf 112434528969722038816768052) (lf 1062960569982378058) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 95668450738192) (lf 573508) (lf 95668450738192) (lf 95668450738192)))) (node (node (node (lf 11208351879) (lf 107214464286772) (lf 11208351879) (lf 11208351879)) (node (lf 129205167022219) (lf 85767544733724) (lf 129205167022219) (lf 129205167022219)) (node (lf 1089990970752647314) (lf 119854284357716) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 137455464202430) (lf 9395732492) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 1812111379) (lf 100059182202896) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 92366493614120) (lf 1482805) (lf 1482805)) (node (lf 1876069) (lf 81370236551188) (lf 1876069) (lf 1876069)) (node (lf 3522863) (lf 81370035027988) (lf 3522863) (lf 3522863))) (node (node (lf 12550627467) (lf 7516880912) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136297) (lf 837765195719196718) (lf 66524279136297) (lf 66524279136297)) (node (lf 130307833233580) (lf 105015306403890) (lf 130307833233580) (lf 130307833233580)) (node (lf 3318163) (lf 11140825126) (lf 3318163) (lf 3318163))) (node (node (lf 99517413531813) (lf 7516717080) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564855) (lf 100060658925622) (lf 1564855) (lf 1564855)) (node (lf 7986667575) (lf 1099008064269221996) (lf 7986667575) (lf 7986667575)) (node (lf 13086752792) (lf 129756465823826) (lf 13086752792) (lf 13086752792)))) (node (node (node (lf 5033385995) (lf 13086851136) (lf 5033385995) (lf 5033385995)) (node (lf 59927477723149) (lf 774711499179786280) (lf 59927477723149) (lf 59927477723149)) (node (lf 51133398278219) (lf 90166329114632) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227913) (lf 909804095509397516) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 85769960259600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 810742496161595436) (lf 64325255864341) (lf 64325255864341)) (node (lf 7047274567) (lf 909817291058266148) (lf 7047274567) (lf 7047274567)) (node (lf 3326269) (lf 9002776810074652622884) (lf 3326269) (lf 3326269))) (node (node (lf 85837127537679366701088780) (lf 92363272028184) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 101717040857256) (lf 95665028497454) (lf 101717040857256) (lf 101717040857256)) (node (lf 1657386792662171752) (lf 12818350140) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3441009) (lf 11409260586) (lf 3441009) (lf 3441009))) (node (node (lf 88859811120682653817520134) (lf 6641584557038233780252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940561512599404548) (lf 102262098198586) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8255135803) (lf 1098968476816801800) (lf 8255135803) (lf 8255135803)) (node (lf 107212853215260) (lf 101159633649720) (lf 107212853215260) (lf 107212853215260)))))) (node (node (node (node (node (lf 155653) (lf 1135014318951071772) (lf 945857082321043512) (lf 155653)) (node (lf 100616656707719) (lf 756690504942682140) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736546106338197510) (lf 102262635135034) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846315739) (lf 1062942977795899400) (lf 16846315739) (lf 16846315739))) (node (node (lf 11476770955) (lf 10939662400) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 6641611585233067819048) (lf 130303739076749) (lf 130303739076749)) (node (lf 137453652033738) (lf 101161445556232) (lf 137453652033738) (lf 137453652033738)) (node (lf 3244301) (lf 1098955282677530636) (lf 3244301) (lf 3244301))) (node (node (lf 46732801155093) (lf 92364614205456) (lf 46732801155093) (lf 46732801155093)) (node (lf 93089501971846011145191444) (lf 810742498980167724) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135255904018598) (lf 105014367158308) (lf 135255904018598) (lf 135255904018598)) (node (lf 3473729) (lf 11006427172) (lf 3473729) (lf 3473729))) (node (node (lf 86322065875085) (lf 1134999473395925016) (lf 86322065875085) (lf 86322065875085)) (node (lf 32439015923739) (lf 1135002771931185198) (lf 32439015923739) (lf 32439015923739)) (node (lf 8255348851) (lf 129749620613180) (lf 8255348851) (lf 8255348851)) (node (lf 3178869) (lf 93464662933546) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1204363) (lf 810742501865848876) (lf 6980075580) (lf 1204363)) (node (lf 31338833174537) (lf 9297942725255005323292) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458688581) (lf 8053751872) (lf 51132458688581) (lf 51132458688581)) (node (lf 114852675792889672658419772) (lf 115454224400392) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 81000834017453136398098436) (lf 138551552344140) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 855780147877691534) (lf 819747496795750440) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12839352759550854397980) (lf 12818939916) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3522841) (lf 8707601874500905631764) (lf 3522841) (lf 3522841))) (node (node (lf 1237015) (lf 981880382318559248) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 94563637755948) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15906726059) (lf 1062954526829281322) (lf 15906726059) (lf 15906726059)) (node (lf 3490125) (lf 90166933291044) (lf 3490125) (lf 3490125))) (node (node (lf 778255) (lf 95663283355672) (lf 778255) (lf 778255)) (node (lf 35738222026781) (lf 98961281515572) (lf 35738222026781) (lf 35738222026781)) (node (lf 2007157) (lf 115455096930374) (lf 2007157) (lf 2007157)) (node (lf 3539325) (lf 12348883000) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630814725) (lf 95668451049518) (lf 1062960569982353482) (lf 4630814725)) (node (lf 25841543503883) (lf 837755298235498524) (lf 25841543503883) (lf 25841543503883)) (node (lf 63228026200147) (lf 138546787303500) (lf 63228026200147) (lf 63228026200147)) (node (lf 1007727) (lf 9002677717688710758412) (lf 1007727) (lf 1007727))) (node (node (lf 5301985295) (lf 119859854639194) (lf 5301985295) (lf 5301985295)) (node (lf 100617462112403) (lf 92364211847208) (lf 100617462112403) (lf 100617462112403)) (node (lf 1876131) (lf 9932627988) (lf 1876131) (lf 1876131)) (node (lf 3309863) (lf 6789203541226405904404) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 5235015696) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 810743596075876398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68726792233005) (lf 852031) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539287) (lf 9003074047650059616292) (lf 3539287) (lf 3539287))) (node (node (lf 417827) (lf 100063611633688) (lf 417827) (lf 417827)) (node (lf 68723570810909) (lf 1135006070466002996) (lf 68723570810909) (lf 68723570810909)) (node (lf 138554908754148) (lf 115455701016658) (lf 138554908754148) (lf 138554908754148)) (node (lf 13086867472) (lf 15838576708) (lf 13086867472) (lf 13086867472)))) (node (node (node (lf 13745036271621) (lf 1135007172595253302) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633913991695749628042) (lf 85767544750108) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 105014367084580) (lf 46734814781461) (lf 46734814781461)) (node (lf 8658034753) (lf 9395994636) (lf 8658034753) (lf 8658034753))) (node (node (lf 5570256915) (lf 5637341200) (lf 5570256915) (lf 5570256915)) (node (lf 33538661834789) (lf 1134999473396301864) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852630117) (lf 1098983322371915796) (lf 7852630117) (lf 7852630117)) (node (lf 3326259) (lf 945837291782946836) (lf 3326259) (lf 3326259))) (node (node (lf 15944730714125) (lf 810733698323546136) (lf 15944730714125) (lf 15944730714125)) (node (lf 31339638497305) (lf 95663283503150) (lf 31339638497305) (lf 31339638497305)) (node (lf 7584211051) (lf 105015306682418) (lf 7584211051) (lf 7584211051)) (node (lf 3342691) (lf 7453286337776762372134) (lf 3342691) (lf 3342691))) (node (node (lf 125906229502117) (lf 5771984920) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705601568) (lf 100063611813942) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 70926621122665) (lf 1062926485121237000) (lf 70926621122665) (lf 70926621122665)) (node (lf 10939449368) (lf 15838576744) (lf 10939449368) (lf 10939449368))))) (node (node (node (node (lf 155659) (lf 92364077334563) (lf 9003074058645175894072) (lf 155659)) (node (lf 127005875364007) (lf 6641602571436743295004) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 5771984960) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846119099) (lf 557064) (lf 16846119099) (lf 16846119099))) (node (node (lf 11476885643) (lf 138549404860480) (lf 11476885643) (lf 11476885643)) (node (lf 129753983303820) (lf 9297942731852075089960) (lf 129753983303820) (lf 129753983303820)) (node (lf 1126020317460381850) (lf 12818366472) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440913) (lf 9002920912068589207564) (lf 3440913) (lf 3440913))) (node (node (lf 83418980840616371656237074) (lf 783720896249823248) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 134702591025331) (lf 819749698234925100) (lf 134702591025331) (lf 134702591025331)) (node (lf 13282160193960349040680) (lf 1098983323445657636) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178821) (lf 11006705700) (lf 3178821) (lf 3178821))) (node (node (lf 10537353356) (lf 94562295316504) (lf 10537353356) (lf 10537353356)) (node (lf 94905178124558541550600218) (lf 1135002771931398190) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8255332403) (lf 111063492804676) (lf 8255332403) (lf 8255332403)) (node (lf 3375481) (lf 101167015591986) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597587) (lf 107213927120940) (lf 111056849027140) (lf 1597587)) (node (lf 57728185999397) (lf 810733699934355484) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458688525) (lf 1135026961187029056) (lf 51132458688525) (lf 51132458688525)) (node (lf 114852675792886373586534460) (lf 111056849027080) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85771370446980) (lf 13087211598) (lf 85771370446980) (lf 85771370446980)) (node (lf 8781505959233624260750) (lf 837761894768394280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778327) (lf 76972189843468) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 765693305077186580) (lf 3359007) (lf 3359007))) (node (node (lf 5838921751) (lf 98960341893136) (lf 5838921751) (lf 5838921751)) (node (lf 65424633258023) (lf 94566053675052) (lf 65424633258023) (lf 65424633258023)) (node (lf 16846250155) (lf 1564732) (lf 16846250155) (lf 16846250155)) (node (lf 3490127) (lf 90166128050212) (lf 3490127) (lf 3490127))) (node (node (lf 1564827) (lf 1135002771930857496) (lf 1564827) (lf 1564827)) (node (lf 68723570860085) (lf 98963563216948) (lf 68723570860085) (lf 68723570860085)) (node (lf 68727597867109) (lf 6980100166) (lf 68727597867109) (lf 68727597867109)) (node (lf 3441023) (lf 573500) (lf 3441023) (lf 3441023)))) (node (node (node (lf 90169886736517) (lf 95668451278894) (lf 1098993765584699474) (lf 90169886736517)) (node (lf 90068884478223274941366282) (lf 85767007764508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 138546787516492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 909407) (lf 7453223273088327909388) (lf 909407) (lf 909407))) (node (node (lf 9346855575561) (lf 13087211632) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213631667) (lf 92367030419496) (lf 133603213631667) (lf 133603213631667)) (node (lf 1892515) (lf 801722103908155412) (lf 1892515) (lf 1892515)) (node (lf 3260715) (lf 7453313349478921994260) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957988797898440714) (lf 8053587984) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 31339772813353) (lf 819750795464851502) (lf 31339772813353) (lf 31339772813353)) (node (lf 110016824881924623630434348) (lf 15839256684) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3473755) (lf 97867675353126) (lf 3473755) (lf 3473755))) (node (node (lf 1466531) (lf 102260219002904) (lf 1466531) (lf 1466531)) (node (lf 95509714816837451367415836) (lf 98963563397172) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1135041812513980596) (lf 129755190755420) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 10939727888) (lf 15838576710) (lf 10939727888) (lf 10939727888)))) (node (node (node (lf 1006739467) (lf 102265520816186) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964965) (lf 85769960718364) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 12818571334) (lf 64327672045589) (lf 64327672045589)) (node (lf 3219847) (lf 828739301277106188) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 8053260304) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 783720897457799212) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852564517) (lf 860285396368900132) (lf 7852564517) (lf 7852564517)) (node (lf 3506487) (lf 91270471270436) (lf 3506487) (lf 3506487))) (node (node (lf 33537319477269) (lf 85767544340504) (lf 33537319477269) (lf 33537319477269)) (node (lf 66524816023593) (lf 1135002771931004974) (lf 66524816023593) (lf 66524816023593)) (node (lf 7449731119) (lf 101161445654584) (lf 7449731119) (lf 7449731119)) (node (lf 3342697) (lf 7748542329347709157414) (lf 3342697) (lf 3342697))) (node (node (lf 8412526037914533249156) (lf 138546787221528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 102262098100282) (lf 614467) (lf 614467)) (node (lf 13872496543863466164280) (lf 747687700647411720) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 138551552344088) (lf 9002839868166017318962) (lf 138551552344088) (lf 138551552344088))))) (node (node (node (node (lf 1138821) (lf 92369916166184) (lf 6979878972) (lf 1138821)) (node (lf 8486322024707362447522) (lf 774704903452196892) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 58829174300683) (lf 138546787221568) (lf 58829174300683) (lf 58829174300683)) (node (lf 70926889558125) (lf 851976) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15944059559947) (lf 13086933068) (lf 15944059559947) (lf 15944059559947)) (node (lf 25841409253391) (lf 810740297004122152) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725718605901) (lf 6376095752) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178773) (lf 1062926485121990668) (lf 3178773) (lf 3178773))) (node (node (lf 99516339626131) (lf 94563637493776) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 837764096744439852) (lf 101716973625493) (lf 101716973625493)) (node (lf 8255283307) (lf 860285396771553322) (lf 8255283307) (lf 8255283307)) (node (lf 3293509) (lf 801730897652367396) (lf 3293509) (lf 3293509))) (node (node (lf 270351) (lf 94566053412888) (lf 270351) (lf 270351)) (node (lf 138001260044443) (lf 819754096281436212) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443662547) (lf 6376095812) (lf 16443662547) (lf 16443662547)) (node (lf 3539321) (lf 11946229810) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409359877) (lf 94568939716652) (lf 129749620588612) (lf 1409359877)) (node (lf 101166412513444) (lf 810733702887145500) (lf 101166412513444) (lf 101166412513444)) (node (lf 59928551661581) (lf 5637783628) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980590836) (lf 1099008059235991560) (lf 16980590836) (lf 16980590836))) (node (node (lf 94568470126724) (lf 13087211604) (lf 94568470126724) (lf 94568470126724)) (node (lf 63225878470707) (lf 9297996775047603634216) (lf 63225878470707) (lf 63225878470707)) (node (lf 876647) (lf 105012756447244) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 9932668948) (lf 3522847) (lf 3522847))) (node (node (lf 13745439023113) (lf 98963563118608) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 94565516869676) (lf 101717107859607) (lf 101717107859607)) (node (lf 68727060930667) (lf 778308) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227987) (lf 909817290856939556) (lf 3227987) (lf 3227987))) (node (node (lf 2214830097) (lf 98961684070424) (lf 2214830097) (lf 2214830097)) (node (lf 35738221977645) (lf 98961684267060) (lf 35738221977645) (lf 35738221977645)) (node (lf 68727329169461) (lf 945866978798223434) (lf 68727329169461) (lf 68727329169461)) (node (lf 10938941456) (lf 852028) (lf 10938941456) (lf 10938941456)))) (node (node (node (lf 2617319431) (lf 98961147322420) (lf 2617319431) (lf 2617319431)) (node (lf 129204361732267) (lf 85769423683612) (lf 129204361732267) (lf 129204361732267)) (node (lf 119860928987282) (lf 7516880974) (lf 119860928987282) (lf 119860928987282)) (node (lf 2056383) (lf 765688908641288204) (lf 2056383) (lf 2056383))) (node (node (lf 1224996691971784712) (lf 94560952975376) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929043885775664726162) (lf 1134999473396236328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990851) (lf 105013293137940) (lf 1990851) (lf 1990851)) (node (lf 3408175) (lf 81370034962452) (lf 3408175) (lf 3408175))) (node (node (lf 14698127515) (lf 8053686288) (lf 14698127515) (lf 14698127515)) (node (lf 35737953558553) (lf 837765193303277614) (lf 35737953558553) (lf 35737953558553)) (node (lf 139104127590573) (lf 105015306321970) (lf 139104127590573) (lf 139104127590573)) (node (lf 3244381) (lf 11140644902) (lf 3244381) (lf 3244381))) (node (node (lf 88255274378863047984037892) (lf 5235015704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516151) (lf 1135006070466347060) (lf 516151) (lf 516151)) (node (lf 8121147495) (lf 129755190755432) (lf 8121147495) (lf 8121147495)) (node (lf 95668450738200) (lf 134153975529546) (lf 95668450738200) (lf 95668450738200)))) (node (node (node (lf 2885804043) (lf 107214866874426) (lf 2885804043) (lf 2885804043)) (node (lf 33538124849165) (lf 6641602578033813061672) (lf 33538124849165) (lf 33538124849165)) (node (lf 12618104422856248672278) (lf 76972189384712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3350935) (lf 76971988451340) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 810733698323546128) (lf 12013756563) (lf 12013756563)) (node (lf 64325524332597) (lf 6862999537914772619308) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443547813) (lf 90166329376804) (lf 16443547813) (lf 16443547813)) (node (lf 3440955) (lf 747687705076613156) (lf 3440955) (lf 3440955))) (node (node (lf 51131384569877) (lf 810740295393411096) (lf 51131384569877) (lf 51131384569877)) (node (lf 101717040857256) (lf 95665565302830) (lf 101717040857256) (lf 101717040857256)) (node (lf 131407344877742) (lf 101161445851192) (lf 131407344877742) (lf 131407344877742)) (node (lf 3285391) (lf 11409063978) (lf 3285391) (lf 3285391))) (node (node (lf 30239724199943) (lf 138546787287064) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412128261) (lf 102260219150394) (lf 46734412128261) (lf 46734412128261)) (node (lf 8389615731) (lf 90164517175304) (lf 8389615731) (lf 8389615731)) (node (lf 810737553593761820) (lf 1098976173398392882) (lf 810737553593761820) (lf 810737553593761820))))) (node (node (node (node (lf 1138823) (lf 92369916461096) (lf 1062960569982206012) (lf 1138823)) (node (lf 1384489) (lf 783712101364776988) (lf 1384489) (lf 1384489)) (node (lf 128657491845314) (lf 8053702720) (lf 128657491845314) (lf 128657491845314)) (node (lf 68727329366077) (lf 101162049536008) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 42334217805837) (lf 13087146060) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 9297969753449839362088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995575837) (lf 129749620613128) (lf 51132995575837) (lf 51132995575837)) (node (lf 3326229) (lf 738671707312914452) (lf 3326229) (lf 3326229))) (node (node (lf 98966516703378) (lf 95661806960656) (lf 98966516703378) (lf 98966516703378)) (node (lf 828761849185206420) (lf 94565516705836) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 7181262891) (lf 105014769532970) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 8707691955289546227748) (lf 3260743) (lf 3260743))) (node (node (lf 516123) (lf 837765192095219736) (lf 516123) (lf 516123)) (node (lf 1126004372998013082) (lf 837768494254080052) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16846315731) (lf 129749620613188) (lf 16846315731) (lf 16846315731)) (node (lf 3391869) (lf 12348588088) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483134469) (lf 95668450885678) (lf 1099008059235991620) (lf 2483134469)) (node (lf 12349415590) (lf 819740899189112860) (lf 12349415590) (lf 12349415590)) (node (lf 12322920488879339945998) (lf 7516880972) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1056887) (lf 666609715228344332) (lf 1056887) (lf 1056887))) (node (node (lf 5301739535) (lf 13087211606) (lf 5301739535) (lf 5301739535)) (node (lf 92487031319406406334308386) (lf 981877083783823400) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1892581) (lf 1098983321835044876) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 9932865556) (lf 3260709) (lf 3260709))) (node (node (lf 10330428900450345598996) (lf 100061195714576) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 135801968320663) (lf 981879284820557868) (lf 135801968320663) (lf 135801968320663)) (node (lf 68727060930661) (lf 13556768842) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408215) (lf 9002956954059747770404) (lf 3408215) (lf 3408215))) (node (node (lf 4362346513) (lf 1135006070465789976) (lf 4362346513) (lf 4362346513)) (node (lf 68723839311917) (lf 1135006070465986612) (lf 68723839311917) (lf 68723839311917)) (node (lf 112434676543674628493180980) (lf 1098989372571549770) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 102265520603152) (lf 13556596804) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 11208417415) (lf 1135006073083625524) (lf 11208417415) (lf 11208417415)) (node (lf 6862972516324592599178) (lf 85767678951452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132995625029) (lf 8053981268) (lf 51132995625029) (lf 51132995625029)) (node (lf 8658067577) (lf 9395798028) (lf 8658067577) (lf 8658067577))) (node (node (lf 3422724115) (lf 102258473893904) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286643) (lf 92367030485032) (lf 33538930286643) (lf 33538930286643)) (node (lf 7315726437) (lf 105013293416468) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 81370840334356) (lf 3162419) (lf 3162419))) (node (node (lf 14698111115) (lf 138546787287056) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136281) (lf 837765196256067630) (lf 66524279136281) (lf 66524279136281)) (node (lf 138554371817644) (lf 909832140035276850) (lf 138554371817644) (lf 138554371817644)) (node (lf 3514795) (lf 11140923430) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552453) (lf 8053587992) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564847) (lf 100061195796534) (lf 1564847) (lf 1564847)) (node (lf 16577880247) (lf 666609712007053320) (lf 16577880247) (lf 16577880247)) (node (lf 10939367448) (lf 134154512400466) (lf 10939367448) (lf 10939367448)))) (node (node (node (lf 5033517067) (lf 13086867520) (lf 5033517067) (lf 5033517067)) (node (lf 11068532865973856010252) (lf 774711499985092648) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 67626072694859) (lf 105014769303560) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293449) (lf 945832893065232396) (lf 3293449) (lf 3293449))) (node (node (lf 1220629) (lf 774711497837576208) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 810742496564248620) (lf 33538661720085) (lf 33538661720085)) (node (lf 7047274535) (lf 945860936114782244) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 97867541135396) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 92364077334552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416630952) (lf 95665565368366) (lf 12416630952) (lf 12416630952)) (node (lf 1657395039200723052) (lf 6375899196) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3457393) (lf 11409358890) (lf 3457393) (lf 3457393))) (node (node (lf 88859811120685952352403462) (lf 6715371533333206204444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940565910645915652) (lf 102262635069498) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980599027) (lf 11140382728) (lf 16980599027) (lf 16980599027)) (node (lf 107212853313564) (lf 909828284765143096) (lf 107212853313564) (lf 107212853313564)))))) (node (node (node (node (node (lf 286725) (lf 774711505823563816) (lf 1098979471933341752) (lf 286725)) (node (lf 127005875314855) (lf 756690505076899868) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736550504384708614) (lf 1135009369000935482) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846315707) (lf 11945787400) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624254603) (lf 13087146048) (lf 13624254603) (lf 13624254603)) (node (lf 95119165653132) (lf 783718698434543656) (lf 95119165653132) (lf 95119165653132)) (node (lf 120410617757850) (lf 12818284552) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293453) (lf 7748542315054057996300) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 92366493253648) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 9297969755648862617644) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 66528037642343) (lf 90166933577764) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506497) (lf 111061680865316) (lf 3506497) (lf 3506497))) (node (node (lf 86321998758028) (lf 783720896249823256) (lf 86321998758028) (lf 86321998758028)) (node (lf 67623924949035) (lf 981880383795314734) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852679251) (lf 134153237332028) (lf 7852679251) (lf 7852679251)) (node (lf 3277173) (lf 1062942977796112426) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1335435) (lf 819749701120606252) (lf 129749620588604) (lf 1335435)) (node (lf 57728185999399) (lf 6715425576528734748700) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 138546787287104) (lf 59928551710789) (lf 59928551710789)) (node (lf 114852675792889672658288700) (lf 6174572552) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 95118293049483) (lf 13086916686) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 819747499211669544) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12839492372788973043740) (lf 9396019212) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3244315) (lf 9002749779680795328532) (lf 3244315) (lf 3244315))) (node (node (lf 3691192343) (lf 95665028186128) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 94563771973676) (lf 1499191) (lf 1499191)) (node (lf 16040943819) (lf 1098983323848310826) (lf 16040943819) (lf 16040943819)) (node (lf 3359055) (lf 1098968476816998436) (lf 3359055) (lf 3359055))) (node (node (lf 86441664369572614215221262) (lf 981880382318559256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311931) (lf 98961684168756) (lf 68723839311931) (lf 68723839311931)) (node (lf 68727597867123) (lf 12818546758) (lf 68727597867123) (lf 68727597867123)) (node (lf 3359103) (lf 129754720993336) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000375941) (lf 107214061338670) (lf 1098989367538188362) (lf 10000375941)) (node (lf 58827026571307) (lf 837755300114546716) (lf 58827026571307) (lf 58827026571307)) (node (lf 63227757748243) (lf 119854284357708) (lf 63227757748243) (lf 63227757748243)) (node (lf 1007711) (lf 90169349013516) (lf 1007711) (lf 1007711))) (node (node (lf 11745222795) (lf 1135026963804553306) (lf 11745222795) (lf 11745222795)) (node (lf 133602945179827) (lf 92364614500392) (lf 133602945179827) (lf 133602945179827)) (node (lf 1925351) (lf 12819005460) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 9002812830075578630164) (lf 3326247) (lf 3326247))) (node (node (lf 3959660571) (lf 5637668880) (lf 3959660571) (lf 3959660571)) (node (lf 9076653868811560468630) (lf 810743598491795502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 110016824881924623630630988) (lf 1564776) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359067) (lf 93469628776486) (lf 3359067) (lf 3359067))) (node (node (lf 1351843) (lf 1135007169977434136) (lf 1351843) (lf 1351843)) (node (lf 68723570745373) (lf 981883680853753908) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135041812513980596) (lf 1062964973599031378) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 13086916624) (lf 16375513156) (lf 13086916624) (lf 13086916624)))) (node (node (node (lf 22541666230281) (lf 102265520652346) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 85767678967836) (lf 1417261) (lf 1417261)) (node (lf 64327135158293) (lf 105014769737770) (lf 64327135158293) (lf 64327135158293)) (node (lf 8657969217) (lf 9396092940) (lf 8657969217) (lf 8657969217))) (node (node (lf 5570453523) (lf 5771558928) (lf 5570453523) (lf 5570453523)) (node (lf 33538661834773) (lf 981877085797302312) (lf 33538661834773) (lf 33538661834773)) (node (lf 7315693637) (lf 860280998322323492) (lf 7315693637) (lf 7315693637)) (node (lf 3424565) (lf 945837292588253204) (lf 3424565) (lf 3424565))) (node (node (lf 33537051025429) (lf 819740897712504856) (lf 33537051025429) (lf 33537051025429)) (node (lf 66524279119913) (lf 981880382318706734) (lf 66524279119913) (lf 66524279119913)) (node (lf 7584211047) (lf 1098983324385181746) (lf 7584211047) (lf 7584211047)) (node (lf 3178857) (lf 828753597881057318) (lf 3178857) (lf 3178857))) (node (node (lf 6641602578041397330052) (lf 119852807847960) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806492703664705568800) (lf 100063611879478) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528306077753) (lf 738671705165299720) (lf 66528306077753) (lf 66528306077753)) (node (lf 13086933016) (lf 16375513192) (lf 13086933016) (lf 13086933016))))) (node (node (node (node (lf 548875) (lf 92364077555752) (lf 111055641018428) (lf 548875)) (node (lf 127005338427527) (lf 6862963500321660567580) (lf 127005338427527) (lf 127005338427527)) (node (lf 58829174317131) (lf 119852807848000) (lf 58829174317131) (lf 58829174317131)) (node (lf 2072701) (lf 573448) (lf 2072701) (lf 2072701))) (node (node (lf 13624369291) (lf 10939383884) (lf 13624369291) (lf 13624369291)) (node (lf 1062944631225090188) (lf 6715425583125804515368) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51133398294605) (lf 111063492804616) (lf 51133398294605) (lf 51133398294605)) (node (lf 3457297) (lf 945832893736435724) (lf 3457297) (lf 3457297))) (node (node (lf 83418980840614172431630340) (lf 810742494416699408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 837764092986343468) (lf 99517816152213) (lf 99517816152213)) (node (lf 13282196222757368004648) (lf 12819152934) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195205) (lf 129753378816036) (lf 3195205) (lf 3195205))) (node (node (lf 10537304204) (lf 94563100622872) (lf 10537304204) (lf 10537304204)) (node (lf 102816351084699) (lf 1135002771931463726) (lf 102816351084699) (lf 102816351084699)) (node (lf 7718199347) (lf 111057050353732) (lf 7718199347) (lf 7718199347)) (node (lf 3424633) (lf 11945869362) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7158066364012550996100) (lf 94568939438124) (lf 1062960569982206020) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 810733700471226396) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 8053981248) (lf 59928551710733) (lf 59928551710733)) (node (lf 139105067245805) (lf 115454895603720) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 94567463469188) (lf 13086933076) (lf 94567463469188) (lf 94567463469188)) (node (lf 1466419) (lf 837761895305265192) (lf 1466419) (lf 1466419)) (node (lf 778319) (lf 105012756267020) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 97866467393556) (lf 3440927) (lf 3440927))) (node (node (lf 12282159251) (lf 98961147199504) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 1135001672419475500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15772246187) (lf 778300) (lf 15772246187) (lf 15772246187)) (node (lf 3539279) (lf 90166933356580) (lf 3539279) (lf 3539279))) (node (node (lf 1237135) (lf 819754091852234776) (lf 1237135) (lf 1237135)) (node (lf 33539064438813) (lf 98964100087860) (lf 33539064438813) (lf 33539064438813)) (node (lf 68727597867093) (lf 129755190755398) (lf 68727597867093) (lf 68727597867093)) (node (lf 3473791) (lf 13556596796) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1105927) (lf 95668451344430) (lf 134148204068956) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 85767141982236) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 138546787582028) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 115457138689183988937637950) (lf 738667310877016076) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 18143082815497) (lf 138551552344184) (lf 18143082815497) (lf 18143082815497)) (node (lf 133602945163411) (lf 1134999473396219944) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990891) (lf 860288693830090772) (lf 1990891) (lf 1990891)) (node (lf 3326251) (lf 7748461254658811691028) (lf 3326251) (lf 3326251))) (node (node (lf 10537361555) (lf 138546787123216) (lf 10537361555) (lf 10537361555)) (node (lf 31339772813337) (lf 819750797209681966) (lf 31339772813337) (lf 31339772813337)) (node (lf 110016824868412175078228012) (lf 16376127604) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3490139) (lf 101166210285606) (lf 3490139) (lf 3490139))) (node (node (lf 1351717) (lf 102262634922008) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 981883682867068980) (lf 1564735) (lf 1564735)) (node (lf 138554908639412) (lf 129749620613212) (lf 138554908639412) (lf 138554908639412)) (node (lf 92369915805720) (lf 13556744266) (lf 92369915805720) (lf 92369915805720)))) (node (node (node (lf 1812045835) (lf 107214866645050) (lf 1812045835) (lf 1812045835)) (node (lf 33538124898317) (lf 1134992876326518812) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135043605) (lf 12818571356) (lf 64327135043605) (lf 64327135043605)) (node (lf 3227907) (lf 828739303424589836) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 138546786795536) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412501) (lf 783720898263105580) (lf 64324987412501) (lf 64324987412501)) (node (lf 6778560549) (lf 860288694903832612) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 6789149506826970382372) (lf 3522871) (lf 3522871))) (node (node (lf 33537319477261) (lf 85769423388696) (lf 33537319477261) (lf 33537319477261)) (node (lf 66524816023577) (lf 95663149383726) (lf 66524816023577) (lf 66524816023577)) (node (lf 110620845065368920025317422) (lf 909832140437930040) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3178861) (lf 8707773021182350671910) (lf 3178861) (lf 3178861))) (node (node (lf 8412526040113556504708) (lf 5772001304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 102262634971194) (lf 680003) (lf 680003)) (node (lf 13872528070710259417144) (lf 11006148616) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 756694358065217564) (lf 97861098766386) (lf 756694358065217564) (lf 756694358065217564))))) (node (node (node (node (lf 1204357) (lf 92369916182568) (lf 129749620391996) (lf 1204357)) (node (lf 8486285992611741450374) (lf 774704903586414620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385855918146) (lf 5772001344) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 70926889558077) (lf 15838576648) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 24740957921293) (lf 119857706909772) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049810471) (lf 810740297540993064) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133398229021) (lf 12818645000) (lf 51133398229021) (lf 51133398229021)) (node (lf 3195157) (lf 6272631656766815633428) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626117) (lf 94566053412880) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025317) (lf 9297996777246626889772) (lf 134702591025317) (lf 134702591025317)) (node (lf 7315742795) (lf 860288695306485802) (lf 7315742795) (lf 7315742795)) (node (lf 3342661) (lf 9002812838871671652388) (lf 3342661) (lf 3342661))) (node (node (lf 778273) (lf 1135001672419213336) (lf 778273) (lf 778273)) (node (lf 855786745484361882) (lf 837768491032854580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443662515) (lf 12818645060) (lf 16443662515) (lf 16443662515)) (node (lf 3187075) (lf 129754318340146) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 1135001675037114412) (lf 134148203970628) (lf 2483101701)) (node (lf 101166412513444) (lf 9297969746852769595420) (lf 101166412513444) (lf 101166412513444)) (node (lf 59929625468941) (lf 5772001356) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980590828) (lf 6051198665889813790732) (lf 16980590828) (lf 16980590828))) (node (node (lf 1171471) (lf 138551552344148) (lf 1171471) (lf 1171471)) (node (lf 63225610002451) (lf 92364077531176) (lf 63225610002451) (lf 63225610002451)) (node (lf 942183) (lf 76972190040076) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 9932685332) (lf 3178789) (lf 3178789))) (node (node (lf 18143619751945) (lf 98964099989520) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669479) (lf 94566053740588) (lf 135802102669479) (lf 135802102669479)) (node (lf 62129722712141) (lf 1564742) (lf 62129722712141) (lf 62129722712141)) (node (lf 3277139) (lf 8707773020082839044132) (lf 3277139) (lf 3277139))) (node (node (lf 4362346525) (lf 981883680853491736) (lf 4362346525) (lf 4362346525)) (node (lf 35738221977629) (lf 98961818484788) (lf 35738221977629) (lf 35738221977629)) (node (lf 112434676557187077582389332) (lf 111057050501194) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 92369915805712) (lf 15838576700) (lf 92369915805712) (lf 92369915805712)))) (node (node (node (lf 4764803079) (lf 107214463991860) (lf 4764803079) (lf 4764803079)) (node (lf 102815948431499) (lf 85769960554524) (lf 102815948431499) (lf 102815948431499)) (node (lf 133055068520594) (lf 138546787287118) (lf 133055068520594) (lf 133055068520594)) (node (lf 2023663) (lf 97865930522636) (lf 2023663) (lf 2023663))) (node (node (lf 1224996691971768328) (lf 95660598820880) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8929061900174174208146) (lf 92364748783656) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1990819) (lf 81370236370964) (lf 1990819) (lf 1990819)) (node (lf 3440943) (lf 1098959680723976212) (lf 3440943) (lf 3440943))) (node (node (lf 12550627475) (lf 5772050448) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023607) (lf 837765193840148526) (lf 66524816023607) (lf 66524816023607)) (node (lf 138554371817700) (lf 105015306387506) (lf 138554371817700) (lf 138554371817700)) (node (lf 3277149) (lf 111061815083046) (lf 3277149) (lf 3277149))) (node (node (lf 88255274414891845003001860) (lf 5637668888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516143) (lf 837769591349788726) (lf 516143) (lf 516143)) (node (lf 8121147479) (lf 129749620686943) (lf 8121147479) (lf 8121147479)) (node (lf 102265520603160) (lf 14093615186) (lf 102265520603160) (lf 102265520603160)))) (node (node (node (lf 5033287691) (lf 102265521111098) (lf 5033287691) (lf 5033287691)) (node (lf 59927477723173) (lf 6715389554328785485864) (lf 59927477723173) (lf 59927477723173)) (node (lf 12618104422856248573974) (lf 81370235961352) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3178761) (lf 1062926485121630220) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 85766202163216) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 810742495222071340) (lf 31339638464533) (lf 31339638464533)) (node (lf 1892455) (lf 105014366879780) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 93469494558756) (lf 3506491) (lf 3506491))) (node (node (lf 51131384569869) (lf 819747494782369816) (lf 51131384569869) (lf 51131384569869)) (node (lf 101717040857256) (lf 1135002771931103278) (lf 101717040857256) (lf 101717040857256)) (node (lf 62129856946281) (lf 105015709335608) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375473) (lf 11409080362) (lf 3375473) (lf 3375473))) (node (node (lf 56628540203047) (lf 8053981208) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940565911115702338) (lf 102260353368122) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 8389615707) (lf 90166127788040) (lf 8389615707) (lf 8389615707)) (node (lf 819744752848519196) (lf 97862709444658) (lf 819744752848519196) (lf 819744752848519196))))) (node (node (node (node (lf 1204359) (lf 1134999473395925027) (lf 115454895603772) (lf 1204359)) (node (lf 31338833174565) (lf 783712102841171996) (lf 31338833174565) (lf 31338833174565)) (node (lf 119860392116362) (lf 138546787237952) (lf 119860392116362) (lf 119860392116362)) (node (lf 68727329235005) (lf 4563894280) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 81000833945388945089052676) (lf 10939727948) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11142328850567594819598) (lf 6863008542915004121128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725718556701) (lf 134153237331976) (lf 68725718556701) (lf 68725718556701)) (node (lf 3375385) (lf 7453223277486374420500) (lf 3375385) (lf 3375385))) (node (node (lf 98966046916740) (lf 95662612267024) (lf 98966046916740) (lf 98966046916740)) (node (lf 1098979476296319140) (lf 94566053576748) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16040960235) (lf 945860936517435434) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 9002839860469435924516) (lf 3293511) (lf 3293511))) (node (node (lf 778267) (lf 95661806960664) (lf 778267) (lf 778267)) (node (lf 9224227823600260169882) (lf 837768494790950964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16846315699) (lf 134153237332036) (lf 16846315699) (lf 16846315699)) (node (lf 3416479) (lf 111063023042616) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 95668450983982) (lf 111056849027142) (lf 4630618117)) (node (lf 12349415588) (lf 819740902141902876) (lf 12349415588) (lf 12349415588)) (node (lf 12322920488879339913230) (lf 8053751884) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1056879) (lf 7453151215494289850380) (lf 1056879) (lf 1056879))) (node (node (lf 3154239499) (lf 138549404860502) (lf 3154239499) (lf 3154239499)) (node (lf 92487031301390908245950482) (lf 92366493450280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1925349) (lf 860277698713649172) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 9932963860) (lf 3309861) (lf 3309861))) (node (node (lf 10330428896601853558792) (lf 102259682131984) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7010591510958326464662) (lf 94566053969964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68727060930637) (lf 14094426194) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424599) (lf 1062939679261425700) (lf 3424599) (lf 3424599))) (node (node (lf 303139) (lf 837769590141796376) (lf 303139) (lf 303139)) (node (lf 68723839311901) (lf 98961684283444) (lf 68723839311901) (lf 68723839311901)) (node (lf 112434676557187076642734132) (lf 115461539463250) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 10939269136) (lf 14093533252) (lf 10939269136) (lf 10939269136)))) (node (node (node (lf 91269532598407) (lf 100066497396790) (lf 91269532598407) (lf 91269532598407)) (node (lf 8633913991695816810658) (lf 85769423781916) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045651) (lf 138546787516500) (lf 64327672045651) (lf 64327672045651)) (node (lf 8658067569) (lf 9395814412) (lf 8658067569) (lf 8658067569))) (node (node (lf 5570207763) (lf 4295163920) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579237) (lf 1134999473396285480) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852597349) (lf 81370840555540) (lf 7852597349) (lf 7852597349)) (node (lf 3227955) (lf 1062930883168206868) (lf 3227955) (lf 3227955))) (node (node (lf 14698373275) (lf 756690501989793816) (lf 14698373275) (lf 14698373275)) (node (lf 35737953542185) (lf 9297996778346138517550) (lf 35737953542185) (lf 35737953542185)) (node (lf 1135037413930598572) (lf 945860937054306354) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162467) (lf 129753513033766) (lf 3162467) (lf 3162467))) (node (node (lf 125905692598437) (lf 138546787123224) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806208975238779568160) (lf 100063611715638) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781943) (lf 738667307118723080) (lf 16577781943) (lf 16577781943)) (node (lf 13086851096) (lf 852060) (lf 13086851096) (lf 13086851096)))) (node (node (node (lf 80396297311661228071944203) (lf 13086916672) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 95119232770189) (lf 774711500521963560) (lf 95119232770189) (lf 95119232770189)) (node (lf 67626072694811) (lf 1564680) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326217) (lf 76971988516876) (lf 3326217) (lf 3326217))) (node (node (lf 29138736029715) (lf 810740295393411088) (lf 29138736029715) (lf 29138736029715)) (node (lf 64325524299813) (lf 810742496698466348) (lf 64325524299813) (lf 64325524299813)) (node (lf 6912794663) (lf 945846088077295652) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 101166076067876) (lf 3375425) (lf 3375425))) (node (node (lf 85837127663781805736280076) (lf 92364614205464) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12416614568) (lf 981880382318886958) (lf 12416614568) (lf 12416614568)) (node (lf 1657395039200723048) (lf 12818366524) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3482023) (lf 129753781469226) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 6862945485923151052828) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681115943859833552900) (lf 1135009369000869946) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980599019) (lf 828753594659684360) (lf 16980599019) (lf 16980599019)) (node (lf 107212853379100) (lf 945857082320977976) (lf 107212853379100) (lf 107212853379100)))))) (node (node (node (node (node (lf 90119) (lf 837761900606865448) (lf 945857082992246840) (lf 90119)) (node (lf 127004935774343) (lf 756690507358601244) (lf 127004935774343) (lf 127004935774343)) (node (lf 98531217821735768159698950) (lf 5235114048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250203) (lf 12348489736) (lf 16846250203) (lf 16846250203))) (node (node (lf 11476787339) (lf 10939727936) (lf 11476787339) (lf 11476787339)) (node (lf 129753983303844) (lf 783718699239850024) (lf 129753983303844) (lf 129753983303844)) (node (lf 137453652033690) (lf 12818350088) (lf 137453652033690) (lf 137453652033690)) (node (lf 3326221) (lf 909804096717406220) (lf 3326221) (lf 3326221))) (node (node (lf 83417800140907063963435012) (lf 92367030124560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973740197) (lf 819749694476828716) (lf 101716973740197) (lf 101716973740197)) (node (lf 66528037642341) (lf 1062954526426628132) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522881) (lf 115459727441956) (lf 3522881) (lf 3522881))) (node (node (lf 86321998758028) (lf 810742494416699416) (lf 86321998758028) (lf 86321998758028)) (node (lf 67623924883483) (lf 981880384332185646) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852679219) (lf 12818366532) (lf 7852679219) (lf 7852679219)) (node (lf 3309941) (lf 8707773023381373927466) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1597579) (lf 837764099630121004) (lf 134148203970620) (lf 1597579)) (node (lf 57727112241161) (lf 6862999529118679597084) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 119854284357696) (lf 42336231399437) (lf 42336231399437)) (node (lf 114852675792889672121417788) (lf 129749620391944) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 95118293049477) (lf 13086933070) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 9297978760649094119464) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 105181121517887267174711324) (lf 860285394758287372) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3490077) (lf 91269397528596) (lf 3490077) (lf 3490077))) (node (node (lf 5838675991) (lf 95665565057040) (lf 5838675991) (lf 5838675991)) (node (lf 31339772796967) (lf 981879282807177260) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040943787) (lf 12819251250) (lf 16040943787) (lf 16040943787)) (node (lf 3408207) (lf 909817289648930852) (lf 3408207) (lf 3408207))) (node (node (lf 1269911) (lf 95665028186136) (lf 1269911) (lf 1269911)) (node (lf 33539064504365) (lf 98961818386484) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528306159701) (lf 6376095814) (lf 66528306159701) (lf 66528306159701)) (node (lf 3383707) (lf 134152767569976) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 95668451065902) (lf 115455700992082) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 837755300651417628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102158438020456222141603906) (lf 119854821228620) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 974959) (lf 738667308729532428) (lf 974959) (lf 974959))) (node (node (lf 11745222791) (lf 1135026965952036954) (lf 11745222791) (lf 11745222791)) (node (lf 102816485367955) (lf 92364748718120) (lf 102816485367955) (lf 102816485367955)) (node (lf 1990887) (lf 9932890132) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 828743699323617300) (lf 3162411) (lf 3162411))) (node (node (lf 6107144219) (lf 119852807749648) (lf 6107144219) (lf 6107144219)) (node (lf 1515577) (lf 9297969756748374245422) (lf 1515577) (lf 1515577)) (node (lf 110016824881924623630630956) (lf 852063) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391835) (lf 765703200144965670) (lf 3391835) (lf 3391835))) (node (node (lf 1368227) (lf 102258876825624) (lf 1368227) (lf 1368227)) (node (lf 95507501207548606221221916) (lf 98963563380788) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 138554908754100) (lf 1098993770618060882) (lf 138554908754100) (lf 138554908754100)) (node (lf 119859854393360) (lf 14093533254) (lf 119859854393360) (lf 119859854393360)))) (node (node (node (lf 9740061023700435124228) (lf 102265520750650) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538124898341) (lf 85767679016988) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045637) (lf 1564767) (lf 64327672045637) (lf 64327672045637)) (node (lf 3162371) (lf 129751768203276) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 119852807421968) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299827) (lf 92367030714408) (lf 64325524299827) (lf 64325524299827)) (node (lf 7315693605) (lf 11006369828) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 81370840530964) (lf 3359031) (lf 3359031))) (node (node (lf 33537051025421) (lf 85766202163224) (lf 33537051025421) (lf 33537051025421)) (node (lf 66524279119897) (lf 95665028333614) (lf 66524279119897) (lf 66524279119897)) (node (lf 7584211023) (lf 105015708975160) (lf 7584211023) (lf 7584211023)) (node (lf 3211625) (lf 91264028999718) (lf 3211625) (lf 3211625))) (node (node (lf 8412526040113757855906) (lf 7516815384) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 102259682181178) (lf 565315) (lf 565315)) (node (lf 13872528070710259515496) (lf 9932275720) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 119859854393368) (lf 134156257230956) (lf 119859854393368) (lf 119859854393368))))) (node (node (node (node (lf 77978150488493595035746308) (lf 92369916117032) (lf 115454224400444) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 774704902110019612) (lf 127005875298439) (lf 127005875298439)) (node (lf 43435877294091) (lf 7516815424) (lf 43435877294091) (lf 43435877294091)) (node (lf 68727732084845) (lf 14093533192) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13624500363) (lf 13086867532) (lf 13624500363) (lf 13624500363)) (node (lf 129753983254668) (lf 6862999535715749363752) (lf 129753983254668) (lf 129753983254668)) (node (lf 68725718605909) (lf 115455096930312) (lf 68725718605909) (lf 68725718605909)) (node (lf 3490065) (lf 9002956940865608237068) (lf 3490065) (lf 3490065))) (node (node (lf 83418980840616371454885892) (lf 94562295316496) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322573477) (lf 837764093791649836) (lf 134702322573477) (lf 134702322573477)) (node (lf 1925227) (lf 91265841004582) (lf 1925227) (lf 1925227)) (node (lf 3227973) (lf 134151425392676) (lf 3227973) (lf 3227973))) (node (node (lf 270363) (lf 94563637493784) (lf 270363) (lf 270363)) (node (lf 138001260109995) (lf 6863008549512073887796) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577896691) (lf 115461539381316) (lf 16577896691) (lf 16577896691)) (node (lf 3449251) (lf 11945934898) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 981879287706239020) (lf 115455700910148) (lf 1089541)) (node (lf 57728185999369) (lf 810733700605444124) (lf 57728185999369) (lf 57728185999369)) (node (lf 59929625468997) (lf 138546787516480) (lf 59929625468997) (lf 59929625468997)) (node (lf 139105000128748) (lf 1098993765584617480) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 94568470126730) (lf 119859854393428) (lf 94568470126730) (lf 94568470126730)) (node (lf 63225610018867) (lf 8043618178033072422952) (lf 63225610018867) (lf 63225610018867)) (node (lf 876645) (lf 909832137485139980) (lf 876645) (lf 876645)) (node (lf 3473695) (lf 101165002326036) (lf 3473695) (lf 3473695))) (node (node (lf 12282159239) (lf 98961684070416) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 94563637772332) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224444023324234301610) (lf 557119) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162451) (lf 1062939679261229092) (lf 3162451) (lf 3162451))) (node (node (lf 104463940632718) (lf 98960341893144) (lf 104463940632718) (lf 104463940632718)) (node (lf 68723570860077) (lf 1135006070465888308) (lf 68723570860077) (lf 68723570860077)) (node (lf 68727597867061) (lf 129749620613190) (lf 68727597867061) (lf 68727597867061)) (node (lf 3506559) (lf 14093533244) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1006706695) (lf 1135002774548742190) (lf 1099008059235991644) (lf 1006706695)) (node (lf 102816082665643) (lf 85767544635420) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020456222074355730) (lf 5772050510) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2056439) (lf 91268860657676) (lf 2056439) (lf 2056439))) (node (node (lf 1224988445433233416) (lf 85763786211344) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 6863008549520194945170) (lf 92364614516776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1925315) (lf 828743701672427540) (lf 1925315) (lf 1925315)) (node (lf 3457325) (lf 828743701471100948) (lf 3457325) (lf 3457325))) (node (node (lf 10537361547) (lf 5637767184) (lf 10537361547) (lf 10537361547)) (node (lf 66524279136309) (lf 819750797746552878) (lf 66524279136309) (lf 66524279136309)) (node (lf 110016824881924623227781164) (lf 16375513183) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3539291) (lf 11140562982) (lf 3539291) (lf 3539291))) (node (node (lf 88253503491431971867082756) (lf 1135009369000722456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 532543) (lf 98964100481076) (lf 532543) (lf 532543)) (node (lf 2023543) (lf 134148203970623) (lf 2023543) (lf 2023543)) (node (lf 94568939094040) (lf 13556842570) (lf 94568939094040) (lf 94568939094040)))) (node (node (node (lf 2885787659) (lf 102265520832570) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723179) (lf 1134992876326813724) (lf 59927477723179) (lf 59927477723179)) (node (lf 12544308438262509879316) (lf 12818645087) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3285391) (lf 76970377838604) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 756690501989793808) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 783720901215895596) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443613413) (lf 105014366797860) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 747687702123823140) (lf 3359035) (lf 3359035))) (node (node (lf 33537050976269) (lf 85769960259608) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524279021593) (lf 95663283601454) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040943791) (lf 945860937456959544) (lf 16040943791) (lf 16040943791)) (node (lf 3244397) (lf 101166478721066) (lf 3244397) (lf 3244397))) (node (node (lf 1368103) (lf 7516880920) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1135009369000771642) (lf 1663171) (lf 1663171)) (node (lf 13872528070710125199416) (lf 828752495148040200) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 774708756574732316) (lf 97862709379122) (lf 774708756574732316) (lf 774708756574732316))))) (node (node (node (node (lf 1335429) (lf 981877088682983464) (lf 134148203774012) (lf 1335429)) (node (lf 8486322021408760414342) (lf 774704905868115996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99739700883462732043010058) (lf 119852807864384) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 70926889492541) (lf 16375513096) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 42333143965709) (lf 119859854393420) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049777679) (lf 810740299420041256) (lf 61026049777679) (lf 61026049777679)) (node (lf 68725718605853) (lf 6980100104) (lf 68725718605853) (lf 68725718605853)) (node (lf 3277077) (lf 90169885884436) (lf 3277077) (lf 3277077))) (node (node (lf 810733704834072708) (lf 819750793317302288) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702591025301) (lf 94563100786732) (lf 134702591025301) (lf 134702591025301)) (node (lf 7315742763) (lf 105014769451050) (lf 7315742763) (lf 7315742763)) (node (lf 3162439) (lf 828752495416639524) (lf 3162439) (lf 3162439))) (node (node (lf 221207) (lf 810743593928343576) (lf 221207) (lf 221207)) (node (lf 1126004372998078634) (lf 837768491838160948) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16577880275) (lf 6980100164) (lf 16577880275) (lf 16577880275)) (node (lf 3219847) (lf 134152364916786) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 810743601377476654) (lf 129749620686916) (lf 4630585349)) (node (lf 11342758052) (lf 6863008536317934354460) (lf 11342758052) (lf 11342758052)) (node (lf 12249124504285601103884) (lf 5772050508) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16980541676) (lf 81373255860236) (lf 16980541676) (lf 16980541676))) (node (node (lf 1140973575) (lf 119859854393430) (lf 1140973575) (lf 1140973575)) (node (lf 63225878437907) (lf 92364211748904) (lf 63225878437907) (lf 63225878437907)) (node (lf 942187) (lf 1062954524816015372) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 111060607123476) (lf 3195173) (lf 3195173))) (node (node (lf 31337759285257) (lf 1135006070465789968) (lf 31337759285257) (lf 31337759285257)) (node (lf 100617327796375) (lf 1135001672419541036) (lf 100617327796375) (lf 100617327796375)) (node (lf 62129722712109) (lf 778310) (lf 62129722712109) (lf 62129722712109)) (node (lf 3391829) (lf 9002920925262728740900) (lf 3391829) (lf 3391829))) (node (node (lf 2214797329) (lf 98963563118616) (lf 2214797329) (lf 2214797329)) (node (lf 68723839311925) (lf 98963563315252) (lf 68723839311925) (lf 68723839311925)) (node (lf 112434676557187077582389300) (lf 1062960575552520266) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 94568939094032) (lf 16375513148) (lf 94568939094032) (lf 94568939094032)))) (node (node (node (lf 4765048839) (lf 98966986227764) (lf 4765048839) (lf 4765048839)) (node (lf 129205167038635) (lf 1134992876326354972) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089990970752647314) (lf 138546787303502) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1958079) (lf 101164465455116) (lf 1958079) (lf 1958079))) (node (node (lf 1204243) (lf 98959536357392) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 981877083783987240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929278100447367282850) (lf 909832138022010900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506479) (lf 909808493555908628) (lf 3506479) (lf 3506479))) (node (node (lf 14698111123) (lf 119852807913488) (lf 14698111123) (lf 14698111123)) (node (lf 31339772715033) (lf 837765193974366254) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135037413930598572) (lf 97862910771250) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342685) (lf 115459861659686) (lf 3342685) (lf 3342685))) (node (node (lf 88255274414894044026257412) (lf 119852807749656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564859) (lf 837769591886659638) (lf 1564859) (lf 1564859)) (node (lf 8121147447) (lf 134153237332072) (lf 8121147447) (lf 8121147447)) (node (lf 10939269144) (lf 14093713490) (lf 10939269144) (lf 10939269144)))) (node (node (node (lf 2885902347) (lf 1135014320964337722) (lf 2885902347) (lf 2885902347)) (node (lf 59926403915789) (lf 6862963506918730334248) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794139) (lf 105014366601224) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 1098955282677465100) (lf 3211529) (lf 3211529))) (node (node (lf 14161436819) (lf 85767544340496) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864357) (lf 810742496027377708) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449944167) (lf 909832139095752740) (lf 7449944167) (lf 7449944167)) (node (lf 3277117) (lf 765702102780821540) (lf 3277117) (lf 3277117))) (node (node (lf 85835946946058649289785356) (lf 837761893560287256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12416630964) (lf 95663149400110) (lf 12416630964) (lf 12416630964)) (node (lf 70926084186217) (lf 1098983324787834936) (lf 70926084186217) (lf 70926084186217)) (node (lf 3408241) (lf 111062083518506) (lf 3408241) (lf 3408241))) (node (node (lf 88859811084653856798556166) (lf 138546787581976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953868503918561476612) (lf 981886979388571706) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8389615675) (lf 90166933094408) (lf 8389615675) (lf 8389615675)) (node (lf 89620667170844) (lf 1062947375842820146) (lf 89620667170844) (lf 89620667170844))))) (node (node (node (node (lf 1335431) (lf 1134999476013858856) (lf 115455700910140) (lf 1335431)) (node (lf 22542605918217) (lf 783712104586002460) (lf 22542605918217) (lf 22542605918217)) (node (lf 128656485138570) (lf 119852807913536) (lf 128656485138570) (lf 128656485138570)) (node (lf 68726792364093) (lf 6174507016) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 81000834017453136398098442) (lf 13087211596) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96218744414351) (lf 819747495453573160) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718491165) (lf 860268902083624972) (lf 68725718491165) (lf 68725718491165)) (node (lf 3424537) (lf 7748371182666264117268) (lf 3424537) (lf 3424537))) (node (node (lf 810733704834072708) (lf 95663149137936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098979476296319124) (lf 1135001672419377196) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16846266603) (lf 105014769713194) (lf 16846266603) (lf 16846266603)) (node (lf 3342663) (lf 90164517371940) (lf 3342663) (lf 3342663))) (node (node (lf 188431) (lf 95662612267032) (lf 188431) (lf 188431)) (node (lf 35738222026805) (lf 9297996781644673400884) (lf 35738222026805) (lf 35738222026805)) (node (lf 16309182643) (lf 111063492804678) (lf 16309182643) (lf 16309182643)) (node (lf 3441021) (lf 115461069619256) (lf 3441021) (lf 3441021)))) (node (node (node (lf 2483200005) (lf 95662612439086) (lf 134148203970630) (lf 2483200005)) (node (lf 1400875) (lf 837755296893321244) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 138546787287116) (lf 1728595) (lf 1728595)) (node (lf 1056863) (lf 7748299120674179547148) (lf 1056863) (lf 1056863))) (node (node (lf 5301723147) (lf 138551552344150) (lf 5301723147) (lf 5301723147)) (node (lf 92487031319405306755432466) (lf 92367030321192) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1990885) (lf 860280997248581652) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 129752305074196) (lf 3326245) (lf 3326245))) (node (node (lf 10330428900450345598984) (lf 102260219002896) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9076653869361651925158) (lf 1135001672419835948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68727060930605) (lf 14093639762) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473751) (lf 1098968476817260580) (lf 3473751) (lf 3473751))) (node (node (lf 319523) (lf 100059853537304) (lf 319523) (lf 319523)) (node (lf 33538661785629) (lf 98963563331636) (lf 33538661785629) (lf 33538661785629)) (node (lf 139104664576181) (lf 115455097012306) (lf 139104664576181) (lf 139104664576181)) (node (lf 13086752784) (lf 753732) (lf 13086752784) (lf 13086752784)))) (node (node (node (lf 13745036271623) (lf 100066497495094) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633859947400709554314) (lf 85769960652828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995624981) (lf 138546787582036) (lf 51132995624981) (lf 51132995624981)) (node (lf 8658067521) (lf 111060070252556) (lf 8658067521) (lf 8658067521))) (node (node (lf 3422740499) (lf 5100470288) (lf 3422740499) (lf 3422740499)) (node (lf 31339638579221) (lf 92366493630504) (lf 31339638579221) (lf 31339638579221)) (node (lf 7047258181) (lf 1062954525352886292) (lf 7047258181) (lf 7047258181)) (node (lf 3277107) (lf 909808494763917332) (lf 3277107) (lf 3277107))) (node (node (lf 8043618171440365453450) (lf 774704900767711256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35737953542169) (lf 95662612414510) (lf 35737953542169) (lf 35737953542169)) (node (lf 138554371768492) (lf 105015306584114) (lf 138554371768492) (lf 138554371768492)) (node (lf 3195235) (lf 134151559610406) (lf 3195235) (lf 3195235))) (node (node (lf 125906229469349) (lf 5235114008) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806492703664705601592) (lf 1135007169977516086) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 135805928259766) (lf 9395339272) (lf 135805928259766) (lf 135805928259766)) (node (lf 13086867480) (lf 15838576732) (lf 13086867480) (lf 13086867480)))) (node (node (node (lf 9597722763) (lf 119857706909760) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 774711500656181288) (lf 130303739125925) (lf 130303739125925)) (node (lf 104576584825608357357961242) (lf 105015306240008) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457291) (lf 76972793823244) (lf 3457291) (lf 3457291))) (node (node (lf 29139004497941) (lf 92363272028176) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299797) (lf 8043591158634331406380) (lf 64325524299797) (lf 64325524299797)) (node (lf 16040911015) (lf 105014367060004) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 11006345252) (lf 3408193) (lf 3408193))) (node (node (lf 85837127663780156267462668) (lf 92366493253656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1531963) (lf 95665028513838) (lf 1531963) (lf 1531963)) (node (lf 1657395039200706664) (lf 6376095804) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3506545) (lf 134151828045866) (lf 3506545) (lf 3506545))) (node (node (lf 96218610196615) (lf 756690503600504860) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736550504854511682) (lf 102260353433658) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980599003) (lf 91266444738568) (lf 16980599003) (lf 16980599003)) (node (lf 981891931620196380) (lf 101161244262456) (lf 981891931620196380) (lf 981891931620196380)))))))
set_option maxRecDepth 524288 in
private def p25244 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfbc20d433f87b20cfa1a1c3d906850d161ec834488a30fc4228439d87ae0e721cbc3d7072d0e561eb8394842f071c10b4213838e084a10cc1c7043109860e48260859f072c16742d383960b4a229c3f108a508460e38210867b0f6419e434187b20d0216bc1cb05ad0b460e582d085ab072c16a42638392098a20fc3ef083d10861f7842088af0fc422b505f87de417a5eec4f117b9440e0e49102a1af13cc86b50b9839642e28a7cf0f08da3c0234fc78f0d3d453678786191e11452e02083faa293043c8a3ce3107f51d063ad87408dd31e3c3745145849e0e528a1c0651c0d45060a88184a27f08441098011097607aa89ec5b922770fec89cc7130f0d44de06d8aa4a26b1a643c3513382b60482898c1cb0c0217ec16b512f818e031401643fb87ce0fea896cebb1f6205bc731512b8bfe18ca22ac3f108a944a625d80b2a24f05140bd46a98e121aa2892c1490bf2110423f50218c020e5a750cea11e523a6c22f8f2a8f1b1e3c3c649bf937e40844bc835512e940861b6835b153d26fe1b7835906d626fa589c6db0e152a961f38041021a38c41fd44558b3e11524e1caa51385291e5898a55148e0e8450b50179daa40842319016a23b3f1476084631fb5115607b84549627447458e83a316252f76023828301650e661eb83988d9b1bec3664aa597ba0da41a98aa497bb2afc1ab8bdc9387270c4c0835113b5448e0768456a243140427f8658a23f093c1cb42bd83860af288ec3ad07722fb288dca6b18060e8c611511984f2391288bc3f101da115288ac60107313a868898e9f08b63a82889c46908c63ce2888cc1114be0e8c5fd510f8a2e070413790a0a21b0fc422a510b8ed219ee3ac867aa0f315f4368d0790da1442605c829c87370f5c1cd510787ae18041cd510582a2062a881c52d011e0982880c65b0b5e1892154c3db055143fe7288e5904de399a87ec4df0a1943ee15290f98ae215bc26b43f787ce0fda73cc1c100de09324dcc9b91cf239f42128e909cf326e473c84231d013a2626f83fa9cf310a44dcce891d0e10bc73c49ada0d626b44dc8b9106da2e4a4dcc35306b62eb24d6d06b137226b41aa89aea1ef012408b50f59ea2089c7e050f38856109c81950f1807a43aa877c3d70b2216541cb50ed838201ec12650eb89ca0ff2389c7590e251a663ac8698a1d3011c0f241ed808e07b2873c3e7086205c484890b71c631c5434dc6fb0d3538b67168e3108c23892872c56907aa02e414d50e38cbe0f82870c0a51bca016401650d7838a0c6486b50ad89c600d485650df89c6186c2a650dda0fa1ad286dc6db0d25092e03d824a8db71e5436d50d9838a0c4c86bc04903d5116607b8458865b0f4c19646778cee1c3286ac03707f1434e016906f059a0d02868c0470165433e042841ca19b054c0a7841ca1971bf4864c7a70da1431e83c872483d317f42fd84d6816707140f440af815e004c0594215838e0852862c085083d430e0cc80d0a18317fc31a50bf828e120285ec085084142ee0229083005942e62cf80f705a5428625c90a10a9942de176846d01b6043a85ac4e103a942ce0e990b180ce42be35b86778f2e19da856c1bd05fa09d40eb50ab837a1ad4385876503aa0fec2d8850ca1531dbc35c50a78e721e9c34e50a5845a074a851c6690e1542863b687950eb9427e0de82fd04ce075a84ec3f92137153484cc70f0edf1e243b7509785fa425630d85ba8d8f4254363466f8cde1e142dd47218e4242563ca870aa1271c843ca86b4a12313a4020846d07f9423e23280dd021d4236275830103ad422e08786bb0d2f1dcc34b5087824e175409f85ed0a9f1a843ad8790824317fc243411b8242005408d40a9810602a22a5c3ef210d12be2a784af0a95422628a84290a99421e296808f083d42068408e5aa10b18241cb508381d2039c0d7508185063f0a153c3db054d418e1378ef69bcb060c05281af01ce071c055802d03063792362c1cb0622418a339c6730d891c763ac871ca0f31e9c3ba47178f2a1c82334c6690e2d0016002800305ce41e283fc7170f2a1d9283ec7950d8d41ee2148fbe8e6b19bc39a476789f2100a335c66b0ecd41e61c08587057d1b7e33786de8e3319ac38c50778e421e543b642a387b60a8a83ac6610bd11b063ca86c0a0e71b74364c7890d9141c60e281ec8d1b13ec286455f8efa1a322adc55f097a156a837c12f025a00b2836c5ff0b9b054c24345c78dde1e9c3cc43e3879e0f8a1a7c5cd097e171a1a5c34b06c20d241ae8aa486970d3c5ee834b157d0d3e1a78365153d41ae835906d06ce0d3c4df506da0d62f741a689daa0d70d841a4835f138541a672882771ef9419e7228f0d04e23bd2832c3a717d1418e075859505a541860d3818aa0bf053c0a98420a0b706a40c54feb88ce116c8044e759fd639d421890249fd710cc2178e729e3b0cc41bb41d3837a074a165c1c7098e0b2c10c4f159e2a3fac82d8f2505ba3fca78acf1d05e60b6c1778f14a0b3416417982ef1e1d417644b84411125416e17082f71e25415e77f82eb1f193fae82b8f1d9e3a0b9c17e8f109e3b3c741718feaa0b33bf417e8fa6a0af3c5c7f482eb200138d602c8de580b606ba6eec045023d376e6ee8ddb006200d471a4ddb9bba379401d8dda9bbb00cc01c803f1bb9415613c826f1ca1414e13782751de9) (q (ReplayFast.packedGroup 6 0x28cc49a8b45179e1e0433291ab235e0dd4298828122b20a9c2b090f121c50dd65dc8935175a46b45e98b450c6a430432885fd179a42f41ba80b501a22f04344856708161c9421d43759772029405383db175a216442b82a91bca06240a6802d03fe082454c8b9306ea0d445e0840b1f3946be5198935175a2f3c5a28781235646b45e98e6303162ee472d842f0846399c72f855120bd46b63328b45177214f48ac9193173a0e948bb5159816a456487151ab946602445dc818b219a467a8d4c2411ee1469e20591a58ad610ea2ccc5990cb1468e0249070a34314348cec66b0d6d464e0a89192968b06ec5d64781926a2d1405c8bcf175a19943c08b03216e03448b591750d1209bc86490e4a16f42dc49a4781979e2d145d686650ad224d405c878101a21a242af868f21921c0c3bf879b07ca15f40f78347044a08ec54c478194662d14048878117a6062c882814f233a15445dc905f233f467c218842b1f75467e7df84271f9946761458635233714ac1314781979e2eb43328569126a02e4519860d177214f42bd877f0eea1e0434790c90e0e034c872879b07c60f94111823f074a2a641458285173a07740a88555232f18241cd516b817215a48714a33926a28cc5dc916b179d45be127916f0352441a8bcc3bd0cbe0f8a8b5d179012e465c5a28bad03660ee41d183bd16062e745e9824f220e06a48b78561178202ec8b59199a23e03428bcd1791759465e5d68665036602e42b49175232a438c1dc83a3077a1a242af868f0a622c0c5ce8bd321921c0c3bf860121ca1e6c1f2857d0c6208fc11290ef050e2a640ee85c8a32b02e40685193849e45bc328839aa32317dc1c5518f8a4609728c6c65f23170f8c31391898ee21bfa8c3c1bb013245c28b5c60122d5461615182a90ade09828b5c43b0812102c8b58bcca30706648b851818d7e1c528bfd0e521921a228bec5f9081612028bdd06f068545e633281b51772025c8bbd0f122e1122e305848aa2ab159c8aa5175817245c28b9c045015545c61f186cf01a145be12782a6a2db45142bd516b82ba12223d1c6270d531aa43d1516982921202861d0c302f9459e093813ea2cb13c40f3516382a612228b0c5670875457e0a3849722bb17d4240515ba15215328acc567178115fe080817a8af315fc31e8578a2af19941f146cf8d1e1c1213dc3e304f61b3c3815155817610ea8a9c7730af9454604280b0a28b1c1c3c0513d88fe1c2a350c6a10e0944962b3857ca23f1c943445119812214c4144510981a643842be47358e6a1c4287dc5f508e943ce1138f0aa1e302ec5e050eb8e261aaa366c6cd0d59439e0d2875ca1c703442bd90e18d221e0286ac4e92279434e2fa877aa17f02ec06950b781322ee285acf01215713a4787509f88c23aca84ec7710c55425e02290e0a11b13a48554e8987b2434a4e1c3e721391ec61ed90fa8f5f13ac84b47ad87ae45123d5c4a922491ea621690f28f4f10cc87847a5806e3a223cec27522311e6e1ea91088f2f0f6c88f4795937e270a3c7c3cf21c51e261f390ea8f0b0f9c86a477d8082439a125c51b04951dee25490be8ecf0fa43b3475b807e42323acc4eb213d1d360de90b48e13010485b42b983860ae20e7c1bd039d0f961e783e485370f5414d424983820922126c1c104990ffe1f483fe880b0fa4202432f87a60cba0fcc1bf03f107de0df81f683f706fc0fd429d87aa0a7214cc3d5053107560de81d483a306f40e842478382091a0ebc1bd03ad0afe0e182be8577070c15d43e1879e0f821efc3cf07bd0f761e783dc87f30f9c1fc43f587ce0fd21fec3e707f9112e1f6844a88030fa4200440387d2100a203c3e9080d111e1f68446889f0fb4227444987da1122240c4a9090110ee256843a8cff1c2433f47078e121c1a376c7090dd91b6638486d88d471c2435146918e121a420d2c75b03491a9e3ad86a68e471d6c391472b8eb61caa37dc75b0e991a3e3ad868e8d431d6c35046f98df61be235fc6fb0d7d1a1e37d86868cfb1bec33e46e38df61b8a007c759001d1a163ac868480fb1df403e47738efa1dea394c77d0e511b3e3be86ce8dcb1e3c372473d8f1e1cf23b8c79d0f351d1e3ce87468e6f1e7439b46f18f3a1bc2358c7a70d6119b63d3866c8e8b1e9c3a247398f4e1ce2392c7a70e491bbe3d386ee8dcf1e9c37347638ee61e123aac7730ea91bde3b986f682971e240a547538f121d4a341c7890d0515b63cb856c8d5f1e54357447f8f2a11fa397c7950e5d19363d6864c8ec31ec4326475f8f5219323aec7af0c991ace3d5864c8d631e94326456d8ee215b225cc75f09711abe3ae84b88d5b1d8c25c46ab8ec212e20d2c6b103491a9635781a48cff1acc0d246718d5a0692336c6ab0349052e352814a80fb19fc03e400f8ce2003a333c66d001d11fe333800e87130f441c4438b87a20e2a23ac4a908fd11ce2558472887b12ac23a4417895a10f21f5c3eb082d10661f58418882b0fac20a444d87da1132810c3d7204144561eb9114a2470fc489141ed838a07b2874c1c521d143b628d90eca19b0fbc86650cf87de433a22cc59f08b142f61f790bca1230f9c84850c587de4312842c3d721090a961ed82a485570f6c15541eb838a07aa0f2c1c503c9079e0e281e684b7072412d425f8392097a12ec1c904b910761f7841c8837) (ReplayFast.packedGroup 6 0x131420f8c8c855f010c1f38c6903861024212851518c6162c15782b10d5531a627c8c8a98c7194c1eb865707b20f6c13282b7098a14bc10c801b04b5162e212804303ae162635e82b18e260fe2157c3d707b20ac41578bd4856f0f5c1ed826504d6097468842b587ae0f641ed8589043608b4108821319e2341c026801b098a13d401b826319ca0ad420f8cf6856b145c1f381c307ae0f64212807b07f21c2c357847f056e0ad45ea458998e234d41e68c6919e2318c683858b0b1233da2c5c03709f201541f481c3084a14541fc870b0e2a1c3433486af0cfa4a3a2c4c03718c613e402a83e903860f349278ce50a2e363c3b486ab0a1614342c6858b0b1219842ba875d0e8233fc1fc870b0e2a19a433e8405243201a26ccc4c50431363e389878519ff10bc67f4caf806e1af43898785086610948bb4c6989f20fa40e18653079a06ac01a8caf18d2366494a92910d6a34649278d8b0a2a1abc2c0858d1b1e122422852958e9a4a4e1718d78995f36dc65787849b6f00d41ec87150d7e1d3416c82dd06ee34a2657c03509f201541f48caf0f4a1c2c38a870d0cd219f435f866b0ece01a403381d30a1614340db80bb013219842a0856721c532be01a8caf1b6e10cc21291770e9a074c171826b1a2d45de27c80550d6a1af435b86690cf619ac3b3806900ce142c0db80bb0aea45da6dbcdcb08d2116c66f8b451b8932be27c83e903860f5c1ec83db195e493c6db8427196e4924041826504c6074c28784c5099a1ad410c86af003a16348868dc4a49f0f5c1ed8cbb8a5a023c1314caf8866109465d8083011e32ba65dc3d707b6098c2968d3898e30f5c1e683db1b3a36c46388d0b1bb20f9c021805509f24a4469292930f0a10cc2128cbb1b760214927529387b21c54386867d0d7e19ac034874d0a1a0b641b383771aed4a4627c80550386145c13581d30d6a1af435b86690d5e19ec947c66b0ece10142c6858b0b1201a4285850d0ace486433087410eb9371e8868dc6a51b13e41f486af0a36145c20f8db6a517145c35752898d32043a943c23121b14a164f4928397c60d4c1ad8c10a503131c16b51a189c246843a650afa15e074a93fd10d1ab949f6262801b043149ee29090bca113139c0eb90a9211149e600d80aaa4ef01c435e8685014149d66f281d687ff13e41ff527380e20282938c3d907b649be5a4835b133949b62c985c2a4d70f5c1ec926981ee167c16b52678a421552932c0010006093483982bea4c71b643b0526187ae0f6c4e3899d0482262a924c3d707b6492292fc3d9163a0d4c585525d87ae0f6c8c7525b86aa0d4c08691350b7149662ca82d0a4af13c414181eca4ab0e8c5cf49c389ca270a929c60d0b9549461c082bea49f14b4131524d87b20dda925ca29144e0e9451a52498106096a923c4f9248b0154202524389f243f2920c58d01ca112a91fc0ed023948f63b186baa477164c8915239a4720d441ab89aea47325cc1a98a90a46f13cc0f552358ad215ea919c3b70f1d48c61e885f70d611b9e37386fca45f19948b8c1bb22e148b68c081d2a45707240e382a4a45311042059227891a41022ccc59d0b3148962fb8626a38b00b489791c4a4470a9c15482530402135a8d2c0c3234910f62ea81270879488603490af03a9487e029803700d219dc1fb521d82ba182c24346cf8d9e0f921c4c1450bee0e2290dc5d902560cba90cc1270baa11ca90bc49f0f45485629e897aa4270ab42d18320a42308a4785520f89da0fea3d1c3b10f4548367038fa3045a3bf2905d06f005a0b0c1a050bb8106072485d520986b604942eb832ea24b142489252078baa17a2902c14d030903d64dc87a9205610cc82140f181ea03c40d75203831644140a78260a40306e41db865f06be0f828ffc3d702a206ba8fec151073547ee0fe82aaa3f344e42da51f784d233a28faceff1cb209a47b851f3861a468a8f8c2d923aa3c528f7c38b07c61bc437f51ed810647aa8ddd1bb07f147ae291825ea3d3054488a51e78b2a17228f2c1bb21ca199486486fd07c9478e0d9865d012e2f4a519c6b11465430e0d9868f0d4e430a5dcc15117714786127839a8dd704ac2ec81a50dd60cb28efc0c704120aa254cca9901a1477602981f8a3b70a8c0d68344a3b317d431351d78c9e176c88b8486a3ab03ac16751d3a25e0aa28e8c3f107de12128e7c1510311473633f872c82fb1aa40be47a3828a17dc3d1817ca3971a7c33851c9808a02a28e3c6a90c49471612882a6a38307f415282a30caa47028e1c2a9238306b41a151bf8d0e1c528dec6430c4d46ee28691b98cd61c328dbc6530c6946d63048257073546ce34f91b18e020f928d7c153031546b6075811ca35712f426685c8a33313cc0f3519189e241c28bbd1990875456611f839aa1e3019406950b787c605f435387049cbf02ec0684de5a3020fea5e9c53d22d52f3e02481ea9773093c8834b9d828a2e725d6c14d029e00b25cec3b123212d162c99116960706bc19b82aa9533157c35247278e8e1c9a519c7750af524d60a8910690af193c31a437586ea2c0c5d68a33126a2f3c33290b710ae2ee42a08a9917a62d141d08b9d02a244545e6c189178303ac5c9c04502392d165a29176953318341dd855b1f692166300863490af2eb472c83a1220a2e723c0ce631cb6108c72f4375975a))) (q (q (ReplayFast.packedGroup 6 0x1c7435549bd881e338c2348dd08e37099436683d906f6168c18f46cd83860f9c1eb83db04c60c4c86b8d151aee359c2c38381088a169e20f8d6c897319bc38d44458a361b34876404d806e0f9c1eb83db07b2084c26282110036098c27a84c7097600740268c71065e0adc6ac8d511a26436420781c11992359423683fb0e1619a4202841f1ab6146c03d86af08fe111493f432f87b21e5412281d919dd09166a282b71a6226f41188d290b4e26f463e8c6304360cbc01b83e707ae0f641ed8d351a2213e467d81c1026e331433a8d4d135a179418690fd24be349c695866b0b0e0e0425c824516b5318e01b89bd0462086c0248d29198a45dc69a49bd87b20f6c108801107b20f6c89482128b4f169c01b8c7c8ceb13cc18c90708b4f26f42d3821b0462318c69485a7043619f43b586750db60cbc69a924319de0b6418c830f1a2231f46628d2b1a4e04dc1c080db24c20d5415c4c638cfa1c541fd8c631b62119c6d24c638cfa34a43b592430bca35324dec3d907b612ec109823103be1bb64d68d288ce3318c6ec45a787b20f6c108801101650cbe1eb83d907b6097493e825a856f0cbc6ca84e909ca375c6e9840f056e348428cc27f24b9103e0e383d907b608c418a913e856f0cbc6ca84e91bae36a464a8037096235d42078cff1ac60adc6c0440f9aea32541eb83d905b20c3c18c8d631b02336c1c0813701b6271c4de82bf06a21b84206c67b19f50cbe26f8d30856f0b6c656400f801e0ac615884e109be33c2158cd9509da340a007c00f1a890abe374867081bf13142aa400f9a1a33a40de8cf5055e0adc0078d3107ce010c15881d50d6a1af435b86690db619ec389866b18fa1e143d2846d08ce11842078c6921fa142c2f085e30b4e1abc2b180df00aa33ec201840500ce103405d921908760aee394873e81bf0d1c1e68c6b18ee334c68d83090a3235646be876107021bb415f82bb01be0cba634c4f91a69103e2d1840f09f23684935831c881f43f42f28d708563010c1f381bd07ae0f641ed821b045a08441098c7118d2006c2628c7f04c6161c63d840f0d6a1abc28d82b0881f0f5c1ed826318f61d64642400f9a1a33a415782b7081e003c3b586bf03aa0744021826524ba34641338d78881f0f6410d822b045a0dec640400f801e34c2094c4ef0b8613342aa400f9a1a33a467a82af056e010c0ea86bd0d761c4c37b83fb07f2003c6d88c771a3604a466983111ab235f46d2838104ce126c24c83ca825311a46d2400f9a1a33a402182af056e075435e871307f20fec35a866907ce06f427c8ce50a16357407d846308d2363c1a3800f00aa3242007c661080610142b385d5240e1e443a0872b08e6067c094843b081e003a6c7ccf5063649ac6de4d5d9a1a0abc15b8ce919ca13e402181d50d7a1c4c1fc867b0d6a19a467a85311aba33146c78317193936b61eb83d91b3f03ac16b4d8f9922108c11e82b09abb198402a8cfb00ce100c20281b70ace1b446a9836d24e1354e09392070f37153c09d46d1a46a1b443cd4be586a22f92685c52121892a3691c8a8c9a0f11b489b4cf5a49a33d2672c04319ca075267dc05500d133d66948cef87b226b2675c03f026e08a49104cad87ae0f641c08b95171e0d541ba4c77a4ba0a049278cad084e367a29cc4cd0b890ade16c8cff056e33c49498d54856f0adc16c8cff19d614e49268cec8a730b6c67742b785b214e415b82e305ba31da64cc011003a047263bd24d1acd0ade67f8d651ac60adc1168c7e856f31dc02182b703a531de132925d1a26099c6a942b789de1af438983fb0b92164c6ae845b1abd0abe15782b719d214e616c8cff05d6349a15bcd31055e14e469a8d45056e341c63b8c9899cb1adc335924298ef010c1168db707f6318e2338dca856f3514674858707ae0f641ed82b7043608b4108821318c6006c262851704c631ea29cc2af0a72340c6b1804324d631c46e0821b19c914e61f38c7719ea35646d681bd008649ac6388da10436161423081d50d6a1af435d87130ec61e943c485bb18d214e43574c779a4e49ac638821b18ee341c6e2804319cb118465ecde503a931de638821b24d613e41f383d707b20f6c15b8cfb0b0a118463b8219098a131c16b802301d6098c65e8ce50082070428b90eb07f531de1f383d707b20f6c00d801d05ae31dc26687a504c61c2c67281c1251931c61eb83d907b60844109801d25010ade02181bd09f20f9c0ea908d0d7a1adc389866b07f60fe4921850b0b4e14d435742af87ae0f641ed82af18e2363c16c8d27056e007416b84c70b2a084c6ce8db1193a342c6ec821b006e32bc0ea42b79b1e349c15b8d30a2ef015409b8068856f0f5c1ec83db0432131c16b80eb0422086c93582d9056e341c6e28cdf00861d342c5c4631bc90ade1eb83d907b6086426382d70046131416c8ce9056e162c20f8d389b1f349c67fc3d707b20f6c67bc2d1059e131c646c01d0431322e1eb83d91b3a49646aa4c7187ae0f646ca8d031bae374c6b1804324d6165416883111b820b6466d8d8108c609d493a42af855e351215ac08304c50abe15a8ce91a62352c1578d3918e2086c1584c71a49e010c63d826b03a61af438983f9085e3242631c2af00860f9c63481c307ae1ab435f82b10436074c132826b18c6440c63d42b187b20f6c10882130036) (ReplayFast.packedGroup 6 0x16ea1e3c66307c20ae637185e885671ac43c585ec8493008c05641f58db61ad20f9c1b5216d02f6072858d089901f66958ce900ea01f46548ca7193e010c27682e3017a075c35e869901b607cc0878469196507ce0b98cb282cb109428a854c817b099413382751942497465b407d99d201d46988b8f06360c8469385a300fa02f4662410780160afa05ec04309da0b6405e86b70cd61aec37b86bd0cf61a6435a86db20fa168c1a3800f07ae0f3406d846902ca099c1c082b9057e0ca419584b7096a1604124824d03e20a4c03b81f503e60acc30b810702020f1c0dc83e50e021c143c681a50bd21434637410785b20f5c08383bd138d0ace16c83cb0202273a0f9c00f03e207cc1a382d90c1a0f2c080816b00d231844e641f5856607d42e142b389de372a0fac34705b218341e5810102d631b44e6416588d2010c27682d9017a1ae43b7816503ea493c638850f097a13341598c691a950ace159860d0b850ace2a684251a7107d62348d1e82cb09949248d1e817b075c1328267017901f616c84ed00863314640807d03ae099405ed2491a2101f606d82d907ce003c0df83cd07b20f6c35a86bd0d321c4c08783fd02d605940b98bd707462f6c5b08329056607d40f986af08fe143c20880bd18e201f463286a497af0d1c00781bf07ae0f341ec83db17ae2d545f48329065607cc23f80bd1806198c2f4879118da0692640c0db068e0b642768043001e0f5c1ec82670702075c5eb8be90d7a0cac34c810f02d631fc6014b8f87ae2e3c6428cc905c62e641c08c80990b13b402183d705f62e645d283a124e92e3e5c78cc908d2357a5c7c2e3171e3204231846d08d232442768043190e321413a81d70d7a1c4c6454c9198d2347a642cdd91b8a348c2c98c8518e1322e21283f8990f347c9278c71235636ea642c4bd0b9132062768043197e493c9248c6918e2335c1328cdf0a1e12f4266842503ae1ae43b790df0a9a494c6714b8f85c60e041eb83d9171e003c193924d1a511b8e38387928d5b0afc37186ac98ff198c2f487930e0e0f924e6c00f07ae0f3419481a50e0a271c4e68c7b8cc60f9258ac3bd16292f562988286947710bc3c44a25a27616ea3c3c4bd099a170a339c3d707b22e3c5c883a314490b4651d8bd907462f52158c3470639090e339871481af04dc4ba407580ea035c674410d88fe1a4a06bc9991a9a146466283d707b2043416782d1099a0f6c01182630b02035c1218999056249ac6988d3d08da0f9c298800f037e194c31887871a2e145c6428d810f4a13ec875478788da01041eb82ff0c3631fc5cf8baf0f0e0e8c944410d84861464158926b05b20c1c63d810d1ad233346b78d67008211b489d8c7e821b31ec1218519056249ac6988cc51a7a34ac06e846d00820b6463f87870d32043409b8c7c98f726646a642439332090c6a6499987ae0f642ca830f05a1090e69882431a95262613e924884870ac41218ca28a330f5c1ec830d23a9090e28c84f124d60a0c92b91f305b20c1c1218cbf1a3a3454020846d01ba2624086813718f526262c2846d0d321e1c2dc85e51a41090e694925705b20a0c1f38cc51a7a0104236858501ba331400781bf07b20f6c63e8053026e0434930869324b611fc4c4824313310ac615884e91a610ac603a82b11a9a137c1eb83d90b2a0b441878d0285630ab46788c8b061e367203ac1cd056201d2635c01b0159152600a8023015514d61fe90990a9101d66358cc500ea34c4935853518cf118c69e4535801e010c10e82f5197901d66988c6b0a6a33146518c67060201d2633c3d707b23534694859506160b4203ac04324d632040eb8d3d18ce01d2640c265249234441338d2a80eb161423280dd07da003c0df83cd0d6a1af435d872f0d321d8c225844d211e04342dc85bb0baa049c2fa8497028e06c432d85ed210e1e4402986fb034a11fc03a848098ff11942c2909498d731ac6984c7786aa0db44cc4c7187ae0f6c15a4c6b87b20f5c8ea830905b21b149358c6b1a9a118469e4c6b808632f4338c00f043a087c640458b8a7a438a29ac00f037e0f5c1ec822109f634c41f380430b161b146d691d50b02133425f82d90e9a1ad435e86b70d5e1c4c335800f09f6194c1fd83f90a1614d431985550ce1162e6628d3118d6010c00782210e9a49ac2c58d3c98d70f5c1ec82d906020b442ca8d4c98d30f5c1ed8523056926f613b81d28e3711e420c46cd80ce442c28545a7870249922c4c4f90a1513d62c9910c888b16240ea440f899a098a197c0431bca074a15bc03707f619dc0334245808632f2026c28f050a148c131400f9a1a003c197804d046234a2026c32f048a0adc0e383d907b60844109913f18e2006c26284f5009a321c6408c7f081e1c6c64e404d87ae0f6c1ec8213098a084400d826309ea31c4197824504ca0adc0268d871ad2355468c83e9081e070c6ce8d790b0e0e04222841f1b1501361ed83d904261314108801b09ea131c00e8c71038e44fc197824504ca0adc01b804d0d9a1c6c2d3858d18d20f6c1ec82130422131c00e840f1b8d169e0e183e707ae0f6c1ec8213098a084400d8263038e44fc16c84f5137a0fec38586db0d5e169c2078ce31a4a361406d92508b4f0f5c1ed82631a2a146c2d349bd87b60f641098211098e00744de8ccd08c631a68868d6e98c7)) (q (ReplayFast.packedGroup 6 0x4a9e0a892a585820e62910c1c703960cfa39bd221027511be90c846f0e6e1cea951c7470ebd4a8628e8558a53f0b241cc529d8cb616b42f4529b86be34e294cc3c3141d34e60dc8d38a52f040c2d8879a9a7303fc1da8d388fa3011408c47cf8f9e1f4426b463b858a0d02051c0a3130e263c082895e8bdf164c2e445eb8bde18ec2f552958baa17b2945d28b16d54a4e2d68624a52303240d7528f989a16c45dd528d8b5a16bc4d9528b96d216b45b045b38b660dd293ec78d0ee216bc93e509d8cb648041db85af21394a26944836d06c2261a944c98b06ce2bd20bfc10102fd1e6e3cd85e8a5031a7409d412b825611ca93fd28124fe28c2940c0ff02022f1a93fc10314d1028e93f80a3141549fe07f810115f549f631186410bd149d607f813aa4e30b041905265888211ca930c2c12229497e0d383449b8f04946e344838912120c0ab910ca4b713e48d05259a10604c2929c5d706b617b28e5d1cb0275494607981aea13b427437f524f8c1e1ac2203c4fd080d48f62128788a47300d468d80552161153e09f854f0bd148b602181d4a447194431a49c78086271a8ecc3bd0f1d424e3a386fe938f48b46eb417d828e05f48ec4181a12610620bfc17f031e06020a0c651138d04f60a08191027948860cb817aa373025c53d50fda1fa46e41fa521186de2762904c085015947ce61d853f187d3cd629f8c12813f027c79a8f2f08463cf28d1c05b23451b9e02991788ccf198c0dc86e68297052c3334ee99db636ec77451ed82062512182c1030b620c128eac5d7024a439a8e6c35f14f147162128784a34f42643c451a38666085a8cac42d08751b9e90486e707c1462e59a836d1631335e1f08cd70e01460e582853d15ed142e27d850aa2fb03ac16940a38206284a04fc09f1e5610a4793409f884a10bc79940018146000404f5179806e019c33bc6770f0945de2198b2ca2eb2c6c58f853d162d454e1508572a27f020c0565137965a2c3c1d28b16821b043408751358b0e036c15f4c8b99160fe2894c0db1b09436e3c585e8a12f071c84b508d87ce4232671c46519c507d62c681f48c2f0b9430b50b7a4564712852d0f924451bae25586ea9d13134c744447988b611e2692c4e31a4932be2728cae8da315a43684ceb85ea33aa84ac1bb22e936b60798dac99b713b466d4d6389c2358a4dec03b1379422e26f914a999b00f4666416589ca0592838c0c3234d40660a4917c9cf306ec8ca4dd789da375a68dc0351a35300e1138c028d4b010c352438987620e226f0c1b522f11e9e1f387a68f4b0f9c3d2424b8382092a3adc1bd0eb5376614091ec9baf010c1fc4dd389be1e126c3c4651b0d3746841811e9ab7137c0218d5a9b97165418585c89b8f175c1964dc5849e0e6a6e0c08300fe0a9a6dec22f242136ee233846d1dcd35e606d8d789b6f13ec0fb4db1861206226d6c1ab1b53166416a47e5837204ea3f1c7e30fca135a399c1b5037606e44674479884611e405e84a70ea61cca6d2cda5085e109480c4da5a02210a48064da19b4236945d280ff13a936960828101135d36864b38a290206293a6cec44109223b8a6cac53f0cba15ea20bc0bb0ace105a66dc04319b5363e04182609b1701944894d87807e0c046714d858b0e0af26c0c281015935f618582d29af300fc84581d49aef38c40874d7589e60c540f34d718e721e2a38dc4f3062a1c6a6b7c4f3062a011c38dc23103d5113623c844d0e3535b60de875b21ba092a6b4c4f3062a172238ecc690e3a1af26b3c03322ed359686e90ec9ac708b40ea4d5f80820fec38586db01b60af49048aa49abb48f40ea45458e1e1dbc2a24d5b845607526acc23d042d355626684bf0ab93546041825e9873116c2118c389a7b070426d928a9a7304ec35083e09a6b46e487e4d258c3216d2108c3310421348e07581169a430ff468fd1bf0141347627d8053044e07da68dc4e12149346627081d29a2f148c1304d15a39a10ea689c4df045a143204ec0650139343607582d499ff1c5c38583f899e300f405086870e2a0fe22abc5230aad02f623c80bc99df1654075831105a91bde27686f699cb05bc5164ce38b0a33248474cdf86de421a337c66f0e21336e1fe91810ded03062ca82d4817f02fc060847e99af1e342f64cd389e607b2666c43107f9332689a85ba997f0d041a182c5040a135a33ac0490ce919e63418678997b19942b381bb196732cc1f24cb78cca0f7a659d1530e0532b68c48624995313c45e74ca781d643da229c0ed08a50f2e2c380db07f61c2c38a87110db61a6c1e5445987e21162650c4f12345327e290841a993b127c04b81b30cba0ef48c190b68737182c0ae839a992b197c2fa918a8a6b139429a4781a33e1e02648d0db057d322e8dc850a81e303c488642cb86620b2c169471b80e210ac38d444d896e1132643c5ff090530e623c8c38990b18745364c818a461562638c521083d31be296842098db0fb4071806d80da11fa634c4f900aa100a632c51704e239e2630c331042d300e27d91dc97af13e42864b8f86620b4a4e7c43307f1273632789c78b8218c237bc04303ad1a9601d80351bc11a6612a8159072907d607282e3057e07d40eb4617807e0e0406d824d0d9641f436f86b5057e12c40eb450f8622479a208c73507f90f3618b924c87971d8c15f87090762) (ReplayFast.packedGroup 6 0x1cf43c687e5243211942f446a18d424c129a4c04903c94d1e323857ca68b00942105343830e024403e534189d21c242c38cc8a67f159c088533d9f423e9430c8fa6a6770eac1db8be8a4c706ec1f1504b891e1104825456b895a0f542b5926305391a2e3c6868aa6731b3c0685337a062117c81750658b261142588d065266e2bec1cf8b10a66f0ecc1d08b98a0cb2c648328ba4a64f4c9c7df8fe108da3aea8f7c4691f79063e2fb818ea2db3efc7ea84631d751b4e294841a84830ad4143418f874209043328569031e0a6c0c9819923dd063e36990c90de21bf41c5818f22ad0446332916d07bd042e088800302154cd60cc843aa6670e944fe533182e205d4758532f93fe2b041d88aa89b0f11b46f2452789d6361a27fc52709fd3d062768f4091eb06dc47a4ca7861a329a31dc5db0c75371e1ad8dc69ac700d46b149bd89ce26f2996c5ff22c54cae29290c49a2b12b468a46ad83861ab2581c3db16052a86550932d26563042996c35106d62f8a995c35917b144ee1b4836b13e141a67d28f9b0866395a768ced1227641a4608513b86d60dbc4e8513387de44ec968506986d227a2833d067226641a41348e66a6474c8c5004bf9981e2fe41d18a5ca6472aac1d18ab4917322e4460844111614c7e292841aa6172c5c9858a10a277009487c42c9859243e23a9c7530e1d11162768043088944762328e7a9d4b30241dc8a589d3f3a7c9918ea49d3f11842368e9e8b7b13a4020846d227616f284fd31f213e4472994c4f101654c9e9938ec108ce3aca993c46b08d23f128c0c1b51df12a7654e83a313f53be677c9304a2a70b0481044ff89fe454a8a2ce071f46089c7a650b189c201548584a7594f22a041aa8a7495432b2c55a8355154144f653c897106da2a02899d06704d641a27b2cfe31e6f38541168f0c9e33455c77cd14526013bce58c8a1307462c42776d13318e138be233845b1c5d338e274816f19c5092e79b824b1df1379637b84ed00863792768c97b15960db455a4e1b9d923b442308ecc960f0dac1ac8b069bff01ec89e4aa581ba118c5524dfd8dee46046eb4df786464bfc18e4def86460cc41904deb89d63f9a10eceed043a37dc6f582251bdd08766fe822b043a37fa6fecdfd1c353bb6776822f044608a47794eed9eca3bb41138f189ecb08b410f8f649e83139426f8f40a64b138427384ed206d4c4e1339312a16b13fc10a50099fce11b475f4dfd844237f2802d0b509d613b47e241418aa60502801d00308da118c8045003a00a1194801532388c63cea98ec5870b7543ce8798e13263a37b2879d32321e63baa991c22d043e3d6a990ce13045637b298fd31f22393ade75b8ebb1d6630e475c531f88ca11b47de531d845a08846fd531b8b0a16ea98ccf291d36119479845eb8a1217aa98bcf7b1f66099c785530f87464c3a858c0352162075286ac04108da43528adc27722b54c4627381d4a0a7414c988531587a24aca829d0531efa099c78642719ee209c47da505584da41547be531380f6185a988cf711f6a09ac77f530f828a07ca97dc10103621e6e1ad879a92cb259497d530d83720db4982530b87460ee458745eb8cc617ac1f25309875a2f9a4b2c36d12c94c1e0ec81df0ab14c1633283e4938f13b44e3530386aa0db44e053018cca15ea84fd09f1d714bfe0758118997f0dc49108cbea553408495491148593093c1649020a5fb17d40a3849708e94bee51e835312dd4be616b8320a5db093c14347a98ae21ea42df92ec937303b42d047a98ca218c40a085bf21f103d64dc80f50f5210d4218902ca5ef0eac5f346e38b5e48042f5c6e30bd54bd60e492f3838a0a1202bc05703f115fe24e857e973b14f491245c78b8e2e72978c3a90756295a977c083050d4af695e8c12a40f1b8c90348f5837206c447a4fe99d8e3fa41748f16a5db1474975c55309ad4ba62a48ddca5cf4b9c974894b06ce2372974c35f06c223aa973c37512560db446b52c985824b241cc440780ae101a972cb5f0a7a2daa857d0af00d149e60089278a5c7044c0c246eb83620f4c375496592ce0d544b2469985821a62970c5bf058a0c72928c0ef24a14b7e0ec828e87c3198c1f052dd874a290296dc0ed02313b762138edca5b31b046014a45948a2eac5f583a914a5335e3318cd6a16700d485952d78a7a304296ac01f00360044101906f00b934e61cf83b5076e29225cdc1271a7129165228a3107462e6a522c3b5073e2912969c6570ca24b32968c525083d1bae0a286ea8103020403f81aea59f022c0d752cda2420862965c2c1222a4b260d383408163011405892b98046046295ac35b25711cde1b68736a5630db4958469da56a1a722e3c5c724494b1e220846ea58b048c1a252c3828e0692960c7410e091cde1dc810109221cda8c2c01b018e461295fc1270baa4a5e1b39296a57b125c60652b98cb64ae295dc53f0a822eea95cc1b102024ade2d6879aa3b707240e381cb23b54ad60a3866ca467131c2668572857306e4331923309320edc15c86ff0c821dc488052b3895a40642fc92a28e6f06c439b83e0a56304040dc83bd093a1e3c39bc7010e0a1a7c35387368f3704942eb879aa55f0d7c1ba52ad8ca218ca506ca0d14160e8c5794a0d876a0e7c50652ab8b8a3c52954c15904bd472e09391ca85730db490085af0571)))) (q (q (ReplayFast.packedGroup 6 0xafc83990eca38b05441ca444f895612a42274d39a4aa34e2884c4e5238919de2b3888e89fb19dc034432f89d21184197405789fa015a878c64f0c61407e0db90f09113198405d85670a124422442c335042d21ee32a82a490f301946ef47f98cc2142466f47d99f223f841758f088ef70fbc1f88c868e4f4584393877a8f7f407c811845b202515ee43c887b110a159c3df83ef11124f0c3ec87f90efe15ec440d07b1f751fe605d868f0e5603448b08097081622043fc53c381764f0c9e280d10fb306dc3ec4881953222029e2c0bb084e10cc8b090c726a14f0e2b386890d1e1c943bf9161084a15ea444c6611111474634780cea0c7069c0c44f89a08e118c7734f3d9f12418c79e4f8984ce09d47c4504386da4d2a54cc15323a121f624c848d118d1f861f787fd0fc21e0444847e190aa1f1443e8a99278a1f8254cc1430376054443683d12086054c45784a901222a62821c0bb1149215643e889123a222bc42a938d116a0fbc24988b10a7a410c9e0c40b114921569e088550fc206e40c480fb278a062c8e888af09524f1c436814927924f0c31b86330ca24f2a9e1c1b927854f2e1e780910a62451c45887c522d62a6442280b5054d4f2633188b2a78f445430083110c654f1609388aca787168c459836d1aa622b29e0c2d90056006408e8188a77f053408981888b37166c2284d718baa0db490c8d710bd149561de924a9a73492c69c92548b8f0ec42e353bd874a48921a6c35f069a2a7a9ddc51d0a3e1962948c08125214ee61b38a9081bf12ec06f53b789da0cba9dacabf27672ac41d28ae8a76316fc09453afa1f2135c29182a692db49fc4b68105136d4b4618b837c9e834b442a582a49e5f4c94796cf411e5e136c79653ad87b6031404681aea7570f0c5f745cb89e60c642e552a58a464a927f9c4cd1fe54ea602083f8a74f137c27d8c8aa5df029495c52c3a5de0a3a083c381020e0932952cd1704ba021c154424589da09126bbcd7707f1451e29182811b1d2e461ac8b90857717540938567017610ec15d8472a0ef14f45d040098b0e0b84004410ba28e042a82ad05521fd1e763ce8f0d04e6399a69acd351ba53fce12987b0881b103435e4ec59d8a0ba417d8ff29d8b3b541718ec48833182c9524093817606d41e784ad260a32f438292c30e061dcc382872b0d1e19940dd93510ace02ec26d843b01a2145404a80930a9a41dc20c42af824a0abc6e353a58366025c8b55079a0f243929d1c3c30b5e18aa0bec49702f914e625e8538a47308b491c524ba49634e49788a3ea74301c40ba842b014133362338ccca73f166416b458b8cba162a164c4bf0aa905060a082c8a73b13bc2ac5361813607ca9a3c1d925d9064e0fe837c81ab3dbc7c583811f31033e067819301a917b633087010e061e343b993470bd916ae1e981250cfd14ee2d5853b0c414b3e32f8147092e07ca94fc0bb245d41ee212907a8c0b181494f528f85da3c3a5cec65d17390ade26f82b6a0e3431c838500384b6021c9674e1ba006386a3eed3610b664a3a3edc7dd0fb600b29cdd39b255e27a29cdc36106da26c29ccc441243146ce0dc91b2a72f4e3407a53958a4210829c9c1b92695496692c81ae8abb1344261855ca38f471c18e4b2da7262cb41d28b0ea7270eec1d08bfca0a3139426f84e920a148461b5921093eb27d41b48c2ca72315042a18c5ca71f13442618554a71b133c2608554a7172c5c595836d13194cc6161833ca63719441cc527d807205bc050519d87622f9a6aec35103e23d32286c5170a990af69988e3702e63962004c4fb064e089428687650d821b6c0fc80090579315e0e0806f08fd313e2758d5d26352f3632f83610f1e1c0493e86fe94cb13841168d1b233a2f5a4f6c15303111a7624787aa8c8b47a40a88bcd220915fe05c8a98833b1a7409d415b8b461914256819d032a18fc2558c5714ca313c4f6857f1829055e0ad8156a71318948c483e0a70f46241f1534582ba182c1cc457f877a15fa8e3c4c309aa170a2bfc49d238e15fa67fc3ef09de33fa0abc1570059181e9a284d68917057424546038c06181c26b538589d6117430e82fd26351cd62748734a70702342105381802e00a408c52b980264ae267fc52109ad0fae01e8cff07d54dfe2628558a6e310549b89374a6fb007408c4d7ba15a35ea9bdc2d91ac54de61808d6287d712b425483eaa6ef119c9bac4a926e91cd623083fb0e6a12a42558585088d4dd630c84a0882b12b4254851508290ffe25684ab07fd0fae03883eaa6e712a425580dd08914dc638b8750a6df19a4923440180aa10029b6c6bf1a35106628a8418a6d700c403353698c36138c2a34cdf836e019466f4c6f811e31ba124c01504914d9e71a8218a6cb4d94486809b11e54d9604b80991415437686e81d6a6bb4d7415240c7818e085a2d9c5ad0b654d8e2a5935f083d165e2cd85970cb13ca622e8f289e73118479c5361987e2ecc2d78c3ca6bf0314153535d818a09829adc1b10b2306cc46f458f8b22163c32c52078376198c90383e4a6b317d42478620a6af06ec1dd83e2a6ab044c08a912e81f30e6407c860b0c0a1142853c1010276429c239535383b20c8a975c55125d54d462b3857aa69f07f48e0827f04691b3e0dd86cea69b06ec03286cf8d9e034a9a5c1270baa198c1f287010d3e) (q (ReplayFast.packedGroup 6 0x5dc91581c703920a8c0d486510c710e262618177038e07249158651054606a426a913303960e741c486388ddf102c393463989aa00a40e281c70912115c9c090f3046e205c40988150f9a1fb40808d9c871319440e281c722c643cc11b88171026205440d880f100e206424685d50f8905de0bb8821038a07248298177098613442ac417d838a072414382850a6202440be42b180ca04f20bbc83b10961ee40bb82b10fa606e431b85311df2159c42042b1839607143f041778f7220ec42787e70fe20ef415888370ffa1c1437e86a70dde1fec424848b10720e240bb80fb05da18e23fdc83b0ffa1bfc3b883bd092e17d4880884c8563213c41d87e70fe20ef40da87b90396071415891d90e0a1a9c19080fb02ee20e42458849092e49520bbc83b077a06d40a2817701224bd2158c7b90396071415847e78f72072c0e287e70fc30d1c3f0883b06be1f4a3f3c84f0ff620e42fb883b074a212c33287e70fa6210c0dc878f0dfe1dc4313849910791ff641d92010fa51fee0e581c923891fae0e281c7046d1ee62d1884d0fa620ec1b687b9240e211a3f3c53d10791f8618e88368f334e3c1434639839607147628f2489170574245462b8396072481046298c5618e43144141803205023bdd1b10ecf175c092869f0dd21e3409d8dc70bd203ec90946a187320e542958d508c4b26dc29f89ba8c2302148b94545896615122bdc46908c6401a287c4ed09be3c2a27ec1a903110f7e32f8cad07bd134e1db8a60899f415c7db44c9806e270a15ec2bd225913061d88bae8917072c0e4860b073911d623a83b7076a29b223acbc9077a28b2221c665196510e60dc86a10fc90fc627483fa8257176409543ef8ad241c4980419da2b20a6a010c4a9004100ae2d88361240d009e01b84fc804304040ce40198032110c2878890803310e42218475004e0064434860100421fec88289351b0218d2010c44311220fbc248816100560084013801907e21f6c08c81011dc510e622188a307de122c3bd87670b5a196c3f084ad09a613042e18443091e17d49ac84cf207e373c3cc843911661ac2245c48b0ef6123c1f7448b8992122c26984c10b861dec3b385ad1b9e133c3f0903f0872196c25686250f321ac42ea844311251326308857b079e1dec221876709920fba245c5f507df110c23a83ef07e221a42458896832f1104239819721f51f86221888e8a1f143c82e477b88862242287c44308ea0fbc1f8848b10d1133e1f7904488f7175c1aa85e88887110c454844307e20fbc23a88730916230420588b908f6110c1f883ef08ea21cc24592271181110e23d847509a6130426783ef07e21ff43f0877b0f0221c424687e70fd645b47e68fd50ab2451c2e4850f088609947d88f7905b241cc7c847e18ffa11ec23a876709a613042e1938d0fc221da3fec3f107de122c23d84d309821ff42e1887d0fd51ff61f7878108f6134c26084cf07e21ff42e487ff0fce45b42ac82810a1e40823ffc3f107de122c246849b0ffe05449e381888ffb180431947eb87e23f847ea84611f7d1f9e1f787e39fbe41ec7e646318c0218c23f0c5ad0a7a3f9a3e3d01108c240723a7c64f0c6511ee23a8767115a21b43a788b5116219842bd83f107de122c45787c70ffa125430087c3105611ec2b0856922de211223dc57b079e12a41f783f10c6a3f347ea853108f628ca2f5c36b0bd51f1e23a886d02a221523e1c147092a0ee49b047ab9ad20a3a3a7c7e10c1a1d3a23ac7ab0f8e11d43e1853d11611f0e3e387ab08ea1f0c3b3865b0ffa2a6445784930bee1f8c8b487450f3222aa3f1c7fd15324f0445744758f8e1eac24c87670b5a134c26084750b863f823e3c7670f56134c26084750b860fc43e38a991122225c2d6904b11251e6e0db879a8f8f1f0c3fd47ab88ea228c23a88bf0f86200c3b388b50f8e1f8c46387ab08821d2439e92190fd51f8e23a87c31532200a3e3ca9910f91f161e886610fcd1f0e26984c108ea170c3b3874f1146224424e85ad1fc11d3e013801902c202ac9cb47079b4a406c80a8423204911d63bd84748cef175495187aa88eb11d43e385f907a21d9c44884c9895200ac01080270032226c33b87410fb64e6444944758f8e11d4264802700320584055849507e222943e18097114e110474644c98f8e11d424a840b02c200ac013801907de02ac7438119012e22dc3e244758f8e11d424687e088eb1f842bd87c7029217e4264870708e913263e3874f20321eac45344758ece134c26084cf099211d422088b9261a1f8a3efc1b9260911d61f783f108ea41043a4840b0e7a229c90c87de916f0fbc1f8902b2082118c76f48ad915a1d9a33bc6610cee1d74459c5d511251f9e2b392b28f8f15ec45787670fce22dc3e381b7208504ae220812a915b175445648aba77a15ea44fd07f17ad1d9e45984d3098222ac44f88bb1196230c3bd85c30ecd232e1f783f124511d9e44f88cb11660fc4466938d093214f4824903308c2413a25cc4dd09721d9a9e8cf6f1dfa09ac7d253cf86c60dbc1ba533585820c6a8aec72b0df6102c99a915ca72f0fbc9cb53cd8ace3c629e5cf9b1f3a10947d253c99dfa271c7cd53c58b1a41ca9e1c65f0d9d434e20590d2a4ab06d40a3817a882317d432f8624817b010c2768423082202f2916c4ed245941ce07282bf8702) (ReplayFast.packedGroup 6 0x38c41fb48038b7612dc86f480185da4d023ffc4df00820ff23fec36b17c91fee9cd8c1113a20d9c5d047f7899a12fc2ac479f802231aa371c4570b2617ec319467186ce1b8a091c12303de08da333c6710ccd065e3d086fb0f3e1cf40cb47f58b0e138c30d85170b761e0c83e86db020d1fce923822f113d13b6276804308c228923f8c4e908ce10bc30c866f0f111fbe1cd82d68fdb10d47e147eb8cba14f491a47e98d82300c19283768fcf391472a82eb1cd11f8629e8ef88fb73b0475682eb1d2d1f5e0d593428b5f025c861452d8cba16bc1b08623231232da20cc15d08310e660ae860b243a11541cc425f812a45c2047c08f0a5a097a014d2a705821b7c01447d5a4f6108429486348fa7067c09f42578f8a095c4e684d68f9f020c6c047cd98c6100a3e5c4930ace457233ccd9501a6034402a803100e201a433c80a08f9311046b8401980324eba3e2c01925d51f0600c91d28f5300643d447bd80323fca301c0190c05055e00c81568f7700645d647b980324d523dbc01922f51ed600c8cbe8f67006496a47b1803242da3ccc01921491e3e00c920a8ef7006485d4767803243e23acc0190f611d2600c909683d300640f446df803241ba016c0190059135e00c84d68c43124c2b3853d0cba17d48ae87a10c411b2e2a5841d263e4d7a356d28f1df519b606d85870d59199e0078d03044a33b230bc1ab0cb1181e32e8bd2804b197c01240bd88b602f22e7c49321a513561de92ce87d7109c1f543858cc60e12194c4d5065117162748ccc8b4f13b4855455d83764c12268c12d2661120600c8291002e44ba221c3d323a90f7e021908c870b0db45cd42b986ce0ae2182c36706090e0e2c980f08653176c744429d845a42c214ac39f25e10a4e0a692e282470d4c33340298c9e0d12002c1c5039200141438531050a00a400b81c71ee23d3c14a81230f921ef42218f188247048c0db81bb0fad048e0e380291e9e07247b8809102460a4c3308665110d0a4e14e88828247005c14982950052438c84a8882800b00a41ef8481000a005c1ea81cb038e07243db8831105202e42b481bb0cca455c7b88f4f1a5a1bf41c183850cda0ca435881230f722092240c0050052005c0e491a8800b072c0e48005204221d40e581c9000a408424087d4898739441338e448903130c0e581c9000a408424087ba8987072c0e4800520420db4432448183960724002902110de06dc432934b10d50cae04c854121c500a601487eb09862022014c1cb039200148108017038a071c19584d10fd21f2c4648875036e15a41d088330052120498244d18656130c40d432b8396072400290210fd6130c3da88190656201a261c1c5038e43ca195c1bb0cc6005c0e281c907420cac284880525ea0a1c048853122d512061a382388657072c0e48f9307023dea14ec663119105f6865829c800b001413281c50392157482940298e061dcc382868f002e07140e49301223239e2002c1cb03920cac0148835000a05f41de839502a21fba002c5c5005220d4195800509aa130c26884cb0b4e1f3c1b8882510660d1c32f81c5037212043c745a78052135426185a71045171601481cb038a17148e388228b8b13540e581c509860b6495545a78b4e17147db45a78396071482b448b8cc61dea240c7670e01110e0dd81b90f650f7e0e58f8c865700a4414417d888620a2002c029000a20a441a8805104e197c1d2882d09561edc0dd92630e0a1bf400b83d50396071c0e48f4f1ee23e340f8829505260e0c4129231034a173c9624029838a07243cc4005802e072c0e4848b072e0e5419585f102860544014888b103e218c462880106a207c4002817d09021254450417d8e921ba490d88bc800b00a440f832b10c6072c0e4839502a220041bf801703e2222c0e581c5038e07246ae8f4f1dd63d147a583b521da146c03d8617000a216a014c1cb03920e540a8832b06fe005c0e281c702fa0f7c3e081f10b4e1fdc1db87f30eb200a46ae8eeb1e8a3d2c876851b00f6185c002c6cb20fa3a9c36f86b5062e00147af402980320edc00b848b03e2135426184d1038e132c3e2860709160dfc26a81cb005207140e381c91eda3bc47a48f6309ce145c0fa84571ed51f1693d8f548eb3072c0e4839502a2169c97987ee800b00143ac45a7802e072c0e4839502a205f41ef832b0f8207c424583bd10fe125c0e38f5883eb16342d381f48f8321741de87f487bf20241de87ec82fb005c3e083df03e205f440247c1839607241ca8151072e17c4195848b038a217441288610fea06d424b87c082fb072c0e4839502a2122c40488170fda197c0da817c8f834b3c88c918c87bf071c26184d107be15547b443df838e07141bf848b039607241cb85f1072a05447a38f611dde2f544148805105e1fbc1a88497036a4b3c1ef8c9500760bac27590dd18c90cae0e581c703920e5c1ca864f24bd0ca61c283290656439a3dcc5cf06891c9e32f93568c7302ec3674443874a209a1cec36b0a12110a1c4c1ad055505de2fb8493081645a20a4c1bb279900961d29262803f0da49a6401782ee072c014801f004a071c0e4801724560a8c32a85610ca202d40d491db073a0e2431c872722c6223443387c11132217c44a87db113a12b41e885f9029206dc33091d48e4f071c0128f408c7305dc0e380251e82))) (q (q (ReplayFast.packedGroup 6 0x3e842268eae9a5b3e6c6fe8efc9a0f1b7c19e4d03989a30441de8a5e99db297462583bd181d0b2626682c8999b44445fc85092645332675e8f0b05d23e4a65fcfc51fa6109c7344cb7996e32fc795842b1c9132fe21184271c9932de7258f2708623cca646cf9d1cae109c7cd4a1985820e5a414c22d1051203e17b880e84bf0ee412f47c98cc61f223fac2e70fe9065e2478196855f196c1574019800a0062506c1b1191925b695d918287670ecc50643c1878228621d9c3b312d904f61b3813c8e13010438440d980720362403c4e7100d11ee331847a828318ac0a047c1a4561f023d4c0050f511ef625e87bc900311b44004799800a1e623acc0050eb1223613e888c8aaf09fc2ab4cb38b2a35f2656c043241d03ce2ce80f2944b07bc512402183620082157c35b256d05561e982ae81f3055407c4c8d824e429a645c661224914ee330853a98d7196c9d1478fa4421e3a41aceaf1f363bf441a8fa698c7304460985ad18112f6e1b7894a94932a9c58e47fd949244f21acc7fd17b60d646114b078682488436f489f913e071c19e436598c60d941b08b0715950d9655a83651821318e5498b071741313e1b689fe97df006c10a4be595b62ae41b6897c97c730941e18a4e97bf196c9c447b7a4421eda1a9c35312f92f566a5843319452f3652a835914712ace5598bcc97a7152c142435786ae2772448c89113052ace99783bd07462aca5e6ca09266627fa5d6d2b9009913062608b94852b0a549d54b058116098a571ca05077a2b8a4c9d28913264abc58e4a0b960a282c57a46ad81f61ab250cca1925322c7a5cdc3b717992e4600281e8967f023420e4b2d8b260c8242ed0591f3221747584a8d951a2cd258ac1b507c92c2e1d88b0c960f0d741b58374954f285c1de8b3e95470e8c58a4a0b877a282a54cc113022a00b250cc3b7076a2862232c46d08ca403a546c9930202285a53fd0c120c929f65838b1d06a22c2a513ca79150225c41b68a269493292458e8369132529261b5836f1315289e53c8a8112e229fc9c98a7c944b003c89049fb9e42387c1169022939b09cc1338e52889b117c2264979878228a41dd8a3492eb1eec92c43ad875a28a24b9c3a1077229021c8c4ef0b8503ce1c880f305ad25b61d083b9144d23ae7c08e7304d23c82276ce6f1cee39c42768e46835f21c40d7456b804631c2061c0c30ad52336190914105ad0d5e560835717bd0d4e55c83531545232e331930e905720ac90648c995d2260c5608add15c6231e1b69392905b4f3c416835d06ca276a416c37506de0dac4d740bd9f363e747d08f8b1f3e02f477e42eb9e023f141758f8e86970d2c4164355940e27ec1aa89fe918b1b7c1bd46cd844e1b32461c4bb098e170a459c36f06d22952457c52b04b90ebe45788b3147e0ebc52b48c18a56196245fcca31a9609dc67448bd92e625e41b08980905b20b41ba836b172122ee7d98e09044e3d3a45ccf6f1f4a09bc7cc48b79cae3e9413c8f9884e3415413890fe916b3bfc7d9822d1c1122ce1d083bb149122c61328b2d17ce0ebc60948af87720f141d68bee915b399413c8fe291573ac41808fb690930f1442445998b1e166419044c39dfa099c7b743c187660efc1e08a5684db47d4261827304da3bd2454c59d0639229e132925d114d1e763ce8eff1cb209dc7da48a79a2247dc65148a589be136c7e148a380823a5a450c4e71bd5212e942884b26062742425c84b2505227e43f8340913b4eec2ac452f8c9e14bc43f4871803621c22cbc5972219226e93f896d13dd226601180c8912f20c407a4895991a0b4a449c87f0cb1219e4bd8a0101fe2a4a0f3c1e503ce0044433489186a62a9a10bd121042d223e2f287f2911b011c89f488b88c611b474748839c76390c2308e3e9097212c44148879dba3b82442ce3b1c82109471e488386b62f6243fc5dd0bb6135a43ec60302af055c24448778a52196243ac46d08d640ca439d2a5054921c60118130827b040c09e4087810e0322437cb4f06a626a2436c03d10c521ae664810e8013179426e800890d3140c0f4425b81061a8412d455789e2155a433c4bb042d1406280888490cb4eec26b486389be322a366c05309f61b3242ac0810159187e30c861f1f6d1ab642a86ac90c3218443188d7020a233a431c101020623ca430c8e3125e03fc47b485f83d218ba42ec2f505f23c3a42dc157090d03be077813090ab0c0476243ed87d20fb47e341818a2a0602427c60309110e4e1c98262889b03740b88039089a1a4c087484d85f60bf476042dd85de0b747c6484b86a60db45f1484987722eba423c39b08b1058e24e8162908b1204155459f81ee167c5c74843845a0912420c27d19a520f61178d668d1b1374346483b89d2452a41cc2ed22511c2623687091c620fc241bc023023920d61808d8690673c3c7f2822d1c2d20c620f841d0a52121a417c1af0f763742416c34b151920ae6de932082c7196c94940d981b2058c08744ed8b0a13b2414c0352341209e475836b11b9209613e8d51097a07b2411c27d21d1208618a9236902713a4409481f898e172240dc32506f1206613b8433138d205e01e83fa902b008c130434992ea0d244bc481385da341a226c7170e5e1132407c0350452313a404c0650001201e135850c83eb0e040fa410b8082042a402c041021e) (ReplayFast.packedGroup 6 0x271c7df4d399e123f741168e10902f13c486c44eb811231c2166c759054606b416684808983391c2608f231dde3c7c6f88c030486205a260c6a509d6387214ac4c1249634e414a44c19a72130492548cd852623322b9c5730cb13a165d08a4b07522f9a70ec1d3276e1ad48098f6725b238722d3c5a708463a149c28e8aa06349449cf4e479c8e4edc737502f8bae31fa811c7331df13bb67768c9e8ad71144886856b09051f1651287c49e770fc427491f89263235c4959393126120de00988368ae728942b944d389a63172798c94512b60ef447b4b43925e2e945a18bc70376408a794c0050aa63c9e0f486328b3b16748fe4e83800a154c7414e7b800a18cc3278e7a98ab315424f8a6394d2293c47b814914c53a0e3198e7b8ca221a2717c5ff0b3517b62f687de94d729ac5368a670c3a481a2d3ce6f1d064e1473d44eb8b4e13ac270903898ab309462e8c550292256a711ce2f1e4e3ca23dfc7bf1e7608b47114e2d9c523cc47114e299c5a38bc1168e28977b2e945e3933f17793936726894f00ca2782808c01d18c14036960843c93f727ec79093b720212806500849d09362b32500ca090932280279cc2c9222d3cc679f8f39045a3ca67948f309e7f37f47934f39a05e117481c4e2f9e7e3ce47954e29a09a40c423090468f8f1f1c8134e239c5e388c22e8e28885710ac218900ca07f4cec612839f18092ffe1d18bfea06744ac37150238ad23be280ec5090af1406e0a98484a03300449be50158612211c84f4f3b9e3e3c9e233845b1e7515fe1ea857e819f025c0674bcd8ace162a40bc5a7102d2ed64d8892d176a2a4c5db81b70a1219848434b418a424e0a423c84724d12cb622c8b2d08ad28661b5896e8c13182450c45298a52431251ecb4116d20d9c4ce49f9815e045442a4815951e27e41d18a90871f14ac1c78815273d222e793831e910741840c5905b00ba1eea1aac88311164474741435186a20d524b9c9732612292a1a8cbcd06d60d4451e4da9a34e12ba4f8c0eb1b5126ce4f889d506c226ca807cf9b1cae10c47d05007949e307c24b8c249e4f115470d4827904e3c9a76fcedf15893fce56d89031572481c56a44b98b0a12e2477c8ef140202544804fc79f6e3ed430c8fb08a4b149485e48a99152367a29ac4330a691dae3b58588918349244608d8e92cb259451c896706b6295229ac03d0a690d661ac836d27653e0610d8bdd04391b1e36390ec9edb19d431b4e75a3fa0e6c3694aaba20e0e6c59f44359cea39bc80a8435202122c68c5898e90c722c489b454587f21514431478b956a0e7c55545e78f16179a7b5d27904291dae9b6876a9ed3029c05287b697cb296460483a317e52f6e5f2913b13aa0dbc6114827904e0da45ed4d9f863a367c1914f6382261d227b0c0c921052716024932882bf00740af440f96520d34590435786ae27142074f559eaa026c04c88f69eab296404a894e9e93108c7e84ee9845e22b273bd0591dd239dc7db4f479bda37947054f418ace345279ac87f068523be04d809911dd3c9e468890706da23fa792c2451bd9057e00d815f1c690cfe43f833e9de33f0c7d482791cb53bae27990d091133cd4607434d80ca06dc44440b3809202ca1a4c34d069139de17b8efe9317494416a48bd9cee262c45e4ee9a0b23e62771d2f718252f8e1cf83b717f911d623a8be317493b869d88ee294c32ff460983a314c1290e7708a43184a0ec45f4438d871a0c82771c4ef0ece170c2a888929dc3290c1de83a318093a7e74f93189dbf2ad44bd8ac727262b2a76cc22109f616b48d04e7d981230fc1db8bb2820b0414081896887870f0c5d08a2b077a2eea269c3a518010f0e2698c130786292a269c3b509a538ee76c8e7d02e638ea76cc17502de3b62449c62d11253b760d38184941b1104506452f8caa14ba762ceb11f6e0bb47c64e439c863a5a75cc04122913a3e928802c9d1b3e4c7e78f7b278a3f5a443ceb11f523edc3848f8c86c7420c08e434d86c60d32442c885110e10b42198ed69d13149420d4e879d66116c75c4e7795ea261c1b48a729ce314942104e539d5e3e9c1768f8a9ca30bec72847ed9ca6396c3f68fbe9ca7394c21784311ccd394e7ef84331cc5262e1b1835d131539461748f8c9c9b253c61d8c091866199431c4e4b9dfe36ee9db8fa89b3b3ba46dd8d9c90ef48cc2c745258a4a21da166c2cd068937ae6f58041007a38da721c2ff1e1d22f68e68970905b20b445e8e431c930db49574e43a7722afa455c26510691f6e4558efe8d5b1ab43ed4dbb9dd236ec234904c9b7b190c8c64d5da7761552449c3d9112527161b4835113892c4e7a08e4294fb4d146374891962620e2207c89106ad0e361c6840f05ad094e1298d5c94eb29f453a49f593ea25fc6de8abc93eb48444fa4e4398de4d1465d4e419f6e3ac471fc46d1f5138f6886909e92ef06a4153435992ee0e944c1435386b20d4a718cfa71d5e11b47cd4aad955a2ae41d28adc8af73e6c2bd8eae9487290c53683a5149d09a67878f7f1cd23f141348dfc9c3f1d9c1544deb9cb600e47594dcf9dfe11147d44dbd86da2b9a6d2d1df0f61367681c846b2061297652e850914bd361e77f8dfd1f512276277889c9b031c2477d4d7d987a2b142848c3a9ae309b45084d6789764dfa6aec20b09ad11367cf8e571f3a)) (q (ReplayFast.packedGroup 6 0x23dc0ec828304fe07843ca8931023203b418692b901d20e540909395191a3e646668fa292630b6418f84551f323e9c72b8eaf1f3637ac6718f9e91ef00a4191831d01d644c4319484f805226b44278283119b046c462c89111573e647d382ff1d5d22467cc8fa71cae3abc7cd846d19c9213e4d6882f823600a445548179e52082c74141118c8604423f7c6e91b8d1ec695e8a4a89271ec42498a568dd724fc47b895511c61bac49d44fd9da63c841809026854f370415384fd01551ef61138ea6818f155406f82c90f7a031c00c47b1892a127c615449389262942363ca2f12c64e4c514468588a6054c427459b9c2e384422e8e0e8ad707fc3d844c7802a2e3c2638c608aaf137c87e454f9f824edc78544c18bae04942a744759e023eec75993131f1d057e0af821487e7076411b43c3926224ba1c6ca8915b2280c4818ab90ad206cc77c437f8f7221ea16bc1b7088509560ff802c8497142474642439ee64edc77a4087822a25d202eca07012e241a02dcfc51e1e3f8421889c68053016c014404b87b20dca014c04b00ba0a0c11b8087271e0b241be90f3046e09941a38243014a029c12a824b00520dea12ad3bf01dd092e16c8edf11922ab424c8fbf1fba3c247f08f5907e63b62121d0f3046e09942a480ef15660dec3e8927081df392c7db8fa908c244347d7405d80ba0df402e808701de155c2788817060e1554842818d1bd60dec192932714862242077c05d0486021c02582850a4601ec14290f305b209940778255068e3b7c1bd82c116261e02077ccbb01dd090e04382c900ba012c9c787bd0aaa13c41be828504a2152c127826505b2090c8d7829308ae092c8798265119a0c9484f8aad0981092e18481150f8219541bd88c50689090e87980ef9566073c6c3405d809608dc0ed81d9010e4e3c02e80ee841f46fc6e9405d86ee0f64830905b031a017441741cf9cb23ea42138fac81df021c025823703b213c41bb83250486499c3c083c28097012c02dc0870251012e02d837d0096016c043820f05060a040e780ee841f012c02d81ef001e021c1bd833506664eec06f8555042a13c400d8059050a3d9c8ff826280b7012c043938f00b6092c10780a703de003c1bb820306661eec948420f849608c4025820f0509092e02d82310096021c1a3824b1e3a046c35685310592152471e8b4284973c7408d847480b708c4025808700b6073c140820f8a4601ea02dc04b06e208c4043805b00960dc41188087050a07bc00780df04324d9c00d801d20320e320e7c2851d1637bc02d40ef81be3daa02dc0df0592086400e805900b649e474591ff25f101ee0c591051609012e03d84ef009603ba03dc07b009613c4077c08703de003c1bd83351ab901ee025837b06fa37bc03d8f1f050901ee025837d05b20dec6f78209010e0994140824f00f614c479c856b0a96073c3c08e2c809707f4025837680f70a041508f228097021c09482d9040207f40ff823104360a440f7800f010e4e3c132804b050a342c1648f1f0bbe0c849dd80ef202a155404084d900f6029c3dd8db080f70d1c2a480ab0fde0b5c017837f041e392c798807b0b36092c795459b82e629ac803424b9f0640ac6b6903480f74edc1fd870b20fa092c03d8173190901ee77b807b1e65012e0ff8281049e0a8402582d904ca14c4791856b948627ec62a8d8680970a0410d856b0642012c747456b84a20a0416c82650592445c63881ce89073ef47e2845d1f7d073e71186a50906073c35e86851f521a947dd8fbf2742396a241c781138d091e977917280f701ec123420f841e3a6c7558ed71aca0742107d3b707f63a543638e9c810f021c107837c828305048b7420f800a15442a9808706f621fc1a3820f1d06168c18a862d0b7e0c5c879856b1fe63bb48b68483059b410475b420f86f600143e28f290c66082c10786010bfe166c3698bad1bde0b3478f818b022a1eea5d6c34705060c4c3c0909f1c9a3b7a166cdef1e3e2eb20d7d04122d9021e0438283046e07bc00780050aa2154c1669013035d410622f91eea02707bc0078283000a0dc43e28f290c663c7c103832101de03cc94842cd800a404a043c2cd0aa6021c0ec837707b2391c00282cd010e07641bb82310aa2154c43f8e82810f00142a88553046e07bc0078087035f0ddc102833503d215ca043c23703de003c14280050aa20dc43e28f290c66081c3008087009a2c140d742cd800a154c1668237202707f410083770f8a3ca2166c27f03b20b327b3c215042640641988def08e93c8e791818c9ec73c047e0822d1c153c8e08981150f613a3e0f7800f03920a7c0ff82511d1d3c7e0228e8b25de02aa777c0a5014e00b23e2c62d0b7e1f12745c1ef001e3d8a67bc33119ed37761728e511df5348e0228ddd1a4603a41ca4e4790ee172238ec71d1a3537c61cf89fc949f2e945f483a9149d213e88b8453098e213a653c9c71f71221e0249287090111d60c682bd264e11d444348919f6e3ac47d98fa91f1a137444883fa90f3025c43c4c5983fa08da628cd391be1090e7db8e591f6638247d48fb11e9e17141218c02983f329c87b80e7068926e66f38e0b1c0a1c2470b487b83520612166c37d06ee076c118887b0599255e6288957183e052462c4481854a1d6415186550ca2120407589b89c3b12041534df19e12) (ReplayFast.packedGroup 6 0x25c489405d809a359c2ad800500ba13c4793405d809a0174057855b00f644ac64f805b2572037c31986011a2e09b43c08b09162e2cac4c6930b02450176002804d0ab601ec895805b01be18cc2f886530c0208dc02e87b903fe021a02ecc9f1ace08649b3918f0f3e050c136878100ba3142153c5232552463a06fc371047901ee026807b01be016c002837b0ab644ac6b387f70a6211449568633213e18040f484f11bde21cc879827b95122b1456b8ad9159e0fbc55c40f39e12099c7bc407b809a037c02d8371068e156c10d82d91ace001431986530a3e07a498384d906420ab42ad912b0fee11443068531193e4ab4319909f0c0203cc1c791312062062412480b51bb61bac13d8f5500f625cc276427b965e2c645998ef3029107462f285bc81bf016c191804d04f5016e06f805b0235037e026805b0ab6037c89582c906ea02bc1be882d03a20a9c72b42c9809a037c8b2837d10b9037e02680df04f713c4139cd67000a3c9c2ad40df8436016c02687f70ab614c406f827304f50b0e1d98b95075a2bd2139d12b06ea02bc139834708a202bc153835484f702bc5168afb125e2f1c5d28f55036619941dc827b048a39ba139c45106aa09cc70d42a78d8e0f0c04b8293812a2bda139c3750ff6264c04d88f683a328b457d8bc717662e945e286650f8503be04c88f281bf016c026855b0a621ab431985ff0c02116484f8b1112ea13f44ab849514c5016e02d80df009a039e02282490239037e02d925702c201342ad860d01be0df4416885d1f4e20ac7578efd1f322a44539852707423e7c54791e913da116206fc04d00b6092492b87f70ab614c406f91e90d5a27b411e8457213e0d1c5888bbc81bf092492b87f70ab60b4c16a893518b2376202dc04d031a328402d837d105a3e6472b8e7710563bf41398a7280b701342ad80df23d20634650805b235e062c41b8b411a2e09b43c08af680b7086c2ad91e90e9e41846508f150fb20ddc1a281fd231e1f9c267826d16220bac233805a81bf01340c687f7220a343203dccb703aa1aec3b1807b01be09cc21540df8b4e13b203dc9cd11d5017603d8aed164226345948b09122202e42b484ad00b901ee59d8b35091a2caa02ec66105ad013601480e705b20994153804d0f2a01745ee8281063a211c77e8f9b1f423fac6f2405d854e01343ca805d01ce0584132807b04fe171203dd1051b3e22a431982c8809b0a9c07382d900ba0994192804d17ba0c8c18e81131d16060c16082c5043a3da48eb912301de1d3c8028aad0906388c2cd8dfd03a2232435a84990d823f746018f58809b0a9c02e80e704ca0134278827f031a0c3403d855120c2227a03dc16124ce0cbc2e2404d80ba039c0028323063a04541428523009a0b0c03d404d80ba039c153800501be0c8c08a829311060a1418e82c505820cdc27f83391b4a0132153c93101cd073e2f2868c81cf00a402e86d104fe0a9c27885550a3e47f493382830592037c13285310f8e012468681cf01ce416c00c40e7a35e448c08e80e7071a3e7c7cc8f6f1f3a4f147c541cf854e0b2402e86d104fe13c42aa851f23fa037c14187c724ce0b2468681ce8f8f46bc278853110f63b74902801905aa115c125838d0af62d0a0e7c82f0ff6073c1798cbe8e9307bc00787488da30a9c29886d11cee3e647d38fa10c3a2ebc5e8893703763be42b38bc28da314c473b8375105a4b9c304884f0aa6198436887b583de08d22a9c93b06e90e361ba89ad25ce213c19e866103de1b4449d42a780520e34153827f050601742a98005031a32a4024848103fe1e3e3dd818a854f01741c68bb907b6154c30482a71cf644ac79492ad0e9e327c40b820113e247c41ba83c30f1e323414080d510562a3a3c7c3751dbe1e3c4d842a7871a0174956818d0502029c1534609905a4d3c4d6438d80ba0e34141818b031a0534024811c8b8b3e847b78e571f4e3e6c2e2806f086200f468f438d847a154c2988e7706ea20ac47e8a971506198436881ef1cf501366cf804d17de0d0a161c2c3058a154c3b38da484ab02e40aa424b932e22aa109c2f505de0bdc76a40e990fe1ed2063c25104a90176462805d00520994416811b119a2f7441a405d81d22314014826500ba078c141827f03c21554933838d018e1824109888b14863e62109c2d925b64bfc6468edf1f32340c1258cec818f499c06f8005018e084c64691451dbd0e36074805d03c6499c14188c5065f1e04768405d81d2231401482c90a620c8c88b83231bee011418e82d904ca20ac14287c700ba093c5598f171ff240041978ffc80bb0e347d38e57119234b42d6805c8f8f2f6c3ca8a0105822acc3e348c5805227ec08d8a6b050623144aa89ac94d700a411e49fb805224c60ec823c912301246e8482f9f323e9c1738f8a8f1f01945da40e981d21834014882f0f1e0c8c448828312611e3e2a98551000a21fc96592b9203245cc3c781e125c2013414282531d052246191831f03b2115484f8bda905f00a4074811b12aa22ac074811b12aa00a44178283112120be08d882f12ab00a429887fb25ce20b49a78955132f265c76082f11f6d265e17982f91d6125d661d8c3d13c2302452c8c370cc2049c94d495586ea213c33088f7274a24ee51e836d132d23de514836d12c5213e5d5836d136d03a63068029109e))))) (q (q (q (ReplayFast.packedGroup 6 0x161c06d886a82970da41f2413f837217541b68c7e81c70db433085d50ad202e40db83d5024e12ac98691e50e021c1437e869f0e7a0694358813f243201dc23e80e3070e017c031814a8e8f197429e93508e77159c3f045ed86da17b20cdc5d50bea110490c873b0e7a1d1c359819b21f5213e77c87050d1e1cac8ca80d09093284c50b895f141e231c50a48478a424e72126c5170499146e01d81d288eb00d4857424385da44d20e0c1c104863eec28d84748f633e4c702822d1df5124e24987b0906b3af41168de6903f39146ef822d1cc905e60d9809702f10ece44485430765205e8048fc28feb39a42198fc48fcf196419a92cc8fb312ec25f88948d8f1b1c61883c514a9063e61f8b23181230ec5b6818f17e51b469c891f28767150461742c394222c8c2488b2684d30ecc13486d105850d164c583448faf187430f8fe68fab3f7c30d8fe08f9f2c2c58f47cd806200e46f347c789c6136c7f247bd89f607e202bc0571c190fb669c916d07d9185e273915b13790a8e118827d054514ae75e87bd1bcd0e4e04586170a560e4a3e2c1ab069e391c31a84bd0c022c123e1c5170a991efe7588faf08c63ea23d4d1131e011e7e993885d15291e5e7d78fb11f5230e47d6475990ee35a2046c08d083d1cde25d881e8b8b171470a4733a0a21ccc81c84e3206d1cce26d84dd20751bae7048f4f00a63ea470482b71f651536271854d213242422cec26704ea3e121e0c3c10b3a282a368cb0d0752283a337c4e90cdd09a613482c28d8f2a9c1dd83b914dd1a564508f2c83eb145c0fa46858aea493a336c901120a14f4484462d9f8a3dcc7c7838f1f8518ae7d88fe11fbe3e441c78f788c13011c0f545f1844e3f922f7cbe31dc515fe0db857e8bbf1c6434a45c59c02382470b838f1c09143e2878f0109c23f02122cf0b048a3f022d3cfc5048a3c3a153c2a704d90b8e1718eac859313bc164427f8d5a09fa2cec84912f1147e6b385df11390a8602684ef054214760ff82c889ff38dc73482ed1ca90a86094804d062e167415083710b7e18b427780050b4e1314291851d0a4213bc0ff80050a3e02bc27f45a789ae289411b451f8fae147a2cec3150099166e0dc81bb11c516667588e511dfd11d67d484751ee50fb61f68fbe8b2b3c947054551808a215213fc27f1e023acc6bc8f8e84ff091413f8f0e87db091478441c187da09146f68f0b1d2e3c0c7828f071dea00dc3d2805501ba07046ff452d90621212293c46708b63f6a150c04d25a20a841be42c98fee1722150c04d025207fc18a82a104920b2405743919aaa0e4228fc5990bbe219227fc26d057a1e0450844ed9c2e487c7af42c983fe1fdc6b38347000a0dec1be83d9009a168c968862d19fe22748b18335165a43cc75b81af1fe50a860ff87f71ace001402684ef19fe35a464082bd031a1e046b84285844e3d5a140cddf044e393a13fc2451b023a5a11ac73312cd085e41b841e83ff07fc014823d042d07fe014804d09de04a431684ed042e08d430485c90b260f6c2c78eed0ac216543cb860d0a620a0c0ed8005047607fc13f878f023509fe0c6827f1b423e648118a4484ff38e47638ecf1d863b247668ecb02ea11e211ac551260e08d210bc129005213b4026855109de168c00282171dc2224c41685c90b26165419f889f054204b413f882b050a2e4c2bd8ff2842f013409484ef0c5a13b41ed80290f2a0a042e485931dda16543cb826509fe085c8a2851f0a620a0c86b818d059113fe00881eb1056147a140c55109de14c40e385bf0f5205041d391450eb24d8c0d4828103160b2664682c889db13b427f8a6a8433289410c4235838e08d2276c129005213fc026800509de20ac132851f09da20b477e8fa11f364edc22d85ef1f3d13b6277855110fe20ac29881c72596134419f8f3519de069c27a84ed02423adc0d7827a8a3f1e5477e8fa11f364edc22d84691f3e2d1475744ff84fe0764026802909de08ec0f7800f1c8d09fe1418129009a435c014827f057a06344168fa11d5e3e8c7cd8e5708622974433427fa1ae0a0c15e8029031a09fc2a884ef000a071c187833f20421e548a280d513f913f67d48eb108d23ec2094c129009913b68628bd2899f23dc1ba44599faa11847f04457a5723d8408c445190ba343478a41f584ce07d2215c6630e6d0f0e8f8885c839f08940e7437f800a0dfa0e3c1c70f890efe2a58e74875b152c55543a7800a387a1c7c26f0fe90e3645388be87130fa43e64355810a1f5219bc3b70a59095e3158256865f0bb433641f585c607d2175c685097e445a162c2c510fe0d0c3b3838885af21bc5b442b186de0ac2169c07b02ea05cc71c42a9855221cc0d49114859f37d46fc84671be509a61df83b3074e28fa091c189029a054c22b407b9d8e3ffc0b88e6a80bb03ac8be859d059d016e4b9930a809b01ec02d82d9009a1fdc2ad805d138a048c057912b193e09a2164d323156a2b0c5648149120109a689591230f0218cc7688edf0c023d8c7268e290f7e25cc79f412380ba013403d89c500b60b646b387f70ab614c408a912b22464ab4319865302461e7c3e780ad1b8227e410a887121e60c9413d8e230b36120c91686b50d82289c98b8c031e8a099c7a741238ab618cc300912b193e062c3c0814f1da23b7c68b8f631c9a38a4233826881bf) (q (ReplayFast.packedGroup 6 0xac40808be4853f44440d3829f068e0b3413f8a6121822f946068c0b0baa28320d3c05b03fe44441a282cd03620cd42d18be50202069c1d1836d0681069e19a82cd2222168c5f2834525f60b4419d8bf9034e07f45af856917ce0b345f29111068a09fc5308c0b05aa0d0a0d3cbf917ce016c15d8335059a44442d1827f14c22f941a292fb05a20cec2df85c109a213d442b81a68687430460641a798160d0c0d381ad0f322d7c2b482d50242303216ac3d109220b521a2c66117f10cee76882cd17ca040488885a303620cec1d186630683354c5fa433b9da20b345f281010b4644440d88bf90cc2354c6054335853e09fc31b8a6085ab17e42548676859b292c8888be512d2231c52d42bb9d0a0aec520839f14550aee1d183b5172d0a7e0ff805a84ff09fc96e8a4a84ff0ef48ce427b88da20ea0e8c61b03a1099e5eb858918d2491c15d8cfa843f01549b5420d89c208b43b541e189c208b402a8474814307140f181e104a20ca4129406f80de1b24341876f18ca02841d8850c83271f6c4268e42829f08c41be414d8aa628f41b0835f135103ce7b490610685031e18891ac813f0a7c143408180a6087c23a4059829e03cc002805907b6031c836809f10fe03d40c486370c6a215c91181a902a205342e0808103d105360a786350bf603cc0c481510352488c42b90631b5a0f6c0a6834103260d12103c92b23da23720a6c377135a4f2a063c14f1c5e18d204fc005029e027c06380e98c6e18d439b84f303d1031e0a78005013e0834322805901e603a4103818d0312488c6c7814d014e031c3e0420d898a12f48d5885e840f01640a780f30312488c4bb40e9813e0d941be882b1dbd027e02c83db000a053c07986370b82473c0c681890c6a215c91181e903520206281820b0402083481887bb008e0dec18d4059800a053c07980590c6e16fc2e089ed031a418c0c4863510ae488c09181e910fe02440a183930bfa140c04f808104ce03a410387bb014e414c13d4267829e016431b85bf01e6048c42b922313da21fc04f808103120e4c16c905304cd02060a7922310ae03cc0c48393236e418c0c68081239e18dc18a830f008e2c1c42580d50af62fca04fc14f10ae488c31a86370b8217f40798189072646dc831818d010216fc09189ed013e0c541878047160e4f2c42a81c183b21e5204fc707031206a483191cf05b2001404f8267043603a481882cd0381099e14382cd1e8e289c6c5898e80b3053c079833b03de003c02c81890c6e1f1472384f3050d016619d81ef001e19140a7826700b246ac723825d09e620ac11e882d27a2289a02cc1ef001e19140a780f302c218bc43985fb0da638bc75b827f13160b5402c889884ff4c9c4dc827f026e26ca13fd3272796394c5d94267867607bc0078645029e03cc306816106fa33dc1bb821b04620ccc19a8f2f2006099c8d588770ae6048c4f690530da63adc43d8ddd08f1099e993827e813f027c2ce8f3d04ce09d42118f8684f724445908b09131a2bb4256827a8677053c19d837706fa0f6411b87590c6d0cee11d882d228a3e947d08f9b085e3b7a13dc1250afd053e079818d03fe195c3fb818902a2451c0a681ab0352418c0a7932d0a62215402382a1009a1b8c28f82c9113a0b6418d833905563e04119827b059b0b341f6414f81e6148482f90c5030d03ce079814f0a42417c685818a856b48ec89185fb0c5d053e31b814f218248ea0a7c0f320da0d5483680f3031646dc42b814f1ce10a9e3a983fc843b120c293845881e703cc0ff80f3091a02940c18045056a0a9c002932d244646dc31b863510ae48ec39b858f0c0207a468684f3160e087471a8d58843b08e410e834b27960cea246c2b501e6001424686370c6a1cdc0f484f3051d0cee19d886a891b07fc079433b8f162a4a15ac0f303fe03cc15a863706320a3a15ac0f3000a3a2c0ff92230c6e18d442b85c110d10a9e1538317005218da153c2a7031601140149223236e18dc31a91ab0b1e180408e8d6921060a1c1be82b5053e08da153c1ab030600a491186370b1e1eaa079c2a7034e03cc073818a854f03cc24682c9054e03cc41b833b091a46ac130932d01ce1d3c07a80e706760d1c07d818b20ce050c4c68b0f164e24445908b2507a212a40db80bb2395123644182a686770f5c2a89104854f0a9c07982c900990a9e079874f0c6a18042fe883704c208f415340f38e9e2224079863510ae488c30085fd047a0a9c4609202854f20ac8298a2681e71d3c99693bf0a36222408a8531009a195c18885c123d2320407981ef001e1fdc02680050a3e227419d855120b61e3c3d9820910560a9c51340f3846621148798a2704f61e5c26180f31da2123455783a11575195e32a8657255a22749114889862e220e15086368e9f1d3c33a818b0c6e18cc5ee92570bfa4c1a3a7c675035618dc3a793bb19424c1c4e2451ba47640ca23ccf8d1f5a3ea47d784791f6100ee01d92770a3521fe8678b3f030d21ee57d8b0115f2191457b8afd06ea159c57985d50cc221ec57f906d02a621cc27a8249030d21ee246931490e7054c2ff932d0c5e342c0c340df81be2c8a437c4bf097640445c7486b9ff63ff47ff8c391ff10e2602f838890cf0d3460b486583fe0a3a1a2d1ff06891f86023913f008e13c412492a11c3911f62059154870f) (ReplayFast.packedGroup 6 0x385a0a2c04704fa02a201cc03902de0e1a05fc433079901ce18383151f2e0a841a9863700e63fc419c8fef08d63fb42178c3e80e70c1c15080731f2a3e442178f8e80e70a8418a8637060e3e5c1a980731fee186c61f846d1fe901ce18383151f2e0a8431b835308d6187461f404f8e12204c0d886db0486051441c858701b6070c236804107ce02fc1c585170d5e013c1cb84f70885013e027807308fd02fe2eb83d3024a036c0e1804107ce1bcc37a86f10dd21e340d2875f1abe494c05f84f70aea144414b856c88b3051491287a30b8e1e8462b804f0349114e27b851121410fb636d824284ab374c38a867d0e161b0427d822700a634746018557243e095403343db844e4e9a1e6c27907290eae40083870066382a1cfc465202d0e5e2d5879324a50e5630d84e310050e3e0b7803901b6161c1c08c91021d0afe1c782bf20590e4e33783f086e705bc695436589ba0d921a9c31306a60a8475f43658c3a119c1aa4107a0fa1b6c2c3810686ab16ec89c87a486a70c541898ec1060e0b647568eb30b0e379c01b87f11d750d2e758826f1d510d160298227006e1b342a09178868737a470c8e330e12389a1a0ca9b0a7e29ca0f4c4d703d24eec31a433b866232ca0fac4e703e90226044841e861b3f3c2128fc085e715243e842d381564b0c05742bf85fe036c2c382be8077139c01d42cd89be16220a5c1b902950b1602585508397072c162427789b61512129c1c904a5096e0ec8371266908564778849237223ea106c1b1036606d446e420586ee31641be407b85a601ec736816f1d9d07e60fc86650cbe312a0fccc0f0cba304a0c0c03924fa05bc0058108807710b403889bd0302145421682770076125c30b41dd85b20df20c7c22d00aa00d423a81d32166299410681b70d6a19846a9936e8103089c27d8053006a346435a86c103f21adc33586bd0cf6138468980670a160204330879a81cf319c66240b3831a2122016c1dd005a02ba043cfc70fae1f52016c045005a0774056407f825e0cf2016c04b03ba19d40738313061a060c016808500fe1a8412d808704762f740598637097e03c480d821d0f2e2ab41a285c5045e4512043c02d03ba012c073807f0036001410a90d1031e0814043418f81ce00b400d821503ba19d41868183010a1a8412d8005008a21f4175821d0f2e0164026818f0c5618b4123c42f1e91085625d81df042900b600281dd01ce012c0c187b902260c341898675008a1f8431b82470ef600b48e28e1d010a195432885710ade122422985a109ae077c3cb8863043a0a965ed93ca848f38d48c2931b0f81039e0ee80e6840310bc7d841dd848e076410d827d0506012c022809104020d1c11881dd023646b45c9923f059a420c05a8059069e087431582a506760bcc73e8c09245e253a19dcc5d178e0eac30f8fb485e70bcc5b089d5184a25142b481b70b150bce2cd866507ca1c1434780d10dd624bc1db895a854b2fcc5aa8c0518022fa449f85690b36162a0eec247040208c40ee81d904fa0a0c152888685c31fa438542018402091c0ec92e88403080412381d900b20d3a100c201048e0764141809105e63e647da8fb706763e3417086371f62187c49b8bd1175e2d1c33290948677091c0ec8bc085e7091c0ec8045235a091c0ec827d05e6471469142f385e6091c0ec828306762e645d283a50c6e2f2219dc24703b2011491f821c859b0b341ca4201840209f412381dd03b20a0c0228481054b0a94911834e8403091c13e91c103ba07641418045040246b408d923f25de060c02c883106761e5c4d6834f06823e9a19dc0050c06121a123c00500ba0c4c0f1830d048e0d0c13e8283008a184495c833a8693313c5034343808a02947458d0686733fc430c8fee848f0ce412343419ede3e947c58f9b1f3e11841c7433980ba0c3418990d704fa0a0c8e2863706724cf41a98aa109321f547d8433986ae3e947cd80d51f4210bc5fe405da1ae09f41418609097e0ce48be92e900ba18dc1b9834b267a20bc06a8b9e8673435c13e828306fa20b41a18349008a193c8788339072e4ba40c180a5267a475c91f841d10d60d042f78bba868720b41be90d7050602448a2835506863e9c7d2861b21e223221aacf69183d0d2602291ad25de2c1a1a2cf931fc63dec1c78fe485e720bc16d82f31f2d0d0e7048f991f663edc11785e515ce2afc483929f15a10d0641893ca867714bc583404b81220cec674804b131201d4698834305060d021a1c6530c66156c1a0cd2b1a9a349c6a08d111a96119c1c7433b839a0cec00781ef07b208dc1bd433b839a024403a804b07b20c74376404b809619d41418319038a03a41a74335801e0f5c1ec8d271a560c9c54e8a9e80970cd40258667001e0f646948ce91a8a31f44df834909f620a2025c31700950cd61e687b5001d0b565238d2a84c7366413142d19e12398c13b8fde859b0f5c0d4815111210aee186804923590ac601e8d20853f05cc234827f808235da02ec15100ba0e52060c0c110b9069e24f8b9c80b7102c8aa90c719150086166805b074600844e8405b93920086166829f0746016c0ff893d034e0aec158837105a204941e98347059a09fc53090c117ee2f9401080bb17e10ac69919111068a0a7c16a82b10e010b5616681b102950ac69919111053e0b341d1869f127a))) (q (q (ReplayFast.packedGroup 6 0x5ac30d805d0a561534862830c809f027400a821b21e606ac8a2800d017e013c7f140bf9176005404e8f5b00a6086c87981ab228a003487a8173006e139413c87a708661c2c38a87110e1e1b0434d86870ec61dbc037810f0a5601245e790d7097e05ac30d80bf21be12bc17384b3096e14447c985b522fa03ac330832503f641e4343800102c2045a087c18102de202204ec015043643cc0d59145001a43d40b9822709be1e94388870f0ec61dbc04e852b269232a486b82651eba05ac0878281086622ec30d90df095e12dc28485b4821f43cc10d809d0a5600540d59145001a073a04ec015043643cc0d59145001a43d40b987a50e1e1dbc113810f02d602747279257104643a47ae88bb1e8a099430d82ff0a2e16f42849368813b043c0b5801521ea05cc0f288bb0f4a1c5434384df006e0bfc0b788050216002c04e41e5802a43d411384311eb1043e00a821b21e606ac8a2800d21ea05cc3d287150d36089c01b84f30c120a040f28f5701ba22ec0b7810f05ca372c7a541e5a1e600540d5802f228905ce00a81ab228a43cc0f2852b08da118c0b5802f02e50796879801503564514006821b0092435c0b58461247e05ca0d5c22f04463d6a0b9c2851fad0056879821b1bf6384c11291451c1605cc70b90d70a5600542318e0f005f164c6b440159c2643cc10d8dfb044a45140b98e17001a466400a80291c29005670990f3043637ec112914502e6385c41080470502435c29588bb0436003470587a70e2a1a1c34d870b0d821c3c219919904ca2084017801509be13ec0b7806f030249f400081b7000e002c035827f05ca3814659832503f606ac288829b0dae1a3c06941ab8a6a45fc80f4173835605cc70a41ab9c2643cc10d8dfb044a4514006804e82e7384c87985a302e614ac0d580470502382c23684330f4e1c4438787630ede22ec17f83cc8357086c8798dfb1c2608948a2800d1c1607ac0f284f104ca38540d58ddf04fa380445d861b0f8610bc70841aba1e6086c6fd8e13044a451400681eb09e238540f282651c1611b421987a70e221c3c3b1876f11760bfc1ca4173843643cc6fd8e13044a45140068e0b02d64d240248ca9035638540e7828108661e9c388870f0ec61dbc0b982651c2613742c288bb0c3616d428484ae839f01749a441ab9c1611840b9d23f1c1d05ae70b85f11ebd039e006823110de07aa03ac0750641037e17782db05e23a6206bcf5501be2122040cc09184a14f4610407d892a1bba03ac00d063d012e8d987e4801f083447a823480130024651804b198a003c03e8d2900ea349c1938d45044a07bc1ec823b01ae31f2004c08100123534073831919e9039e007807d1a5202040048d4d1332349c19381730122351411281ab198a0b7c0c28d2b02d60cd40ec867280130204698803d00fa34a46a284df001e00240e78d270ed249ac28c871301ce0fea0b9c08100fa34a46a2800f04ca05cc6a6822100121464693417384ca0204048807d1a52003c1eb81ab07b2266433a8d27030a34ac0b9832714720e8451b4221812201f46948d4507ae06ac6a685e5030a0b520b5c09103560932040cd31007a02446a2800f00fa34a41128ce9071a346435b866b00fa34a46988d4509be003c63e81cf00a633ac040407d9a62351426f800f249a0b640b58ce900fa010c110874d0d7a1c4c1fc82a117a901f6048807c849b0614424817386e63312086c4df237501f6025807c820f199458a40738bca08bc5eb404f8052459201cc46d09d20f2a006c073060e013c1a982d9021a05cc01c861b09c6161c13783810a2e090c08386dd0eda1e0c36485470b6e0934282800d065d00e601c8353060e0b640398587009e043430d838b1ee500e6446803882e73f040b5c04f060e043430d80730b0e0d4c16c838a821b0c1c0398353021a05ac12186e10e2609ea0b5c073060e161c027835305b20e2c1d88708821b0a84183835310ea0d4c1838073007205ac12186db05420c54399804f02e60b64086416b809e01cc1508381111a3e12086c0470122161c01980db0d261e0c08785bb02c20f140a28f85057e42048a8403980e60c1c2c3804f06a605cc01980db03860a8418a82d90e6600e40b5816f062640dc1a1838f021e3e14349866920520fa402a84f918d2043435784130a9640b21a1c2a100720d4c43a8306862705ac0b780db08da3ae20b5c5870066036c7498e8108da0d9475c83fb071605ac38586150f460fb201cc04f060e186c15083150e6601cc1a9831305b20d0c1c38d9d00710e1e30d8587071639fa1a1c04f060e186c15083150e6601cc1a9831305b20d0c99380388687013c18382a1062a1ccc039835302e60c4c16c834306ab11b472d43438c36161c019838706aa38ea19cca7d22050c1e15083151fce013c1a9807301b60c5416c8fc509ca3f8414fc42f053d013e18a804f1f6d0a5e113868c809f0a847da83531c7e01cc0b9835305b23ea42c380330fe235fc271858700660e4c13d90d50c26183c385804f0e1905ce03982a106a60c540b98e331c420a5c701838104861b84389827b1c4d0a5e15081731c420d4c183831506260d0c0b0816f028a378a0b9ce0905b20d4c14b80730b0e186c1c5833902e638921c5c04108da0e4a19cc29700e60d4c384861b09c601cc1a982d91c4a11ac1d54297862a) (ReplayFast.packedGroup 6 0x3aca0adc5991bba0b8c74b411d8d5a0cc442e40f1835e3a1c8b640c780b2046a033c4f91ea5000e0018d36805f011407691730e9202b2001c0031a7e34cc6a380c701e2164c2e4802f05b20ffc38f86bf01e2019c0d08c79062e356c641406785b20ffc38f86bf1ac600bc08e815b1a0210bc2118d091a1633e2017c2d907fe19a43b2870b0e3e1be433e84df023a031c078815b0c9606540d1863f095600bc18c830f074206841fd8055042e333c7588ccb0fe608bc0338cfb059a49b4195836d0c1a22341e483811981085e1ff871f0cfa20f42348d72834331d415384691925047606380f10b26068426f83ff0cd21c2c9d4811d042e0c6466342178b9203c20d0c0f102b60d8c334870b1bae06846828cdd008e0c6491f41a180820fdc2348dc8818f03c426c84f3018e0d8c08ec6690e16375c3c28c78818f031c07884ef1baa10bc6e440c781e213bc25e815b018e04748628db8823b108c6e640c7885e0ffc33487650e161c7c35f867d09f203c427984ef0c9206540d0863f1a02010c65683ab1ac6344c116929719f5000e001811d018e334208ec21726e61cc438c80030239085e00180c719a2117c6c940c78006031c1a187310e3204761a98c88818f03ec6ab80eb02b603c46688045023a0c446ab40038006116c23180c7042e0d0a063ccc702b603c402280c71ac1000e001870b0cd20d8a001c4a90956085c2248447000612c41fd42178e621c641b1417183fe211a0adc38d194a34cc01e84a9072610c410b817102b6335210bcca51a6610c40ad821719ba32946998431007a12a40b8439382b633641c68d331b920a9c6d3438d9a6603c41c9846908c636fc2c98da71b92085c1c683ff09de1c7c33e86bf192620f46b9802f0b924dec680439382b634cc6528cd90862335466e82179a66137c652803d072a0fe20adc15b095a12ac61a8d33194a109c2188db482b70e4c078821706320e5c8d7815a872f12b42548c6f20ce0a34598415b872643040ad80f0842f046c07880590a72085a1c9c0f1168a03c429084ef1dda15521c6cd33194a10cc2188dcc82e305c425187550e220fda0c3c153030d0d8e1ff8353192d0d0e2c680e5089d0a9e1ca908a81e30d8c0788d4f07960a9c1a18cab1b36364c235845d19a236440168cf3071a1ad46bd438d8cd21c5c1c68d8d085210521c6c0ed008a482430887491b120e5c6874343854e0f2c1b180f11a9e119c1c68dcd196a00b468083430d6a19a41a98da6868742b46bf42a7879603c46a783a7006e0ebc1e2802d07ae0d0c15383931b72108c1e64393808a03c46a784a92412184413281611b06187417e84a507261bda1a1c3a7079600dc1d783c5005a0f5c02280f11a9e37341a18db5241209946bf82fd1bc90f366a784e907fa1c443aa80f109520a9c250861d1b050f161d383cb006e353c1e283cc87af03c46a78d01054e34221e6c0f11a9e33641538ce0874f0d8c0788d4f095232ac6cd8d930c320f346c6808507ae1ad43a884a502c2184405580af19a2011c13283a687af19a41e583531b110f362149370879732246a783cb08ce324a1e5cc9301e2353c1e5804107990f2e1e583d718f200b466343d781e2353c02183cd854e326a1e5cd4f09d20d8c0788cb9196a10bc23393750eaa1c441fa42a789d20a9a1e2c3cb079a0f142178da6879b03c46d743cb86a6428c13d43c59a9e13a41fe87110eaa4dd46d343af9a9e13a41b180f1197232d4153c42f054e4dd21d5cc93085e326a1d3c75b19e50e8601b804118e90d0e1a1872124790e5e25684ab080d0d8e69983a11a9e00f407883631b5e0e5c2338dcc86c700f421983630e161c44334875507fe4ddc6d343a1807a03c46d58dd5192e0d8c851835281e3353c1c781ff074213a407883a7007a0fac39a8db30a4215646e184f119fa368c64784f907fe08b433483de874f32c439a803718e503c61c78ca503fe0e9c3fb84eb01e10e9e6a783a109d20fac69d43a19a9e12ac6cb8d891912137444782a11ad50e5e1f88395a1460ffa158c17508620ac21c9c6bf0ead07060e089ac871f07fc1c3438d88ce11b466c43878ab60e0e02c80ae86e7182c8b14365807a0d8e27289ce86a712b425584008687109420a433592da2c045db854317a10cbe81f8ba517320e945e443278ca24cac8b1432183b20a1a18fc1bb26710c563e986ce862726845b68b7b16f22d841b6891f03d62dda183c0ff076a3ac2178c5c10b7e1e62111c20d0bfe088a16ac65d242d0afe42b850300110a166b1803508190a0611e8c5906ed07a64c68b2b081e2442004c00903d109fe00487e6849b002422b415f8012057a11ac0090a490896004859684470024744422180120e0a106c0090cb103c600480f0831f3a5c75a8ebd1bce4c940c741fba6ba0e9a0e7c3af039d07ae0dd85670176213c2ae41e5873643048d781cf90922a8c3e741aba3c6327454240c980123264064836283030b941738ec082e70b641bb410f8026008c087416b86da0f82059c0bf0165045e2df85c109ad043e2b587c0820b058408d80bf0fba0d3c76040bf82c202fc4f08105136102fe07f8101176502ce08d8eb0813b1e7415e80b280bb10bc66d404f914a45e200ad0f3043600540d59145001a43d404e804f1cca495c41180470c1243a47f188bb1ef6208425e82650a2e)) (q (ReplayFast.packedGroup 6 0xf760a5802a811f091c04743db92fe2b6455e804b118e2b7a012d09300490f360dc900d18f50b161628de0875b4ea438a868702de49f40058eb887130b6422840e7801a039c00884c6870b2cf459c89911636231c599435b893e16ba077c35b098102fe0779365017d0d563688b3306a31b4459b853d16450b560d9809705a906461a8805903221264464419195ba25f455c89030372012c5ed8ad90a7a07ac77c85630aca06e463d87010e7a1a7c4088ad50bda04fc8b3843d09ba16941c4416b83760cdc3218ef8816f06cc1c280b701760db40b585d50e021c141d38cd70e7a064425c843c86a30d4424d8acf12062ae45ed81eb15b10d46501804b12ba281446389fe86670db40f542c5a126457a140ce3706aa39a207cd10d08aa03e20c8c7410d1e11cc0cf819101a10326022802d058a20dc1be828101910b1618b82a1010e0a8418b8059058a3a2c1f9801506a10b1602280ad058a21c41998371002a23221d5c2ff1d5906060c08ec485db06041768eb086ef0bac80d434389da3f12149c425004d095e41e910b0b11010e01b80431bd9093601b83da80e7137403941c589960f320b5c1b902d5052e332814a81d307140744221a03209320cdc48f033501be137806e83e715dc1a140a1801a02820d6c1ad0441051e0a38ee71db6116c7724147a66e11a47c440bf852624b204dc3ad122a026c47c404b959602fc55f804b130206e45738ae902822b6a05fc04b157e26040dc8ae715d214f433293b5076e0dd4568873b26a21e543bf84190f962b92025cabf15ce199402c8a07028e0ee41d18a81156202fc4c08adb15c20404093804a828f2afc02c8a07036a2b9c33283e30e0a241c2d7849b15b5050629e8499020f36f478c40bf868e20b43ca92cb22a617742ed82568057279c015856713bd00ae4e8802b0376237a015c9d1005225ec4f3839d13d100a64e889e7005227ac32e802b131a14fc1dd88df03761c9c37f877113d227842d686230c863c62015c8df005204a44f589e700560764143823f017e0e944e49347133e47941a3823c817f076416c82651b0d00ae4d8802b13d1024e0a882c10f5900a6014898d13a2016408c83b911be02541d540298126168c4f3802912f627a44e88059023216442f5409383fe18da028c119023602fa014c05103b200a402c81190b2227444f481ff020e008404986311382212c2d1902e820f01440ff89e100b2046486089e50922051c4f389d10cca07cc04892de81274b8496591530bba095a028c7fb0052016408c89b1043607fc46f8fa513a218344f38f9b13be13941ee809300a2009a014c02913d227444f3834700b2046408387050d1e237c1f88377218227944f0849107ee024473c88cb133e05044e443f787e20ddc01492de87e3237c4f489d106e226c4015c9e10056278a059c0b302310f7605d81bb217e4f0c2af89eb0e0601641ee83b502310fb600b90b4817f02fc75743eb80b20af408c43e9857a063408c43e196562c945918b17118e263216ac53d05a90be64e38fc085df0bbc75842f785f20bdc75143df837606dc4ec43d992de0d7c52a43d79e1e3f9c7e28e69106620621e6c4bb098a082c19f438b80920114432435383760f2a121c1270871073e6368d14821f043c3574169806e139436186c10e261d941fc85410a1500f62c3803d07ce0bb43be80db071609ec38481cf10261c2c0b4865b02661b6c1a982428797197c9c3841085d30ba46f342df9d623fa417a82df1e250f260218a3a878f01241e343bf862e0efa1e3c00d247d0f1618c83bf818e0d3a1d7d327224608721d6c09701322122144c57921c2033a077c11901de2122104c2d90235028e08d80a313263aba0edc34f0b663b02050c2090141043e2e885f30b4a196c0d190da803f27bc61d8c21003e0db462d401f803e0eb45348059077e134a00fcc5312b202ec2a58409075e1c14395843b0c7a15848d2918722e20c4c5998091012e07fc53490cd13de007c56c92df0d96043c144818703b648fc44b43af92b206ec1ee43ad877a0e8c62e83ad1801061686689ed219e06121d5c9d113ce237c94f89de813b0a3c04e4351810e232216bcbc7175626dc4638bca835f1d040d7425d8d8e292212cc0211f6108664c1921512fd034e05c80d3223e46920e7c58705da435203dc07b023105660e783c102b2181426b8259232d080e7f385e51fc50726093926480ff080c03f41b185ae31dc937415783620d9c93a4119949625a452f8a5b118e2962047c8811f85022e8f580230026016408c82a100b2148c12e860123d6022c011801b0026023c6ec81c9075e0b6493082190756055c15e86e306a211321d7d1eb00264644150823d10563204277879e87570a8411d411f80920c642e58059023d0ea64d889870a8226da1d3c1bb078d0e868668830872f198c18f43958a960a1c90443938d0249ca1c6c815071a27fc1d48aa8871b0ed46f8438192de259c1b0896286c7271c78640178522005c3b342b39d2e3afc13a8eb083eb3c247ea8fdf1ef23ec40fa8f908007000c1594255800609521a9c00308b1066e001819a8687000c342432b800628ca0aac00302a90b8e00186b2834b000c0d242cd800619fa153c0030c99085e0018760835f000c3ae41a380061ac20d0cebf08d23f7a0cac03f11463c0201fc043007e) (ReplayFast.packedGroup 6 0x32c7e1803d1e1a38540d08842807b3f0c0928ebf0156087c07382311f2a00f473383ff00733f9c01c8fb4807b049470a80ab043e039c7ca82311f863afc0e68d49007a0d24132820f02de3ed201ec0390079087e4528fc31c2a3d7400a86e681bb037406d8fd921723e52092ce151f4a04941178fe2824b087c75f8e151f4a04dc01980ab024a1c5433e8cfb1f95087e75f8e151f4a04dc78682f51fc60a147e541f781961d32092cfc31d7e01047f188a507f1038635e867b015609940708e6701323d9410f8fca81c33f0c1248fe30d7a1c4c75f87a52012118c27a8fd8819b3afc0558f0d1fc6358c065c2fb1f6902ae7e18fdf048e1fb41f98085219e14a40168047099a02ac09185cc80e301c42a58fd080db13ec06580cd0062014c0df8d49114a3f0c1f3810d0f0a4e9c01386610e161b0460181f7024a48d43bc877f0dd206946e380e100d9084e10982f71e85015e8ee805686ef45347864345810a00bc1d08610841b3e6c7d28eaf1f4211a41064301937624dc0328a9a85a70324022802d05a5019e27d8066839322b47d9419b863208f20cbc2650ab5055e1808eae82870d146e98fe2812b00ac4a08021156a302c60887f9181d008601080590232302c608802b024e050c3a186a302ae06bc39f87730abe303c330935b1282301c05d935101a214c4048809525be2c5a0a1cc11181600ac01085d5243210fc0a18121181a072405941438166050c605802b1822486421f8c0f024e008402c811926b617544a081c9181a05746438be708120f4460380bb1e81008663189410042046401481b7181e3044609865b181602cc95f81af02c630340a989ed235e4efc1bb8381005a021418e883082c7196c2ea81c90336065c9ac87390aea179a010c1611826304460580b318c6127408283e3005604042378441181a10645f380210d52058a1f1cc110166304c5ec92b50055008608c935b17ce008489342a78a0a0f8a0d7cba5035e28a415f8bab054e2ebc1a7849d0b6641dc82742a7857e430421d41af974e01645d7843d17520e645ca85f707a22eac32e89af024e2e8c2b382a7087e110c0d78472854f2eac02c8baf0cba054c5d185671256121420491550e520a9c221c5d506e910f623b843b974224ac5d58ba9174611f4392877508761d1c5d7443b92562ea45d58ba1174611f4396869100b2071c514407d817601f2216c0bb17990fb60578e3687ab385c17f8de6879b046c21640f9a22e03e20dac4950369071e0d981c682c70ec40b1439586da0f3201cc04100710e0606487d0844b195411242ed8b460bb21a2c2a11f850cfe685839484ab136c2294227806e09520fdc01703f5072e0e5833e82d3089c0b4429f89ca0a7a190c4e50689066e32d819a850b08b4142410b88da042a166c53d13b10afe02684ef0a39026e04d8119165602544a940b78236218405b427f87aa02e4166426380560e04488420d885e02ca04fc09f00b249e415085bf0b8208341f682be841b0a840068059015e0a1c961809f24f216fc2e082bf0a0208345c886012336082c1bd409f801a0164057927905420dc419092c3046e027c13192d30c0209fa15fd223057d10b66d08a4f1d610ffe023882085970b2c67b436386c63f0a002c00507fd0dde0028376822f001408b4159800a0562214c0051ddd0afe00282be8783001454c4009800a002219fc005067d0bae00282ea863f001436f413b878204ec31a426b84d60c7c40342299f363c041148e0a884f3ecc1178e08881b103405944238a8202ca20ad2e516cd042602081090d2e1c443ff87891fc5104e92b86370496021c5e443e387ce43ac1b24361839a1e72111c22301e90d761ae836100950d267868d751fcd06260a980f323ae0622079c18b03124efc3a480f2858b0da48a141b5836a135416283bd085a32520bfc49d02fd0bc67f18fe50c323f72087c533021d030606080de85cb0b641a742df87c622cc1a440e78462039a0e3c0971cbd058e2fb816281bf0b7c06f8eaf05f60b94788409f83b20bc40e3809e873f0e7c7584411a3360a2a19bc5410231044619b83b7022100e61728038881f0a8410d91651055103601581010231101e96b8c30841f083c00040ff805603fc08c440180b20c441a743ff8c06216a1feceb1110a00821f4c0f507d10fde2708829096a16e218ecb4508aa0c721ecc03f03ad0e060328a7a86cf133c1c0836707b10ed62b383b487bb41a403d43b58cc215f21a8c9d513960e8c4b5431fa152075a00fcc2118b627bc1b68c5b0cc6256400f80b318a602ec8cf831e84bf13ec08641db916a373a09dc2690c020f0205bc60d03b502ce604894f037604ec1a380b707ba02cc0ec8371005630f42458be0816702cc02c8c09187a1f7412f802a816730245d98119076a02ca12fc13f186d04ee0158c09037230f41b68c7b0e0230dc34f8127027e04ec2d180fb04be014402c87dc84bf02dc9a983dc816f0ffc59183511d4a3024015860d187630f43308119129e035c12f80b7186d0d4660483ff023230ec1a883fd07ee46021ffcc3b16460f74604802900b206e461f835107760fdc78c43fd981200ac1b68c3c87bb35f45628c3d00560dbc61d866107ba30221fbc56718650f761ee87010f1a4a5461b43f3811e43143f643f1844e01a21f1c96714322572047c08f0fc5)))) (q (q (ReplayFast.packedGroup 6 0x7a06ac28104f23902066c0cd009a016413280af108e1e02066c04d04ca0e1c277826505920fac640831904d9010602082d9019a016444d80330a8203fa066c2d9018e033475780d505de3a5a06ac0d5019a3abc16c805904ca334c15e836681ab092c066c0590542033401980d501c20acc0a2834a81c30a840008eb081ab0a8406682d901aa3ac206ec26507050356019827905660d2c4208e36819b0b6406340cb807a43a205ac1b907ca1c0434f8314816301640558c4d012a00ac62188c7016502ae02c812900f3023c3f683f3219a433c04284cd1062445c4f6407782060d7c12140739ec611a469c407183fe00ca037c53d006501ae1508f2f002a074c35a86c1276e08dc2a78e0b01963d42027cca71e05000600382ff009e092c75e805d01ce3a9c27d81bf006638dc13c80151986186c2718deb1d6601bc1f3843307f2270c9d385a90bc6178412a910f0e161c5428982170d821a1c36c83d500d63474872800080d700cc027800700ba0bb41ea82ff01ce38dc753816d02ce1f3475e84fb00d60054037ceb308660432035cebd000e16c403584331d6501ae1138eb2809f013c1048192809f013c147879d0066064c73b806b006a3c3a035c05905fa39148bb8f00809f064c73b803506ed010616c82be800f064c7e28fe509be3b0402083e700e2092c02e8fb70542039c15680331ebe06fc003803d008e482470b8fd300a61094884804f004e1c2c0db80fd020611fc03c8226800f00cc7f28ec11f8a010427d84df1cd21fd41b2827902de21b412f870b0e1e33c42ba86c100de001c005806b1b6e1ef414d93270daa1fbc084407180ba00540c980e7049501b601e828680d300f41204061859a277202fc4e521361e2202ecec503020eac7cb403d850600cc02f803d1f520804059403d84fa017401e805f0b4601a403083cd17d20c3c00681d917b60352034c27d00ba00f402f8283005a016405289ed065e1e1c059800d03b21084152403d89e643bc01e85c280c3446c1a8813f17fe299a01ec4f3007a0c3c810405f80ba13cc141805f14fe49b202fc02d01e10176016932705060174059802d030a023a02ec05f050618dc043895b13e629b4016805d184a2b7418382c5001a2f2202fc02d264d0176141863703b200b404893270826021c00f8347184a256c62f81bb260a1c1434783971cf202d41518312807b43bc2e4403b8f0a0b3c1fa4039839a00e4022803b067e023a01dc38f007300bc3528035039a1e04807803905b2143c0b881cd105608f40ea81910d6e38447ee8fe11f9219ac0394039847a20b201ac2a105a600be01a802f05fa396401a802f05fa073445a8035005e00cc17e88191f5100d60e6803507ae0efc01981cd105600e440c8e0a807300cc0e6882b047a0f6c1b086a5103200cc4de86b70cd61af433d86b509ce3f042ba80391f7600ec7df40399f823e6c69784091f7219a40de8055248e33ec6349239024e04e405d81cf04cd00d61b086a50066139c0e68ddf103e39940e98e5b195e3972017c033005e382c01a8fbf0c3200e47dd908904ea3ea201cc02f1f7e073401c87ed05a608a41a28233032100e6019802f1f7e1864705803509c609ac2a58f72805f00bc3f680b3005e1fb40e6846705a237f2017c1cd008600cc27185a3008a00e4233821d01da089401e81d70d721dbc043863702ca3f3404282d3005e3e843db823306ad00f602e8032807307340218033003e00e401e8de500bb09d47d8403d87921fc430c842f00ba1c442c082650eaa448c058847702c2129a01cc1cd008600cc01c87f100ba161413a8fae807300cc7ea8e111bca00e429f880f1f4100ce70a803d00660f140348f9500c200cc01e8fe704063e9400683c71fb20394055814300da1c2c11886db06f20c9402f8d8480db00547ae8033007a00b47338fe31f8602ac452806d0dcd01a601982bb007901867f18fc3007a02ac0308fa51ba61c34335822f24863f2a030c03d01563f0c019802d1cce00c40248fe300c23f9c86b871b0436097c7ae4061807a02ac7f18fc31ba61c3433587110ec6229401982971eba039c7ca8587078e3f6423085b900bf0b9c7da403d80be1e7401e8f6506c5017e01e8f65006601147868fc306c6111401c82d91f4a46b416e403d8fda3d9401982d3047a06447ef40398192011401682650152414a019cfe31f86385401980ab019a03847868f3703424eda019c03d114a3f0c1f381251d7e385401993a90e161c5436086bf00be3f9c40b93791e1a003401c8f9501ce3d7400a81bf00a6097c6018d1d00da487c19282910172399c09a80dd104a055423f80771ef900e67e18ebf0072017e4528fc31d7e4ea4385803d07ce049470a803300be086c7b2801500c20ffc0738e671f2a070c06d807080bf168c4528fc31d7e4ea438a867d0e161b0401e83e7024a0d1c70a80331a9207dc786800d00be3d740df805304be09346018d1d00da0fc433083250bae0a4405c8e67026604d406e85e9104a11fc3c88f7d00ee069202fc12503ee3c342d188a51f863afc9d487150d0e19f470a803301ce08c46b78f950692399c0e180db04ca017c034800724fa3ed202fc70b007a3f0c1f38ebf1c2a00cc02f807198ae11fc0388f7c83ef22947e18ebf27521c5435f8e15006607da065c81b180500f675f803d1e1a) (q (ReplayFast.packedGroup 6 0x20b49e58050805f0a84017800d01d100be150863700320024147809f06f900660048019047a0a8431b828f013e081200cc1d9057e03a200bc06d0515002600486370b46216442b92232182016405782230131002602c80af0542002400c801700f601340b88781007d005e004802f002d00fe08c802107724e2a00cc009002e0064017c2a10336013200cc05909fa02bc06b8e58802f0afc02c90c110b204ec00b80410586096200bc0af0869002602c80090082005c45e80190c6e430442c80e902761cdc7cc8eff02be031c01f84fd00d50066020801700b20a84051401780b20024020884905b2005c057801901160af4300902122a61b14319401785b2002402c90c10c6a216445780af0c6e010442487ed057a3db415a8cef005e076c0fa81751c89002604d82d9002e006431b85bf0b82215c00486350bfa016402081fb041629d40578041109218dc16c87ed057a0c5c7b68d2c8033016415080af0082212415e89c5105629e447d8a770746396404b81da802f026c02c860110b218cc05784ef0b7e010400b8849057a4f1c18881a90552289400c409b81360afc42c409b80b202bc13480411cb23ecc1c282150a12026a054c0410fda07a453d407ba01e01ea04cc0b30232025404c8c490136311c5fd866509224c3a04cc095005604641f0813f08563102022c04517da30b44a58c110132295416a8c310152291c056c1ff218102a604c8a55184602a4758810113b502a652a8c111846126c4a58097257245cc73940999296276c0db8c2d00b2101c6188c11184612640548b69013202fc09480ac813330c46088c2d12962c7404c842d183502fe0a9818b277e27b40538e8b064e1f02056c34f0b66413a054c607012246ba022cc2d015230c4608815d0c16252c0228b690ad202e43f5877521920672054c15d0c16048488a80f709ea18ca022cc110c16252c6168c31080e371458e855b013202fc8b180a9010a02b402289ec817f2c746168c310cba252c52a825d093e0d6c3bf87a1237a3652054ce910932308a041cea1028e08ac2bd405d80820e12029c04107c1011e67d829d036e496c63492470b1202ec2ea90750d160342020c2650082156c02e8265015e011c829805d04ca44fc022804700a6010401983b307763ea42a1802b0a7e25440db80a90b460acc4f68c45079611a400f4053810602c4029408381ca02a402e804720a6010413280bf035a164c041926d097a03e413040bf808e0acc01987bf04ea1ea2054c0a900a6021c05840a9806601041328355008e0acc0198e4104ea453a02ec0470f39014e02382650f3a4724829404784ca011c33a8053006600b406a80e080a7011c27882650cea09ca023c0ed008e013477880ed008e01340e480ed009a014c0768047019a02a405f803280a703b40238deb09be033405483fb0e161b6c07e826500a6086c2078015116e099407e81e7064a03b4073805d1bce385c41c8e0480bb010402e8300815338c406a82a10065014e26f80471bd6010413283fb0e1a19ac029855b006610cc2a085891cb9014e0768053009a011c6f580cd006609dc45b853709be011c07e80ed0082099411880e706822074025800709fe16a41534053808e03340298f4d1c9e0a8401982791e9d014e07680471bd64e9c12f866109f606fc26f83fb0e2a1a6c38586c107ce03f402080cd025200cc02b85370aea175c35780530152385c00383431cd217a468e8135026603643c9827f064102a62eb83d30b06161c2d482e30fde1892029c03301fe011e07e826524ae00cc0768041008e3acc7e28fa905fe0cd2023c0fd0196011c118826503da12f410d9257006603b408580a91bce3af4753834b00a605a46db82911049042e1328e171fca3d7c7db805302d236dc13782911aa23dfa054c27b0e1a19ac38583e701fa032c023823104ca086c92b80330082223419a82ff1f663d3c7b884fb0d1a16a469e404784ca03f492b8033008e03b40668fa71f3202a445c40fd81fa03b4066800d009a042a07ec0cd01da003402688b681db0334076800d01fa22dc085c88d117104267578f8b01b63e6c402926d0af503f60208265072103b6020834e819b033407640a98152186c05840ed81da011c019826501fa09bc084821b01963bac16c87c7021a042c7098e0b03a2385a085c265026e08bc7e08f7b1fca02a40b0810a821b379c1178ebc821300cc07e826f01da011c1329209111a0d2c7b98e011eea3ddc2728055026e0a4a07ec0331d623eac7d984db1c12109c02a813704ae15040138fa881db00cc076803301fe03f408482791bbd042670480fd8066015407e8137021a04247d9410d826e03f402a8033115a042626d82570a82009c77840ff9d6209e471b40fd9dd2109a076ce5d04f23eaa06ac5311de203b423080d501fa0aec02487c701fe3964730861b01624b6a07fc53104e2099419c83e704f23eb47c68fb306ca14540e185870e261aac27c8faa81fb14c43ce40ed9cd209e47db40dd84620b8475340cd8082065a05fc53f003d010606680dd0f3a03341328f6d0082003406680dd04ca09c405f910307d102fe066804100b2180442b82bd116e4b244b24041819a00cc02082650752033405f80e500b2046c01980ed1136040419b40ed80b209941f640e581c200ca05fc04104ca016405f40e18846) (ReplayFast.packedGroup 6 0x1b693680f080d30024094809d00c30024030806900da0d3c3c393bf218a13d407883170632100411e8045017901b605880090252021a034c0090252018417980af007a0a1c1278069213e390422a8075052901a62a482f309ea03c2030c009025202cc03480af00c200f4143854b0e0d01a605580b280c302bc521803d25d9014e03082a1006601041c280b10a7a014a030c059008a010409480b11c0e0e14019853d04c5011600f835d003201143ca80410ffa0d1c030811303fe418431d80b110ca047c0434061868e01043fe801f06ba006404c8045022a2f6c3ca8183014a3a2c079831f067a176c20083ae808b007c1ae801900821ff40ff8bdb0f2a01641a380450c7627b40918ed1031a00f403693350f0e42f4383808306b1016e336803280a3003400c4045825a04bc2148edc803f007c04a402f8b5a058a00fc01f005e00240948079008a252460c8c2707be27644fa80651c0e0dec1be840b185e252404790bf01a61a245b38745012605dc5f54045805e002403c804500a201844ee4051801200bc02280790a7a40743bf805112861f2c4a34051801200bc022807900a2219c4eb4051801200bc02280790cc2142402d89d319be3052022cc31080e30a460d865d00d1007e017800900f2124c0398051003e30c4614894b0136306a00fc509008a14f480e877f0eee1a9c34786fb0e461dc4635807d012e007c0d9828901a210dc60b8065033217d497e81790a762a9203ec9430b9e251a039c94914a630bc60c8c270b9e1d2c2af81c680a3294c52b8a4d00a22942030cc2f129a0d3460e4045929a007c60e402f80fa01e4020802f008a0104004812900660184040836f0fda00f42a487d1264e01cc2d1818e805f01e442480af005e21e4487407d801204a403e808f808245d4019407d801204a403c807d0732026470380a300320d3c05381871d5e00f4103808f00ca0182053cc99106e403c00c803d014e0e2419483c28147054c8d789ed014a00f418e852c813320b40c4879480fb054c4f680c9031501e604c807d156a07fc03c407d80122b0404c83db11fe27fc55a82d503562aa46e28abb0bea01f455b409b8bea01f204cc04114f101460288746811f084c78d81572015022e18d80df00310226004855a80f73a7c426839e80db21741918018805f00ac02e8041005d01a69a880518f961dfa026c00913ed00be004855b00de2652007c00911da00ac00788e7005e233c0da88dc801f0134017800911da003c05b88e2801f0024476802f119e014446e8de10dfe1dc437e90c90e0a1a9c38086e9077a003c474865d11aa15a403688db073610649a2823f11b20ab414d80690332067c015853d093e18a40bd86270b4603ec3209353068e0cb2036c00911da00bc46788dd1bc21bfc3b883bd11d2069c015406991d223542b488d103e20a62028c051001223b2028c02b00a2371446d405183fe00bc467849f11d214f41d89024805f0024476802f11c5013602088d2805f00bc01584991f6100be46e83a511b60eec46983b7003223a4015853d005e2354026802b02a246d4474808911c20fbc1b988e6809b23a41db80190776234c1d288db005e23542b4802b0a7a0f3c32e91ff009a029c052831f11ca0e6446c85d911ce17d4195404d91d200ac29e91af11ce0fbc470402f82a2478432887ad058e093c8c98e1d014e0dfa00fc1c721c2322a00cc1af005e007c00c80511c921572017c01f00a200bc00c8375009a04641998068809b1c14347806d0032007c004804c80db00240178019146a2eec0e38bc280d301447248375003e199400c802f007e28ba00fc051005e00640048bd114620ef403487050d4e2edc04b817f003d01a60048bd1005e28c41de865f24c60062031cc9d005501464db800913760024017801912c6013664e8104807f06ec1f287010f1a1cf434f812722ce4a5409f8395243210e402a80630a0a100c2ef908e805f02c40178bbf176214f4026402f86ea197c01f8161003206ec1e780bb005e159c0a4929f24c60e7429f853d0e0a1bf4381868f0e561dcc85f9161082e0ed401880550cf249cc27c86810cd210142ea81f3027d00be5db803f0cbe006405d9187005d00fe15f8009007e2efc5e1806f1761013615f8032807f02c41dd802f8cbe006405d816103760f3c1ba802f0ace00fc2ae81eb197a18e41cb8ef90e0a2144429802b0a0e1414031872b021e0e4c8b0403f80320dd40dd8e490ff64a342168621012246bc4da402f85ae0dd200cc019001224dc4978499125900664998009126e06bc017890d0a7e0eec08381b9003100be4998009126e07fc497834f0b66413c29e892c803306ec46b4009805e216431a80190012016401f92b922e6104201fc02f0c6a17f442c8019001201a4017885910ae488c31a90c100b21b4c111840d07f900be0ff800880330024056800903fe00bc00480590c6e18d42fe803f0b82045c02680190a9200f4179831b2262082c0e54019809a18dc31a85fd007e045c01780190012016414690d7061e0f740e28794809b18dc01f85c10c6a215c911802f0032002402c8c6f009a0a3c86b83e8809b09442fd8549007a45cc18d913104a6470a01fc859005e0064004805901d200fc6378251051e20ac2a49173071a023c0608dce807f03a442b802f0032002402c828d046a))) (q (q (ReplayFast.packedGroup 6 0x10bc6eb40259f82004400280750b460074048821b05b207340ca93110d6e19ac35e867b0d6a19a42738347008e3ee200ec1cd0542027200ac005039a3322008c019000600140e6815a800b00140138025002a073400e8011001d00760018041004a009c00c8015039a06540c9806b0422007419d4025804e00540e68025046e004600c859f06621f648f3807b01d646b400882ca804b000c020821b004e00649db802505f63aca013c015004e0dec198800e804f005410d830905420734185869505b201041ec86bb0ec608dc0f7802706120c2c9934027801600940208de5039a00cc12285950b4e3ee41fb87af0bc61c742f08583018500960208dba802b0054010c1cd047900560e6882b0019003e00a800d8082003447d800903fe016a006c3db001a007c025802102c24c343818773000a002c00787eb101a202c0718ac680430034004801f00960f6c0108acd06662b4a010c00d0012007c025802107b6327495880b280430f6c1b681b90cca04645048191066614f484e8107007e2b8a007c0091191003600681ff00120864019400d808225c2005c00f06262da4012802d00122dac48d81b7055e2d24013800d004212649458415006a07fc827834f0052286c024800b16c900a6004800f2516009c006802116d60c4c24c8b69005a246c5b38415006a07fc827834f004a06dc1578b4905aa010c20c802916c900b6007899c8053003c0048b6b093a002c012c00f16d2003c0048b6b062603ec5b3899d16c604040178a1b13da2d92007c00f004a26a2007c313005a16b4012800f007200a490389a280530094018800f005a16b40148027001a0d1c0d88189134a123c1a983a5007500e6012800f001200e2016c00913560096189802500122e344638b82804b00b40278313004a32749588b72804b0c4c30681b90052009402a836d0b5a231c63f85d716962df450e8049804e00341b88189009101560148041004e00345778a21170e07644f691af1d16032411c4025805a013c02a8a21004a06c45a7855d0e021cf40958b80804b01045778029004e00341b88b81004a00ee01d8042804b009434e4055805a199498685ad118e1bfc3b893590a7a2dba027c1b900520104485892706264ac42d688f1009e248c3e48920809f27b48d780fb01920abc0c48916805301540048029037200b40278b8d16e60504189404f809e0c4c02a80291c9200b43ef87010f1a1b9434f81b9003201041e78305027a0ae494e8671173606f468d883f0c8e174c283810f0d69013e00480290032013c0164055801200a400c802d076e013e1898077170500a600c802d004e00340a6800f135200244d580290a7a05aa01cc039005b00b40048b8a805b013c50f89a70cbe183449281bb00ba0c4c5c4836d0b5a00b402a805f008617dc1d28bdf074e123c2eb8b8503122d3202fc313171216b48e780fb1aa62dfa02ac027001a18344d38313171216b4016804f143e24940dd8371169a0abc23d80fb0f2227b43a08b8502562dfa016c31300320d3c081802c809f2e244d392b1062501260208af100ba0104044806f15d9010e5ad80090086266c5ae8b590cc224645a8836d16a60ccc29e8111007e2d5a021c91916b200245ae8b51193a2d4a01dc2c10d32096c03f83c0806b0104575403180822612016c0031d81009e10d801f001200c40168027006a00e64d5806312c100d60048129006600c4016801f004e00340a580650e0a1a3c01a853d019e288a01ac00d004e019400f800916ea04641de8e08806300b4004801f004e06ec00680b1025200cc29e802b06d2052c03287010d3e459c5b7402d8012007c01381bb008200341c28b71171607fc32f8033134e0da403283e51c161c1421991d0804f0104492890b123a07fc019853d001224a2006c009151600341ed8a870a7a01c200dc0031d5d00360208a7080170c4c5b1928b258e2da2001c00b0c1a04a404383c50005002e0018049000a02c411040038016000c020823d1056006c01c804f138e4f247058a65001a078200dc00b105608f478481911bda3bf4001850f1e023c0c27c80551a6a009c006c36d003d002e001804101f60d1c15083bf006a00cc34a8f0f1e12339c8a68ded1e023c0c021842f0076119c26484f900aa1c2c38a870d1b5212dc28985150a2219a433e866b0aee3cec92285090bc20adc1338027034611c40db928080073f7402080031e1600d411e882b03220be2001ce131fba350c02080fb039a00b47328fc1086200c400d834705420efc00683c700661ccc1788fe500323f5c10e878900be36a42c2870b0e22144c288872f0ec6349433080030afa17543bc924108961b9400582b10605006e00d8023801204a200dcfa31fba3f040168e65086200cc272801b0e221d8c15d8f93004600cc2728fdd05b20c640438fe508ce4c72011c01905b63eca00dc3650f0a377a009c1d9003100160028009025201840208013002e152c07a83e901660e2c10e82eb25b5004e004812900120f8407a84350a96079420d8b3f083a131425e818b02b10016004812900c20d3c00283170632004c11e80a8802700241a78005063204a4030828e800b00243c388c30252018403480b301ea107c2a5841b011a004c00d8023275a031427a8131000a121c2798651055647ec58191a3011501a6004806909e6) (ReplayFast.packedGroup 4 0x3ea413d870b0d82015c7a7402f9bce3af471b8eb300860d92011c02b03ba05cc0ff8033000a00bc10480590192008c219803a805f0124016c00905c900ae0018051006200140ff80330096007600e802d0056036c14f802e8097014400281ff00660994012802900230044017403b85ca00ec0124049823a08da023cfa309b63e6c1d68f9880870b6406e401985b2053a005c0190142002a01fc2d9105900ee16c87dc80730c3c00c403783be006201ac1e3003100160028f008063001474b402f800a3c22016c0051df500ae0028efe805300146f64027800a3bf2012c0051e1d008e0028e44804307f4005401d8616006200ac0b3020600aa008c037085e1fc430c84b7099100160118011000a000c00a40058066004400281cd00061ec445a88351ec6036c14f8d38802300440064015800a073400a87b1045a0ba2008c021054200cc001801105b2086c0e6819526220074012802d0052168c04f8027006210947158011003a00a404f802e806300441b88347005607e404a80b5037224e40778952805b382c012c01d0436004416c81cd032a4c4435e8713004a00a4016809f1bae0c34017c0850f0e107a016c1cd00520044012801d04360b640ca93110d7a1c4c6e98caf221210bc04f8787218a40f2014c011000a01d2013c6bd0e26)) (q (ReplayFast.packedGroup 3 0x2c001800902520832005c001047a00dc0018041001222c40369326800f0434757400180060004003802d132d001e0008007068e002c0f7800f002608f2007c00d003e011416f89f5104e0da41b5804d0ad202e40be8de0800f00041a3800b000e00fc010906a800f00041a3800b03fe003c00381c0801f20ac11e800c801708ec00740078016005a000c001000e03ec00d4007800e07fc0008027007a41a400a8eae800f000c0008027006a07fc01e90691cae00cc1328eaf000e00e47cc816f00120422003ceaf1c62011a000c003001200ac0ee8023003200f410d8173064a07fc01982e5000e00040178fb300ce) (ReplayFast.packedGroup 2 0x400481dd000a000600480030082004400680070002003c7d18509001500060008052802300041c2400f80021ff2005c00115190026005802d0002003c00182a1006600249938354801f002c001800905ca092a005c00b000b01440018031054200cc002801d00a2001401482a10066010400880248017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25244 : (runProg 6 (evenMask 217) (s25244,get4 s25244 0) p25244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h88 h94 h96 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2279 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s25244 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4186,(R Z7642 u94 94),(R u1 Z4 1)⟩,⟨Z950,(R Z5064 u102 102),Z950,Z950⟩,⟨(R Z1787 u36 36),(R (R Z5690 u106 106) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z3154 127),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4536 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1112,(R Z5206 u124 124),Z1112,Z1112⟩,⟨Z2319,(R Z5982 u68 68),Z2319,Z2319⟩,⟨Z3372,(R Z6999 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z472,(R (R Z4775 u72 72) u102 102),Z472,Z472⟩,⟨Z1308,(R Z5337 u120 120),Z1308,Z1308⟩,⟨(R u113 Z2635 113),(R Z6219 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,(R (R (R Z7205 u24 24) u88 88) u98 98),Z3616,Z3616⟩⟩,⟨⟨Z697,(R (R Z4935 u76 76) u124 124),Z697,Z697⟩,⟨Z1452,(R (R Z5497 u107 107) u124 124),Z1452,Z1452⟩,⟨Z2912,(R (R Z6522 u94 94) u116 116),Z2912,Z2912⟩,⟨Z3832,(R (R Z7440 u94 94) u110 110),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4254,(R Z7722 u94 94),(R u65 Z27 65)⟩,⟨Z974,(R Z5100 u124 124),Z974,Z974⟩,⟨(R Z1922 u102 102),(R (R (R Z5735 u96 96) u106 106) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3198,(R (R Z6837 u68 68) u94 94),Z3198,Z3198⟩⟩,⟨⟨Z272,(R Z4618 u102 102),Z272,Z272⟩,⟨Z1168,(R Z5238 u102 102),Z1168,Z1168⟩,⟨(R Z2369 u48 48),Z6042,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3437,(R Z7049 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4807 u72 72) u107 107),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1339 u94 94),(R (R Z5382 u102 102) u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2732 113),(R Z6338 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3661,(R (R Z7244 u94 94) u110 110),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4959 u76 76) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1502,(R (R Z5533 u96 96) u102 102),Z1502,Z1502⟩,⟨Z2961,(R Z6578 u99 99),Z2961,Z2961⟩,⟨Z3878,(R (R (R Z7508 u24 24) u88 88) u110 110),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4338 u103 103),(R Z7804 u110 110),(R u1 Z44 1)⟩,⟨Z1025,(R Z5129 u102 102),Z1025,Z1025⟩,⟨Z2084,(R (R Z5802 u102 102) u107 107),Z2084,Z2084⟩,⟨(R u63 Z3237 63),Z6899,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4700 u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1262,(R Z5267 u96 96),Z1262,Z1262⟩,⟨(R u113 Z2528 113),Z6111,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3498,(R (R Z7094 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4850 u72 72) u96 96) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1390,(R Z5420 u96 96),Z1390,Z1390⟩,⟨Z2769,(R (R (R Z6386 u24 24) u88 88) u110 110),Z2769,Z2769⟩,⟨Z3722,(R Z7290 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4982 u76 76) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1518,(R (R Z5564 u103 103) u124 124),Z1518,Z1518⟩,⟨Z3009,(R Z6662 u116 116),Z3009,Z3009⟩,⟨(R (R Z4014 u72 72) u102 102),(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),(R (R Z4014 u72 72) u102 102),(R (R Z4014 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨Z147,Z4450,Z147,Z147⟩,⟨Z1074,(R Z5164 u102 102),Z1074,Z1074⟩,⟨Z2144,(R Z5875 u68 68),Z2144,Z2144⟩,⟨(R u63 Z3269 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4743 u72 72) u76 76) u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1292,(R (R Z5301 u107 107) u124 124),Z1292,Z1292⟩,⟨(R u49 Z2545 49),Z6163,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3560,Z7150,Z3560,Z3560⟩⟩,⟨⟨Z671,(R Z4906 u76 76),Z671,Z671⟩,⟨Z1407,(R (R Z5457 u96 96) u106 106),Z1407,Z1407⟩,⟨Z2806,(R Z6435 u110 110),Z2806,Z2806⟩,⟨Z3773,(R Z7321 u94 94),Z3773,Z3773⟩⟩,⟨⟨Z907,(R (R (R Z5022 u76 76) u102 102) u106 106),Z907,Z907⟩,⟨Z1629,(R (R Z5618 u102 102) u106 106),Z1629,Z1629⟩,⟨Z3073,(R (R Z6721 u68 68) u98 98),Z3073,Z3073⟩,⟨(R (R Z4096 u76 76) u106 106),(R (R (R Z7563 u24 24) u88 88) u110 110),(R (R Z4096 u76 76) u106 106),(R (R Z4096 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4210 u96 96),Z7677,(R u1 Z9 1)⟩,⟨Z960,Z5072,Z960,Z960⟩,⟨Z1871,(R (R (R Z5718 u96 96) u102 102) u106 106),Z1871,Z1871⟩,⟨(R u127 Z3165 127),(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4548 u96 96) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1125 u88 88),(R Z5215 u106 106),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z5991 u68 68) u98 98),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3392,Z7014,Z3392,Z3392⟩⟩,⟨⟨Z481,(R Z4783 u72 72),Z481,Z481⟩,⟨Z1317,(R Z5343 u102 102),Z1317,Z1317⟩,⟨Z2665,Z6227,Z2665,Z2665⟩,⟨Z3620,(R (R (R Z7211 u24 24) u88 88) u110 110),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z720 u80 80) u94 94) u110 110),(R Z4939 u76 76),(R (R (R Z720 u80 80) u94 94) u110 110),(R (R (R Z720 u80 80) u94 94) u110 110)⟩,⟨Z1470,(R (R Z5506 u120 120) u124 124),Z1470,Z1470⟩,⟨(R u49 Z2927 49),(R (R Z6535 u98 98) u99 99),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3854,(R Z7484 u110 110),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4270 u96 96),(R (R Z7739 u98 98) u99 99),(R u65 Z31 65)⟩,⟨Z984,(R Z5104 u96 96),Z984,Z984⟩,⟨Z1932,(R (R Z5745 u96 96) u124 124),Z1932,Z1932⟩,⟨Z3202,(R (R Z6847 u68 68) u98 98),Z3202,Z3202⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4640 u103 103) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1180 u88 88),(R Z5247 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6062 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3458,(R (R Z7068 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z525 15),(R Z4812 u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1355,(R (R Z5387 u102 102) u120 120),Z1355,Z1355⟩,⟨(R u113 Z2743 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3684,(R Z7251 u98 98),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4964 u76 76) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1506,(R Z5537 u96 96),Z1506,Z1506⟩,⟨Z2969,(R (R Z6590 u99 99) u116 116),Z2969,Z2969⟩,⟨Z3882,(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4350,(R Z7838 u110 110),(R u65 Z69 65)⟩,⟨Z1045,Z5137,Z1045,Z1045⟩,⟨Z2105,(R (R (R Z5814 u102 102) u120 120) u124 124),Z2105,Z2105⟩,⟨(R u63 Z3242 63),(R Z6907 u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4722 u120 120) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1268,(R (R Z5282 u102 102) u120 120),Z1268,Z1268⟩,⟨(R u113 Z2532 113),Z6118,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3521,(R Z7108 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1395,(R Z5432 u96 96),Z1395,Z1395⟩,⟨Z2776,(R (R Z6393 u24 24) u88 88),Z2776,Z2776⟩,⟨Z3737,Z7299,Z3737,Z3737⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4993 u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1522,(R Z5571 u106 106),Z1522,Z1522⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z6691 u110 110) u116 116),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,⟨(R (R Z4038 u72 72) u120 120),(R (R (R (R Z7535 u24 24) u88 88) u99 99) u110 110),(R (R Z4038 u72 72) u120 120),(R (R Z4038 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4480 u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1082,(R (R Z5175 u106 106) u120 120),Z1082,Z1082⟩,⟨Z2154,(R Z5915 u98 98),Z2154,Z2154⟩,⟨Z3318,(R (R Z6958 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1296,(R Z5312 u124 124),Z1296,Z1296⟩,⟨(R u49 Z2549 49),(R (R Z6178 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,(R Z7171 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z682,(R (R Z4912 u76 76) u102 102),Z682,Z682⟩,⟨Z1411,(R (R Z5462 u96 96) u124 124),Z1411,Z1411⟩,⟨(R u63 Z2815 63),(R Z6454 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3799,(R Z7351 u94 94),Z3799,Z3799⟩⟩,⟨⟨Z913,(R (R (R Z5027 u76 76) u102 102) u124 124),Z913,Z913⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5656 u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z3094 u44 44),(R Z6746 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R (R Z4114 u76 76) u124 124),(R Z7567 u94 94),(R (R Z4114 u76 76) u124 124),(R (R Z4114 u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4225 u106 106),(R (R (R Z7693 u94 94) u98 98) u110 110),(R u65 Z19 65)⟩,⟨Z964,(R Z5079 u102 102),Z964,Z964⟩,⟨Z1881,(R (R (R Z5723 u96 96) u102 102) u124 124),Z1881,Z1881⟩,⟨Z3186,(R (R (R (R Z6802 u24 24) u68 68) u88 88) u110 110),Z3186,Z3186⟩⟩,⟨⟨Z247,(R (R Z4596 u102 102) u106 106),Z247,Z247⟩,⟨Z1129,(R Z5224 u96 96),Z1129,Z1129⟩,⟨Z2355,(R (R Z6014 u68 68) u110 110),Z2355,Z2355⟩,⟨Z3399,(R Z7032 u110 110),Z3399,Z3399⟩⟩,⟨⟨Z485,(R (R Z4790 u72 72) u102 102),Z485,Z485⟩,⟨Z1324,(R Z5356 u106 106),Z1324,Z1324⟩,⟨(R u49 Z2701 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3637,Z7215,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4949 u76 76) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1492,(R Z5510 u96 96),Z1492,Z1492⟩,⟨(R u113 Z2943 113),(R Z6547 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3863,(R (R (R Z7497 u24 24) u88 88) u110 110),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4302 u120 120),(R (R (R Z7763 u98 98) u110 110) u116 116),(R u1 Z36 1)⟩,⟨Z998,(R Z5112 u120 120),Z998,Z998⟩,⟨Z1942,(R (R Z5752 u96 96) u124 124),Z1942,Z1942⟩,⟨(R (R Z3225 u94 94) u128 128),(R (R Z6880 u68 68) u110 110),(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4664 u106 106) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1242,(R Z5256 u124 124),Z1242,Z1242⟩,⟨(R u49 Z2511 49),Z6079,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3465,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z4820 u72 72) u107 107),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1369,(R Z5392 u103 103),Z1369,Z1369⟩,⟨Z2753,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2753,Z2753⟩,⟨Z3699,(R Z7256 u98 98),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4970 u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1510,(R (R Z5551 u102 102) u103 103),Z1510,Z1510⟩,⟨Z2981,(R Z6598 u99 99),Z2981,Z2981⟩,⟨Z3886,(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4385 u102 102),(R Z7852 u116 116),(R u1 Z90 1)⟩,⟨Z1052,(R Z5143 u96 96),Z1052,Z1052⟩,⟨(R (R Z2130 u106 106) u107 107),(R (R Z5818 u103 103) u106 106),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u127 Z3254 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4734 u72 72) u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1283,(R (R Z5290 u103 103) u124 124),Z1283,Z1283⟩,⟨(R u113 Z2536 113),(R Z6131 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,Z7117,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4873 u72 72) u102 102) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1399,(R Z5443 u96 96),Z1399,Z1399⟩,⟨Z2788,Z6402,Z2788,Z2788⟩,⟨Z3742,(R (R (R Z7310 u24 24) u88 88) u98 98),Z3742,Z3742⟩⟩,⟨⟨Z886,(R (R (R Z5003 u76 76) u96 96) u102 102),Z886,Z886⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5585 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z3019 63),(R Z6698 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨(R Z4060 u76 76),(R (R Z7544 u24 24) u88 88),(R Z4060 u76 76),(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4496,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1086,Z5193,Z1086,Z1086⟩,⟨Z2204,Z5951,Z2204,Z2204⟩,⟨Z3325,(R Z6986 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z447 65),(R Z4753 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1300,Z5326,Z1300,Z1300⟩,⟨(R u113 Z2574 113),(R Z6194 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3591,Z7180,Z3591,Z3591⟩⟩,⟨⟨Z689,(R Z4921 u76 76),Z689,Z689⟩,⟨Z1422,(R (R Z5478 u102 102) u120 120),Z1422,Z1422⟩,⟨(R u127 Z2850 127),(R Z6478 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3820,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3820,Z3820⟩⟩,⟨⟨Z922,(R (R (R Z5040 u76 76) u106 106) u124 124),Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5672 u102 102) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3124,(R (R Z6753 u68 68) u94 94),Z3124,Z3124⟩,⟨Z4130,(R Z7586 u94 94),Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4242 u120 120),(R (R Z7708 u94 94) u110 110),(R u65 Z23 65)⟩,⟨Z969,Z5087,Z969,Z969⟩,⟨Z1896,(R (R (R Z5729 u96 96) u103 103) u120 120),Z1896,Z1896⟩,⟨Z3194,(R Z6816 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z263,(R (R Z4610 u102 102) u120 120),Z263,Z263⟩,⟨(R Z1151 u24 24),(R Z5233 u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2365,(R Z6022 u68 68),Z2365,Z2365⟩,⟨Z3418,Z7040,Z3418,Z3418⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4801 u72 72),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1334,(R (R Z5366 u96 96) u106 106),Z1334,Z1334⟩,⟨(R u49 Z2718 49),(R Z6310 u98 98),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3644,(R Z7235 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z732 15),(R Z4953 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1496 u94 94),(R Z5525 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2953 113),(R Z6562 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3873,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4322,(R (R Z7767 u98 98) u116 116),(R u1 Z40 1)⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z5116 u96 96),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z1989,(R (R Z5797 u102 102) u106 106),Z1989,Z1989⟩,⟨(R u63 Z3232 63),Z6889,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4684 u107 107) u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1256,(R (R Z5261 u96 96) u106 106),Z1256,Z1256⟩,⟨(R u49 Z2524 49),Z6095,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R (R Z7089 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z582,(R (R Z4829 u72 72) u102 102),Z582,Z582⟩,⟨Z1382,(R (R Z5405 u107 107) u120 120),Z1382,Z1382⟩,⟨Z2761,(R (R Z6370 u24 24) u88 88),Z2761,Z2761⟩,⟨Z3716,(R Z7279 u110 110),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4977 u76 76) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1514,(R (R Z5557 u102 102) u124 124),Z1514,Z1514⟩,⟨Z2989,Z6623,Z2989,Z2989⟩,⟨(R Z3990 u72 72),(R (R (R (R Z7522 u24 24) u88 88) u98 98) u99 99),(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4416 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1069,(R (R Z5158 u102 102) u106 106),Z1069,Z1069⟩,⟨(R Z2135 u107 107),(R (R Z5844 u106 106) u120 120),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R (R Z6948 u24 24) u88 88) u94 94),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4738 u72 72) u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1288,(R (R Z5295 u106 106) u120 120),Z1288,Z1288⟩,⟨Z2541,(R Z6155 u110 110),Z2541,Z2541⟩,⟨Z3543,(R (R Z7133 u98 98) u110 110),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4886 u72 72) u106 106) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1403,(R Z5451 u120 120),Z1403,Z1403⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6414 u99 99),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3756,(R (R (R Z7316 u24 24) u88 88) u110 110),Z3756,Z3756⟩⟩,⟨⟨Z901,(R (R (R Z5009 u76 76) u96 96) u120 120),Z901,Z901⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5599 u96 96) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z3037 63),Z6710,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R (R Z4080 u76 76) u96 96),(R (R Z7555 u24 24) u88 88),(R (R Z4080 u76 76) u96 96),(R (R Z4080 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4520 u96 96) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1096,(R Z5197 u96 96),Z1096,Z1096⟩,⟨Z2300,(R Z5963 u68 68),Z2300,Z2300⟩,⟨Z3353,(R Z6993 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z455,(R (R Z4766 u72 72) u124 124),Z455,Z455⟩,⟨Z1304,(R Z5332 u103 103),Z1304,Z1304⟩,⟨(R u49 Z2597 49),Z6203,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3604,Z7201,Z3604,Z3604⟩⟩,⟨⟨Z693,(R (R Z4926 u76 76) u96 96),Z693,Z693⟩,⟨(R (R Z1444 u76 76) u124 124),(R (R Z5491 u106 106) u120 120),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6494 u94 94) u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3828,(R (R (R Z7407 u24 24) u88 88) u110 110),Z3828,Z3828⟩⟩,⟨⟨Z941,Z5059,Z941,Z941⟩,⟨(R Z1735 u36 36),(R (R Z5677 u102 102) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z3140 63),(R Z6763 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4148 u96 96),(R (R Z7633 u94 94) u98 98),(R Z4148 u96 96),(R Z4148 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4188,(R Z7646 u98 98),(R u1 Z5 1)⟩,⟨Z951,(R Z5066 u106 106),Z951,Z951⟩,⟨(R Z1788 u36 36),(R (R Z5691 u106 106) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z3162 127),(R Z6791 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4542 u96 96) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1121,Z5208,Z1121,Z1121⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5983 u68 68),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3375,(R Z7000 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z475,(R (R Z4777 u72 72) u106 106),Z475,Z475⟩,⟨Z1309,(R Z5338 u124 124),Z1309,Z1309⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6222 u116 116),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3617,(R (R (R Z7206 u24 24) u88 88) u99 99),Z3617,Z3617⟩⟩,⟨⟨Z702,(R Z4936 u76 76),Z702,Z702⟩,⟨Z1464,(R Z5498 u107 107),Z1464,Z1464⟩,⟨(R u49 Z2917 49),(R Z6527 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3842,(R (R Z7449 u98 98) u110 110),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4258,(R (R (R Z7727 u94 94) u110 110) u116 116),(R u65 Z28 65)⟩,⟨Z978,Z5101,Z978,Z978⟩,⟨Z1929,(R (R (R Z5736 u96 96) u106 106) u124 124),Z1929,Z1929⟩,⟨Z3199,(R (R Z6842 u68 68) u98 98),Z3199,Z3199⟩⟩,⟨⟨Z273,(R Z4620 u102 102),Z273,Z273⟩,⟨(R Z1176 u88 88),(R Z5240 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2370 u48 48),(R (R Z6046 u24 24) u88 88),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3439,Z7051,Z3439,Z3439⟩⟩,⟨⟨Z512,(R Z4808 u72 72),Z512,Z512⟩,⟨(R Z1340 u94 94),(R (R Z5383 u102 102) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2733 113),Z6342,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3677,(R (R Z7245 u94 94) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4960 u76 76) u107 107),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1503,(R (R Z5534 u96 96) u103 103),Z1503,Z1503⟩,⟨Z2965,(R Z6579 u99 99),Z2965,Z2965⟩,⟨Z3879,(R (R (R Z7509 u24 24) u88 88) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4342 u106 106),(R Z7813 u110 110),(R u1 Z45 1)⟩,⟨Z1026,(R Z5131 u106 106),Z1026,Z1026⟩,⟨Z2089,(R (R Z5806 u102 102) u107 107),Z2089,Z2089⟩,⟨(R u63 Z3238 63),Z6900,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4704 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1264,(R (R Z5277 u102 102) u103 103),Z1264,Z1264⟩,⟨(R u113 Z2529 113),(R (R Z6113 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3505,Z7095,Z3505,Z3505⟩⟩,⟨⟨Z618,(R (R (R Z4851 u72 72) u96 96) u103 103),Z618,Z618⟩,⟨Z1392,(R Z5424 u106 106),Z1392,Z1392⟩,⟨Z2773,(R (R (R Z6389 u24 24) u88 88) u116 116),Z2773,Z2773⟩,⟨Z3724,Z7292,Z3724,Z3724⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4989 u76 76) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1519,(R Z5565 u103 103),Z1519,Z1519⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6663 u116 116),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨(R (R Z4020 u72 72) u103 103),(R (R (R Z7529 u24 24) u88 88) u98 98),(R (R Z4020 u72 72) u103 103),(R (R Z4020 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨Z152,Z4466,Z152,Z152⟩,⟨Z1075,(R (R Z5165 u103 103) u106 106),Z1075,Z1075⟩,⟨Z2145,Z5887,Z2145,Z2145⟩,⟨(R u63 Z3271 63),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4744 u72 72) u76 76) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1293,(R Z5302 u107 107),Z1293,Z1293⟩,⟨(R u49 Z2546 49),Z6166,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3561,(R Z7159 u110 110),Z3561,Z3561⟩⟩,⟨⟨Z676,(R Z4907 u76 76),Z676,Z676⟩,⟨Z1408,(R (R Z5458 u96 96) u107 107),Z1408,Z1408⟩,⟨(R u63 Z2808 63),(R Z6438 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3774,Z7324,Z3774,Z3774⟩⟩,⟨⟨Z908,(R (R (R Z5023 u76 76) u102 102) u107 107),Z908,Z908⟩,⟨(R Z1630 u24 24),(R (R Z5623 u102 102) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z3082,(R Z6729 u68 68),Z3082,Z3082⟩,⟨(R (R Z4098 u76 76) u107 107),(R (R (R Z7564 u24 24) u88 88) u116 116),(R (R Z4098 u76 76) u107 107),(R (R Z4098 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4217 u102 102),Z7687,(R u1 Z12 1)⟩,⟨Z961,Z5074,Z961,Z961⟩,⟨Z1873,(R (R (R Z5719 u96 96) u102 102) u107 107),Z1873,Z1873⟩,⟨(R u127 Z3166 127),(R (R (R (R Z6796 u24 24) u68 68) u88 88) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4550 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5221,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2347 u111 111),(R (R Z5994 u68 68) u99 99),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3394,Z7015,Z3394,Z3394⟩⟩,⟨⟨Z482,(R Z4784 u72 72),Z482,Z482⟩,⟨Z1318,(R Z5350 u124 124),Z1318,Z1318⟩,⟨(R Z2670 u36 36),Z6230,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3632,(R (R (R Z7212 u24 24) u88 88) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R (R (R Z721 u80 80) u94 94) u110 110),(R (R Z4941 u76 76) u96 96),(R (R (R Z721 u80 80) u94 94) u110 110),(R (R (R Z721 u80 80) u94 94) u110 110)⟩,⟨Z1471,(R Z5507 u120 120),Z1471,Z1471⟩,⟨(R u49 Z2930 49),(R Z6538 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3858,(R (R Z7489 u24 24) u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4288 u106 106),(R (R Z7744 u98 98) u110 110),(R u65 Z32 65)⟩,⟨Z985,(R Z5106 u102 102),Z985,Z985⟩,⟨Z1933,(R Z5746 u96 96),Z1933,Z1933⟩,⟨Z3203,(R (R Z6859 u68 68) u110 110),Z3203,Z3203⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4644 u103 103) u124 124),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1181,(R Z5249 u102 102),Z1181,Z1181⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6063 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3460,(R Z7072 u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4815 u72 72) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1356,(R (R Z5388 u102 102) u124 124),Z1356,Z1356⟩,⟨(R u113 Z2744 113),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3686,(R (R Z7253 u98 98) u110 110),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z749 79),(R Z4965 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1507,(R (R Z5539 u96 96) u120 120),Z1507,Z1507⟩,⟨Z2976,(R (R Z6591 u99 99) u116 116),Z2976,Z2976⟩,⟨Z3883,(R (R (R (R Z7513 u24 24) u88 88) u94 94) u99 99),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4358 u120 120),(R Z7839 u110 110),(R (R Z87 u68 68) u98 98)⟩,⟨Z1046,(R (R Z5139 u96 96) u102 102),Z1046,Z1046⟩,⟨Z2107,(R (R Z5815 u102 102) u120 120),Z2107,Z2107⟩,⟨(R u63 Z3244 63),Z6909,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z354,(R (R Z4724 u120 120) u124 124),Z354,Z354⟩,⟨Z1274,(R (R Z5283 u102 102) u124 124),Z1274,Z1274⟩,⟨(R u113 Z2533 113),Z6119,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3522,Z7110,Z3522,Z3522⟩⟩,⟨⟨Z643,(R (R (R Z4857 u72 72) u96 96) u124 124),Z643,Z643⟩,⟨Z1396,(R Z5437 u107 107),Z1396,Z1396⟩,⟨Z2777,(R (R Z6394 u24 24) u88 88),Z2777,Z2777⟩,⟨Z3738,(R (R Z7307 u24 24) u88 88),Z3738,Z3738⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4995 u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1525,(R (R Z5574 u107 107) u120 120),Z1525,Z1525⟩,⟨(R Z3016 u106 106),(R Z6694 u110 110),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨(R (R Z4042 u72 72) u124 124),(R (R (R Z7537 u24 24) u88 88) u99 99),(R (R Z4042 u72 72) u124 124),(R (R Z4042 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4486 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1083,(R (R Z5176 u106 106) u124 124),Z1083,Z1083⟩,⟨Z2155,(R Z5919 u99 99),Z2155,Z2155⟩,⟨Z3320,(R Z6971 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4749 u72 72) u76 76) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1297,(R Z5316 u96 96),Z1297,Z1297⟩,⟨(R u49 Z2550 49),Z6182,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3578,(R (R Z7174 u24 24) u88 88),Z3578,Z3578⟩⟩,⟨⟨Z683,(R (R Z4914 u76 76) u106 106),Z683,Z683⟩,⟨Z1412,(R Z5463 u96 96),Z1412,Z1412⟩,⟨(R u63 Z2826 63),(R Z6455 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3800,Z7371,Z3800,Z3800⟩⟩,⟨⟨Z914,(R (R Z5028 u76 76) u102 102),Z914,Z914⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5660 u96 96) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z3095 u44 44),(R Z6748 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨(R Z4120 u76 76),Z7577,(R Z4120 u76 76),(R Z4120 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4226 u106 106),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u65 Z20 65)⟩,⟨Z965,(R Z5081 u106 106),Z965,Z965⟩,⟨Z1887,(R (R Z5724 u96 96) u102 102),Z1887,Z1887⟩,⟨Z3188,(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),Z3188,Z3188⟩⟩,⟨⟨Z249,(R (R Z4600 u102 102) u107 107),Z249,Z249⟩,⟨Z1141,(R Z5226 u102 102),Z1141,Z1141⟩,⟨Z2356,(R (R Z6015 u68 68) u110 110),Z2356,Z2356⟩,⟨Z3412,(R Z7034 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z491,(R (R Z4792 u72 72) u106 106),Z491,Z491⟩,⟨Z1328,(R Z5361 u124 124),Z1328,Z1328⟩,⟨(R u49 Z2705 49),Z6298,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3639,(R Z7216 u94 94),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4950 u76 76) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1493,(R Z5519 u124 124),Z1493,Z1493⟩,⟨(R u113 Z2946 113),(R (R Z6555 u98 98) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3864,(R (R (R Z7498 u24 24) u88 88) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4306 u124 124),(R (R Z7764 u98 98) u110 110),(R u1 Z37 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z5113 u124 124),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1943,(R (R (R Z5789 u102 102) u103 103) u106 106),Z1943,Z1943⟩,⟨(R (R (R Z3226 u94 94) u110 110) u128 128),(R Z6883 u68 68),(R (R (R Z3226 u94 94) u110 110) u128 128),(R (R (R Z3226 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4668 u106 106) u124 124),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1248,Z5257,Z1248,Z1248⟩,⟨(R u49 Z2514 49),(R Z6086 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,(R (R (R Z7085 u24 24) u88 88) u98 98),Z3467,Z3467⟩⟩,⟨⟨Z567,(R (R Z4823 u72 72) u120 120),Z567,Z567⟩,⟨Z1375,(R (R Z5400 u106 106) u120 120),Z1375,Z1375⟩,⟨Z2755,(R (R (R Z6363 u24 24) u88 88) u98 98),Z2755,Z2755⟩,⟨Z3701,(R Z7268 u110 110),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4972 u76 76) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1511,(R (R Z5552 u102 102) u106 106),Z1511,Z1511⟩,⟨Z2984,Z6607,Z2984,Z2984⟩,⟨(R (R Z3974 u72 72) u76 76),(R (R (R (R Z7519 u24 24) u88 88) u94 94) u116 116),(R (R Z3974 u72 72) u76 76),(R (R Z3974 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4387 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1053,(R (R Z5145 u96 96) u120 120),Z1053,Z1053⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R (R Z5820 u103 103) u106 106) u120 120),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 Z3256 127),(R Z6942 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4735 u72 72) u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1285,(R Z5291 u103 103),Z1285,Z1285⟩,⟨(R u113 Z2537 113),(R Z6134 u99 99),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3538,(R (R Z7124 u94 94) u110 110),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4874 u72 72) u102 102) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1400,(R Z5445 u102 102),Z1400,Z1400⟩,⟨Z2797,(R Z6406 u94 94),Z2797,Z2797⟩,⟨Z3745,(R (R (R Z7311 u24 24) u88 88) u99 99),Z3745,Z3745⟩⟩,⟨⟨Z887,(R (R (R Z5004 u76 76) u96 96) u103 103),Z887,Z887⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5586 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z3023 63),(R Z6702 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R Z4062 u76 76),(R (R Z7545 u24 24) u88 88),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4504 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1093,Z5194,Z1093,Z1093⟩,⟨(R Z2212 u44 44),(R Z5955 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3328,(R (R Z6988 u94 94) u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z449 65),(R Z4754 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1301,Z5328,Z1301,Z1301⟩,⟨(R u113 Z2576 113),(R Z6195 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3593,(R Z7185 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z690,(R Z4923 u76 76),Z690,Z690⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R Z5479 u102 102) u124 124),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6479 u110 110),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3823,(R (R (R Z7401 u24 24) u88 88) u98 98),Z3823,Z3823⟩⟩,⟨⟨Z934,(R (R Z5041 u76 76) u106 106),Z934,Z934⟩,⟨Z1730,(R (R Z5673 u102 102) u106 106),Z1730,Z1730⟩,⟨(R u63 Z3125 63),(R (R Z6754 u68 68) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z4134,(R Z7587 u94 94),Z4134,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4246 u124 124),(R Z7710 u94 94),(R u65 Z24 65)⟩,⟨Z970,(R Z5091 u96 96),Z970,Z970⟩,⟨(R (R Z1918 u102 102) u103 103),(R (R (R Z5730 u96 96) u103 103) u124 124),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z3195,(R (R Z6826 u68 68) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z267,(R (R Z4612 u102 102) u120 120),Z267,Z267⟩,⟨(R Z1153 u24 24),Z5234,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2366,(R Z6023 u68 68),Z2366,Z2366⟩,⟨Z3420,(R Z7043 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4802 u72 72) u96 96),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1335 u94 94),(R (R Z5370 u96 96) u120 120),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u49 Z2719 49),(R Z6314 u99 99),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3647,Z7236,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z733 15),(R Z4954 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1497 u94 94),(R Z5529 u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2955 113),(R Z6563 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3874,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4326 u96 96),(R Z7768 u98 98),(R u1 Z41 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5118 u102 102),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R Z2001 u40 40),(R (R (R Z5799 u102 102) u106 106) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3233 63),(R Z6891 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4688 u107 107) u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1257,(R Z5263 u96 96),Z1257,Z1257⟩,⟨(R u113 Z2525 113),Z6098,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3493,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4831 u72 72) u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1387,(R Z5410 u124 124),Z1387,Z1387⟩,⟨Z2764,(R (R Z6371 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3718,Z7282,Z3718,Z3718⟩⟩,⟨⟨(R u15 Z766 15),(R Z4978 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1515,(R Z5558 u102 102),Z1515,Z1515⟩,⟨Z2990,Z6626,Z2990,Z2990⟩,⟨(R Z4002 u72 72),(R (R (R Z7523 u24 24) u88 88) u98 98),(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4418,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1070,(R (R Z5159 u102 102) u107 107),Z1070,Z1070⟩,⟨Z2141,(R (R (R Z5850 u106 106) u120 120) u124 124),Z2141,Z2141⟩,⟨(R u63 Z3265 63),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4739 u72 72) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1289,(R (R Z5296 u106 106) u124 124),Z1289,Z1289⟩,⟨(R u49 Z2542 49),(R Z6158 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3553,(R (R Z7134 u98 98) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4888 u72 72) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1404,(R Z5452 u124 124),Z1404,Z1404⟩,⟨(R (R Z2803 u102 102) u120 120),Z6418,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3763,(R (R (R Z7317 u24 24) u88 88) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z902,(R (R (R Z5010 u76 76) u96 96) u124 124),Z902,Z902⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5601 u96 96) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z3057 127),(R Z6713 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R (R Z4086 u76 76) u102 102),(R (R Z7556 u24 24) u88 88),(R (R Z4086 u76 76) u102 102),(R (R Z4086 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4524 u96 96) u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1102 u24 24),(R Z5199 u102 102),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2312,(R Z5970 u68 68),Z2312,Z2312⟩,⟨Z3357,(R Z6995 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z459,(R Z4768 u72 72),Z459,Z459⟩,⟨Z1305,(R Z5333 u106 106),Z1305,Z1305⟩,⟨(R u49 Z2598 49),Z6210,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3613,(R (R Z7202 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z694,(R (R Z4928 u76 76) u102 102),Z694,Z694⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z5492 u106 106) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6495 u94 94) u98 98),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3829,(R (R (R Z7408 u24 24) u88 88) u116 116),Z3829,Z3829⟩⟩,⟨⟨Z943,Z5060,Z943,Z943⟩,⟨(R Z1736 u36 36),(R (R Z5678 u102 102) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z3151 127),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z4156 u102 102),(R Z7635 u94 94),(R Z4156 u102 102),(R Z4156 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4190,(R Z7651 u98 98),(R u1 Z6 1)⟩,⟨Z952,(R Z5067 u107 107),Z952,Z952⟩,⟨(R Z1789 u36 36),(R Z5692 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z3163 127),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4544 u96 96) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5211 u96 96),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z5986 u68 68) u94 94),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3378,Z7010,Z3378,Z3378⟩⟩,⟨⟨Z478,(R (R Z4781 u72 72) u120 120),Z478,Z478⟩,⟨Z1314,Z5339,Z1314,Z1314⟩,⟨Z2652,(R Z6223 u116 116),Z2652,Z2652⟩,⟨Z3618,(R (R Z7207 u24 24) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R Z4937 u76 76),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1465,(R Z5500 u120 120),Z1465,Z1465⟩,⟨(R u49 Z2920 49),(R Z6530 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3847,(R Z7451 u98 98),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4262,(R (R Z7728 u94 94) u110 110),(R u65 Z29 65)⟩,⟨Z979,Z5102,Z979,Z979⟩,⟨Z1930,(R (R Z5737 u96 96) u106 106),Z1930,Z1930⟩,⟨Z3200,(R (R (R Z6844 u68 68) u98 98) u110 110),Z3200,Z3200⟩⟩,⟨⟨Z281,(R (R Z4624 u103 103) u106 106),Z281,Z281⟩,⟨(R Z1177 u88 88),(R Z5245 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2371 u48 48),(R (R Z6047 u24 24) u88 88),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3445,Z7052,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4810 u72 72) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1341,(R (R Z5384 u102 102) u107 107),Z1341,Z1341⟩,⟨(R u113 Z2738 113),Z6346,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3680,(R Z7247 u94 94),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z741 15),(R Z4961 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1504,(R (R Z5535 u96 96) u106 106),Z1504,Z1504⟩,⟨Z2966,(R (R Z6586 u99 99) u110 110),Z2966,Z2966⟩,⟨Z3880,(R (R Z7510 u24 24) u88 88),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4344 u106 106),(R Z7814 u110 110),(R u65 Z66 65)⟩,⟨Z1027,(R Z5135 u120 120),Z1027,Z1027⟩,⟨Z2099,(R (R Z5808 u102 102) u120 120),Z2099,Z2099⟩,⟨(R u63 Z3239 63),(R (R Z6903 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4706,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1265,(R (R Z5278 u102 102) u106 106),Z1265,Z1265⟩,⟨(R u113 Z2530 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3506,Z7106,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4852 u72 72) u96 96) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1393,(R Z5429 u124 124),Z1393,Z1393⟩,⟨Z2774,(R (R (R Z6390 u24 24) u88 88) u116 116),Z2774,Z2774⟩,⟨Z3733,(R (R Z7293 u24 24) u88 88),Z3733,Z3733⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4990 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1520,(R Z5567 u106 106),Z1520,Z1520⟩,⟨(R Z3013 u124 124),Z6666,(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨(R (R Z4024 u72 72) u106 106),(R (R (R Z7530 u24 24) u88 88) u98 98),(R (R Z4024 u72 72) u106 106),(R (R Z4024 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨Z158,(R Z4470 u96 96),Z158,Z158⟩,⟨Z1076,(R (R Z5166 u103 103) u107 107),Z1076,Z1076⟩,⟨Z2146,Z5895,Z2146,Z2146⟩,⟨(R u63 Z3273 63),(R (R (R Z6956 u24 24) u88 88) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4745 u72 72) u76 76) u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1294,(R Z5305 u124 124),Z1294,Z1294⟩,⟨(R u49 Z2547 49),Z6174,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3566,(R Z7160 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z677,(R Z4908 u76 76),Z677,Z677⟩,⟨Z1409,(R Z5459 u96 96),Z1409,Z1409⟩,⟨(R u63 Z2811 63),Z6446,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3793,(R Z7340 u116 116),Z3793,Z3793⟩⟩,⟨⟨Z911,(R (R Z5024 u76 76) u102 102),Z911,Z911⟩,⟨(R Z1631 u24 24),(R (R Z5636 u106 106) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z3086,(R Z6731 u68 68),Z3086,Z3086⟩,⟨(R (R Z4100 u76 76) u107 107),(R (R (R Z7565 u24 24) u88 88) u116 116),(R (R Z4100 u76 76) u107 107),(R (R Z4100 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4219 u102 102),(R (R Z7689 u94 94) u98 98),(R u1 Z14 1)⟩,⟨Z962,Z5076,Z962,Z962⟩,⟨Z1874,(R (R Z5720 u96 96) u102 102),Z1874,Z1874⟩,⟨Z3177,(R (R (R (R Z6797 u24 24) u68 68) u88 88) u99 99),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4590 u102 102) u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1127 u94 94),Z5222,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2353,(R Z5998 u68 68),Z2353,Z2353⟩,⟨Z3395,(R Z7023 u110 110),Z3395,Z3395⟩⟩,⟨⟨Z483,(R Z4785 u72 72),Z483,Z483⟩,⟨Z1322,(R Z5352 u96 96),Z1322,Z1322⟩,⟨(R Z2671 u36 36),(R (R Z6238 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3633,(R (R Z7213 u24 24) u88 88),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z723 u80 80) u94 94) u110 110),(R (R Z4943 u76 76) u102 102),(R (R (R Z723 u80 80) u94 94) u110 110),(R (R (R Z723 u80 80) u94 94) u110 110)⟩,⟨Z1490,(R Z5508 u124 124),Z1490,Z1490⟩,⟨(R u49 Z2932 49),(R Z6539 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3860,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4290 u107 107),(R Z7746 u98 98),(R u65 Z34 65)⟩,⟨Z986,(R Z5108 u106 106),Z986,Z986⟩,⟨Z1934,(R (R (R Z5750 u96 96) u120 120) u124 124),Z1934,Z1934⟩,⟨Z3208,(R (R Z6870 u68 68) u110 110),Z3208,Z3208⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4652 u106 106) u107 107),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1235,(R Z5251 u106 106),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6066 u99 99),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3463,(R (R Z7082 u24 24) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4817 u72 72) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1364,(R Z5389 u102 102),Z1364,Z1364⟩,⟨(R u113 Z2745 113),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3688,(R (R Z7254 u98 98) u116 116),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z751 79),(R Z4966 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1508,(R (R Z5540 u96 96) u124 124),Z1508,Z1508⟩,⟨Z2977,(R Z6594 u99 99),Z2977,Z2977⟩,⟨Z3884,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z88,(R Z4362 u124 124),(R (R Z7850 u110 110) u116 116),Z88⟩,⟨Z1048,(R (R Z5140 u96 96) u103 103),Z1048,Z1048⟩,⟨Z2108,(R (R Z5816 u102 102) u124 124),Z2108,Z2108⟩,⟨(R u63 Z3247 63),(R Z6913 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z364,(R Z4732 u124 124),Z364,Z364⟩,⟨Z1277,(R Z5284 u102 102),Z1277,Z1277⟩,⟨(R u113 Z2534 113),Z6122,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3525,Z7112,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4858 u72 72) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1397,(R Z5440 u120 120),Z1397,Z1397⟩,⟨Z2778,(R (R Z6398 u24 24) u88 88),Z2778,Z2778⟩,⟨Z3739,(R (R Z7308 u24 24) u88 88),Z3739,Z3739⟩⟩,⟨⟨Z864,(R (R Z5000 u76 76) u124 124),Z864,Z864⟩,⟨Z1553,(R Z5579 u124 124),Z1553,Z1553⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6695 u110 110),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,⟨(R Z4054 u76 76),(R (R (R Z7542 u24 24) u88 88) u110 110),(R Z4054 u76 76),(R Z4054 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4488 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1084,(R Z5177 u106 106),Z1084,Z1084⟩,⟨Z2156,(R Z5939 u110 110),Z2156,Z2156⟩,⟨Z3321,(R Z6978 u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4750 u72 72) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1298,(R Z5318 u102 102),Z1298,Z1298⟩,⟨(R u49 Z2551 49),Z6186,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3579,Z7176,Z3579,Z3579⟩⟩,⟨⟨Z685,(R (R Z4918 u76 76) u120 120),Z685,Z685⟩,⟨Z1413,(R (R Z5474 u102 102) u106 106),Z1413,Z1413⟩,⟨Z2829,Z6462,Z2829,Z2829⟩,⟨Z3810,Z7375,Z3810,Z3810⟩⟩,⟨⟨Z915,(R (R (R Z5030 u76 76) u103 103) u107 107),Z915,Z915⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5661 u96 96) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z3096 u44 44),(R (R (R Z6750 u24 24) u68 68) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨Z4122,(R (R Z7578 u94 94) u98 98),Z4122,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4230 u107 107),(R (R Z7695 u94 94) u98 98),(R u65 Z21 65)⟩,⟨Z966,(R Z5082 u107 107),Z966,Z966⟩,⟨Z1892,(R (R (R Z5726 u96 96) u103 103) u107 107),Z1892,Z1892⟩,⟨Z3190,(R (R (R Z6804 u24 24) u68 68) u88 88),Z3190,Z3190⟩⟩,⟨⟨Z261,(R Z4602 u102 102),Z261,Z261⟩,⟨Z1142,(R Z5228 u106 106),Z1142,Z1142⟩,⟨Z2357,(R (R Z6018 u68 68) u116 116),Z2357,Z2357⟩,⟨Z3413,Z7038,Z3413,Z3413⟩⟩,⟨⟨Z502,(R (R Z4797 u72 72) u124 124),Z502,Z502⟩,⟨Z1329,Z5362,Z1329,Z1329⟩,⟨(R u49 Z2706 49),Z6302,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3641,Z7226,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z730 15),(R Z4951 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1494 u94 94),(R Z5521 u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2947 113),(R (R Z6558 u98 98) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3866,(R (R Z7499 u24 24) u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4310,(R (R Z7765 u98 98) u110 110),(R u1 Z38 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5114,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1944,(R (R (R Z5790 u102 102) u103 103) u107 107),Z1944,Z1944⟩,⟨(R (R (R Z3227 u94 94) u110 110) u128 128),Z6884,(R (R (R Z3227 u94 94) u110 110) u128 128),(R (R (R Z3227 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z300,(R Z4672 u106 106),Z300,Z300⟩,⟨Z1251,(R (R Z5259 u96 96) u102 102),Z1251,Z1251⟩,⟨(R u49 Z2515 49),(R Z6087 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,(R (R (R Z7086 u24 24) u88 88) u99 99),Z3488,Z3488⟩⟩,⟨⟨Z576,(R (R Z4824 u72 72) u124 124),Z576,Z576⟩,⟨Z1376,(R (R Z5401 u106 106) u124 124),Z1376,Z1376⟩,⟨Z2756,(R (R (R Z6366 u24 24) u88 88) u99 99),Z2756,Z2756⟩,⟨Z3703,Z7270,Z3703,Z3703⟩⟩,⟨⟨(R u15 Z761 15),(R Z4974 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1512,(R (R Z5553 u102 102) u107 107),Z1512,Z1512⟩,⟨Z2986,(R Z6615 u110 110),Z2986,Z2986⟩,⟨(R Z3982 u72 72),(R (R (R Z7520 u24 24) u88 88) u94 94),(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4396 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1057,(R (R Z5146 u96 96) u124 124),Z1057,Z1057⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z5822 u103 103) u106 106),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u127 Z3257 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4736 u72 72) u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1286,(R (R Z5292 u106 106) u107 107),Z1286,Z1286⟩,⟨(R u113 Z2538 113),(R Z6135 u99 99),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3539,(R Z7127 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4883 u72 72) u106 106) u107 107),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1401,(R Z5447 u106 106),Z1401,Z1401⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6410 u98 98),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3746,(R (R Z7312 u24 24) u88 88),Z3746,Z3746⟩⟩,⟨⟨Z888,(R (R (R Z5005 u76 76) u96 96) u106 106),Z888,Z888⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5589 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z3024 63),(R Z6703 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4074 u76 76),(R (R (R Z7553 u24 24) u88 88) u110 110),(R Z4074 u76 76),(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4506 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1094,Z5195,Z1094,Z1094⟩,⟨(R Z2214 u44 44),(R Z5959 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3351,(R Z6990 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4757 u72 72) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1302,(R Z5329 u96 96),Z1302,Z1302⟩,⟨Z2594,(R Z6198 u99 99),Z2594,Z2594⟩,⟨Z3595,(R (R Z7188 u24 24) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z691,(R Z4924 u76 76),Z691,Z691⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5480 u102 102),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2860,(R Z6482 u116 116),Z2860,Z2860⟩,⟨Z3826,(R (R (R Z7402 u24 24) u88 88) u99 99),Z3826,Z3826⟩⟩,⟨⟨Z935,(R (R (R Z5054 u76 76) u120 120) u124 124),Z935,Z935⟩,⟨(R Z1733 u36 36),(R (R Z5674 u102 102) u107 107),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u63 Z3127 63),(R (R Z6760 u68 68) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4138,(R (R Z7593 u98 98) u110 110),Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4249,(R (R Z7719 u94 94) u110 110),(R u65 Z25 65)⟩,⟨Z972,(R Z5096 u107 107),Z972,Z972⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5731 u96 96) u103 103),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z3196,(R (R (R Z6829 u68 68) u94 94) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z269,(R (R Z4614 u102 102) u124 124),Z269,Z269⟩,⟨(R Z1154 u24 24),Z5235,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2367,(R Z6026 u68 68),Z2367,Z2367⟩,⟨Z3432,Z7045,Z3432,Z3432⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4804 u72 72) u102 102),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1336 u94 94),(R (R Z5371 u96 96) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2727 113),Z6326,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3649,Z7237,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4955 u76 76) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1499,(R Z5530 u124 124),Z1499,Z1499⟩,⟨(R u113 Z2956 113),(R Z6566 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3875,(R (R Z7504 u24 24) u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4334 u102 102),(R (R Z7772 u99 99) u110 110),(R u1 Z42 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z5125 u124 124),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R Z2002 u40 40),(R (R (R Z5800 u102 102) u106 106) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3234 63),Z6893,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4690 u107 107),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1259,(R (R Z5265 u96 96) u120 120),Z1259,Z1259⟩,⟨(R u113 Z2526 113),Z6102,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3495,(R (R (R Z7092 u24 24) u88 88) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4840 u72 72) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1388,(R (R Z5415 u120 120) u124 124),Z1388,Z1388⟩,⟨Z2767,(R (R Z6378 u24 24) u88 88),Z2767,Z2767⟩,⟨Z3719,(R Z7288 u110 110),Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4979 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1516,(R (R Z5559 u103 103) u106 106),Z1516,Z1516⟩,⟨Z2991,(R Z6658 u110 110),Z2991,Z2991⟩,⟨(R (R Z4006 u72 72) u96 96),(R (R (R Z7525 u24 24) u88 88) u98 98),(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z4426 u96 96),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1071,(R (R Z5162 u102 102) u120 120),Z1071,Z1071⟩,⟨Z2142,(R (R Z5851 u106 106) u120 120),Z2142,Z2142⟩,⟨(R u63 Z3266 63),(R (R (R Z6950 u24 24) u88 88) u99 99),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4740 u72 72) u76 76) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1290,(R Z5297 u106 106),Z1290,Z1290⟩,⟨(R u49 Z2543 49),(R Z6159 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3557,(R Z7135 u98 98),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z660 79),(R Z4904 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1405,Z5453,Z1405,Z1405⟩,⟨(R Z2804 u102 102),Z6426,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3765,(R (R Z7318 u24 24) u88 88),Z3765,Z3765⟩⟩,⟨⟨Z903,(R (R Z5011 u76 76) u96 96),Z903,Z903⟩,⟨(R Z1627 u24 24),(R (R Z5606 u96 96) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z3062 127),(R Z6714 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R (R Z4088 u76 76) u102 102),(R (R (R (R Z7561 u24 24) u88 88) u110 110) u116 116),(R (R Z4088 u76 76) u102 102),(R (R Z4088 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨Z218,(R (R Z4528 u96 96) u106 106),Z218,Z218⟩,⟨Z1108,(R Z5201 u106 106),Z1108,Z1108⟩,⟨Z2314,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2314,Z2314⟩,⟨Z3359,(R (R Z6997 u98 98) u110 110),Z3359,Z3359⟩⟩,⟨⟨Z462,(R Z4770 u72 72),Z462,Z462⟩,⟨Z1306,(R Z5334 u107 107),Z1306,Z1306⟩,⟨(R u49 Z2610 49),Z6211,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3614,(R (R Z7203 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨Z695,(R (R Z4930 u76 76) u106 106),Z695,Z695⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5494 u107 107),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6498 u94 94) u99 99),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3830,(R (R Z7409 u24 24) u88 88),Z3830,Z3830⟩⟩,⟨⟨Z948,Z5061,Z948,Z948⟩,⟨Z1737,(R Z5679 u102 102),Z1737,Z1737⟩,⟨(R u127 Z3152 127),(R Z6767 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4164 u106 106),(R Z7637 u94 94),(R Z4164 u106 106),(R Z4164 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4206,(R Z7674 u110 110),(R u1 Z8 1)⟩,⟨Z953,(R Z5071 u124 124),Z953,Z953⟩,⟨Z1791,(R (R (R Z5717 u96 96) u102 102) u103 103),Z1791,Z1791⟩,⟨(R u127 Z3164 127),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4546 u96 96) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5213 u102 102),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z5990 u68 68) u98 98),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3380,(R Z7012 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z480,(R (R Z4782 u72 72) u124 124),Z480,Z480⟩,⟨Z1316,(R Z5341 u96 96),Z1316,Z1316⟩,⟨Z2658,Z6226,Z2658,Z2658⟩,⟨Z3619,(R (R Z7209 u24 24) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4938 u76 76),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1467,(R Z5501 u124 124),Z1467,Z1467⟩,⟨(R u49 Z2921 49),(R (R Z6534 u98 98) u99 99),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3848,Z7466,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4266,(R (R Z7729 u94 94) u110 110),(R u65 Z30 65)⟩,⟨Z980,Z5103,Z980,Z980⟩,⟨Z1931,(R (R Z5744 u96 96) u120 120),Z1931,Z1931⟩,⟨Z3201,(R (R Z6846 u68 68) u98 98),Z3201,Z3201⟩⟩,⟨⟨Z290,(R (R Z4628 u103 103) u107 107),Z290,Z290⟩,⟨(R Z1179 u88 88),Z5246,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2373,Z6050,Z2373,Z2373⟩,⟨Z3456,(R (R Z7054 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4811 u72 72) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1343,(R Z5385 u102 102),Z1343,Z1343⟩,⟨(R u113 Z2739 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3682,(R Z7249 u98 98),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4963 u76 76) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1505,(R (R Z5536 u96 96) u107 107),Z1505,Z1505⟩,⟨Z2968,(R (R Z6587 u99 99) u110 110),Z2968,Z2968⟩,⟨Z3881,(R (R Z7511 u24 24) u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4346 u107 107),(R (R Z7837 u110 110) u116 116),(R u65 Z67 65)⟩,⟨Z1044,(R Z5136 u124 124),Z1044,Z1044⟩,⟨Z2104,(R (R Z5809 u102 102) u124 124),Z2104,Z2104⟩,⟨(R u63 Z3241 63),(R Z6906 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4708,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1267,(R (R Z5279 u102 102) u107 107),Z1267,Z1267⟩,⟨(R u113 Z2531 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,(R Z7107 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4854 u72 72) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1394,Z5430,Z1394,Z1394⟩,⟨Z2775,(R (R (R Z6391 u24 24) u88 88) u116 116),Z2775,Z2775⟩,⟨Z3735,(R Z7296 u94 94),Z3735,Z3735⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4991 u76 76) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1521,(R (R Z5569 u106 106) u120 120),Z1521,Z1521⟩,⟨(R (R Z3014 u106 106) u124 124),Z6670,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,⟨(R Z4032 u72 72),(R (R (R Z7533 u24 24) u88 88) u99 99),(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4478 u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1081,(R (R Z5172 u106 106) u107 107),Z1081,Z1081⟩,⟨Z2153,(R (R Z5899 u24 24) u88 88),Z2153,Z2153⟩,⟨Z3317,(R (R Z6957 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4746 u72 72) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1295,(R (R Z5310 u120 120) u124 124),Z1295,Z1295⟩,⟨(R u49 Z2548 49),(R (R Z6177 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3572,(R (R Z7167 u110 110) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z679,(R (R Z4910 u76 76) u96 96),Z679,Z679⟩,⟨Z1410,(R (R Z5461 u96 96) u120 120),Z1410,Z1410⟩,⟨(R u63 Z2814 63),(R Z6450 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3794,(R (R Z7343 u94 94) u98 98),Z3794,Z3794⟩⟩,⟨⟨Z912,(R (R (R Z5026 u76 76) u102 102) u120 120),Z912,Z912⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5654 u96 96) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z3092 u44 44),(R (R (R Z6734 u24 24) u68 68) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4104 u76 76),(R (R Z7566 u24 24) u88 88),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4222 u103 103),(R (R Z7691 u94 94) u98 98),(R u1 Z18 1)⟩,⟨Z963,(R Z5077 u96 96),Z963,Z963⟩,⟨Z1875,(R (R (R Z5722 u96 96) u102 102) u120 120),Z1875,Z1875⟩,⟨Z3182,(R (R (R Z6800 u24 24) u68 68) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4592 u102 102) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5223,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2354,(R Z6007 u68 68),Z2354,Z2354⟩,⟨Z3397,Z7026,Z3397,Z3397⟩⟩,⟨⟨Z484,(R (R Z4788 u72 72) u96 96),Z484,Z484⟩,⟨Z1323,(R Z5354 u102 102),Z1323,Z1323⟩,⟨Z2700,(R Z6255 u98 98),Z2700,Z2700⟩,⟨Z3635,(R (R Z7214 u24 24) u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4945 u76 76) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1491,Z5509,Z1491,Z1491⟩,⟨(R u113 Z2940 113),(R Z6546 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3861,(R (R (R Z7491 u24 24) u88 88) u98 98),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z35,Z4294,(R (R Z7756 u98 98) u116 116),Z35⟩,⟨Z990,(R Z5109 u107 107),Z990,Z990⟩,⟨Z1941,(R (R Z5751 u96 96) u120 120),Z1941,Z1941⟩,⟨(R (R Z3224 u110 110) u128 128),(R Z6873 u68 68),(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4656 u106 106),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1239,Z5253,Z1239,Z1239⟩,⟨(R u49 Z2510 49),Z6070,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3464,(R (R Z7083 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4819 u72 72) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1366,(R (R Z5390 u103 103) u106 106),Z1366,Z1366⟩,⟨Z2750,(R (R (R Z6361 u24 24) u88 88) u98 98),Z2750,Z2750⟩,⟨Z3697,(R Z7255 u98 98),Z3697,Z3697⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R Z4968 u76 76) u96 96),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1509,(R Z5541 u96 96),Z1509,Z1509⟩,⟨Z2978,(R Z6595 u99 99),Z2978,Z2978⟩,⟨Z3885,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4366,(R Z7851 u110 110),(R u1 Z89 1)⟩,⟨Z1051,(R (R Z5141 u96 96) u106 106),Z1051,Z1051⟩,⟨Z2109,(R (R (R Z5817 u103 103) u106 106) u107 107),Z2109,Z2109⟩,⟨(R u127 Z3253 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4733 u72 72) u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1282,(R (R Z5285 u103 103) u106 106),Z1282,Z1282⟩,⟨(R u113 Z2535 113),Z6123,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3531,(R Z7114 u110 110),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4869 u72 72) u102 102) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1398,(R Z5441 u124 124),Z1398,Z1398⟩,⟨Z2779,(R (R Z6399 u24 24) u88 88),Z2779,Z2779⟩,⟨Z3741,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3741,Z3741⟩⟩,⟨⟨Z885,(R Z5001 u76 76),Z885,Z885⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5584 u120 120) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z3018,(R Z6697 u110 110),Z3018,Z3018⟩,⟨(R Z4058 u76 76),(R (R (R Z7543 u24 24) u88 88) u116 116),(R Z4058 u76 76),(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4490 u107 107),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1085,(R Z5192 u124 124),Z1085,Z1085⟩,⟨(R Z2159 u44 44),(R Z5943 u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3324,(R (R Z6982 u94 94) u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z446 65),(R Z4751 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1299,(R Z5325 u124 124),Z1299,Z1299⟩,⟨(R u113 Z2572 113),(R Z6190 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3589,(R Z7177 u94 94),Z3589,Z3589⟩⟩,⟨⟨Z688,(R (R Z4919 u76 76) u124 124),Z688,Z688⟩,⟨Z1414,(R (R Z5475 u102 102) u107 107),Z1414,Z1414⟩,⟨(R u127 Z2847 127),Z6470,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3813,(R (R Z7399 u24 24) u88 88),Z3813,Z3813⟩⟩,⟨⟨Z917,(R (R (R Z5039 u76 76) u106 106) u120 120),Z917,Z917⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5662 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z3097 u44 44),(R Z6752 u68 68),(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨Z4126,(R (R Z7584 u94 94) u110 110),Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4234,(R (R Z7696 u94 94) u98 98),(R u65 Z22 65)⟩,⟨Z967,(R Z5086 u124 124),Z967,Z967⟩,⟨Z1893,(R (R Z5727 u96 96) u103 103),Z1893,Z1893⟩,⟨Z3192,(R (R (R Z6805 u24 24) u68 68) u88 88),Z3192,Z3192⟩⟩,⟨⟨Z262,(R Z4604 u102 102),Z262,Z262⟩,⟨Z1148,(R Z5232 u120 120),Z1148,Z1148⟩,⟨Z2358,(R (R Z6019 u68 68) u116 116),Z2358,Z2358⟩,⟨Z3417,(R (R Z7039 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R Z506 u76 76),(R Z4800 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1330,(R (R Z5364 u96 96) u102 102),Z1330,Z1330⟩,⟨(R u49 Z2707 49),(R Z6306 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3642,(R Z7227 u94 94),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z731 15),(R Z4952 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1495 u94 94),(R Z5523 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2952 113),(R (R Z6559 u98 98) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3868,(R (R Z7500 u24 24) u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4314,(R (R Z7766 u98 98) u116 116),(R u1 Z39 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z5115,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R Z1950 u40 40),(R (R (R Z5796 u102 102) u106 106) u107 107),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u128 128),(R (R Z6887 u24 24) u88 88),(R (R (R Z3229 u94 94) u110 110) u128 128),(R (R (R Z3229 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4676 u107 107),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1254,(R (R Z5260 u96 96) u103 103),Z1254,Z1254⟩,⟨(R u49 Z2518 49),Z6094,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,(R (R Z7087 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z579,(R Z4825 u72 72),Z579,Z579⟩,⟨Z1381,(R Z5402 u106 106),Z1381,Z1381⟩,⟨Z2757,(R (R (R Z6367 u24 24) u88 88) u99 99),Z2757,Z2757⟩,⟨Z3708,Z7271,Z3708,Z3708⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4976 u76 76) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1513,(R (R Z5556 u102 102) u120 120),Z1513,Z1513⟩,⟨Z2987,Z6622,Z2987,Z2987⟩,⟨(R Z3986 u72 72),(R (R (R Z7521 u24 24) u88 88) u94 94),(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4414 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1058,(R Z5147 u96 96),Z1058,Z1058⟩,⟨(R Z2134 u106 106),(R (R Z5827 u103 103) u107 107),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3261 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z406,(R (R Z4737 u72 72) u76 76),Z406,Z406⟩,⟨Z1287,(R Z5293 u106 106),Z1287,Z1287⟩,⟨(R u113 Z2540 113),Z6138,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3542,(R Z7129 u98 98),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4884 u72 72) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1402,(R Z5448 u107 107),Z1402,Z1402⟩,⟨(R Z2801 u120 120),(R Z6411 u98 98),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3749,(R (R Z7314 u24 24) u88 88),Z3749,Z3749⟩⟩,⟨⟨Z889,(R (R Z5007 u76 76) u96 96),Z889,Z889⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5591 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z3025 63),(R Z6706 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R (R Z4078 u76 76) u96 96),(R (R (R Z7554 u24 24) u88 88) u116 116),(R (R Z4078 u76 76) u96 96),(R (R Z4078 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4512,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1095,Z5196,Z1095,Z1095⟩,⟨Z2295,(R Z5962 u68 68),Z2295,Z2295⟩,⟨Z3352,(R Z6991 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4761 u72 72) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1303,(R Z5331 u102 102),Z1303,Z1303⟩,⟨(R u49 Z2595 49),Z6202,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3602,(R Z7198 u110 110),Z3602,Z3602⟩⟩,⟨⟨Z692,(R Z4925 u76 76),Z692,Z692⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z5481 u103 103) u106 106),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2870,Z6490,Z2870,Z2870⟩,⟨Z3827,(R (R Z7403 u24 24) u88 88),Z3827,Z3827⟩⟩,⟨⟨Z940,(R (R Z5056 u76 76) u124 124),Z940,Z940⟩,⟨(R Z1734 u36 36),(R Z5675 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z3128 63),(R (R Z6761 u68 68) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4146 u96 96),(R Z7628 u110 110),(R Z4146 u96 96),(R Z4146 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4250,(R (R Z7720 u94 94) u116 116),(R u65 Z26 65)⟩,⟨Z973,(R Z5099 u120 120),Z973,Z973⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5733 u96 96) u106 106),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z3197,(R (R (R Z6835 u68 68) u94 94) u110 110),Z3197,Z3197⟩⟩,⟨⟨Z271,(R (R Z4616 u102 102) u124 124),Z271,Z271⟩,⟨Z1167,(R Z5236 u96 96),Z1167,Z1167⟩,⟨Z2368,Z6030,Z2368,Z2368⟩,⟨Z3434,Z7047,Z3434,Z3434⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4806 u72 72) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1337 u94 94),(R Z5372 u96 96),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2731 113),(R Z6334 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3651,(R (R Z7238 u94 94) u98 98),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4957 u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1501,Z5531,Z1501,Z1501⟩,⟨(R u113 Z2958 113),(R Z6570 u99 99),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3876,(R (R Z7506 u24 24) u88 88),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4335 u102 102),(R (R Z7793 u99 99) u110 110),(R u1 Z43 1)⟩,⟨Z1023,(R Z5127 u96 96),Z1023,Z1023⟩,⟨Z2083,(R (R Z5801 u102 102) u106 106),Z2083,Z2083⟩,⟨(R u63 Z3235 63),Z6895,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4692 u107 107),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1260,(R (R Z5266 u96 96) u124 124),Z1260,Z1260⟩,⟨(R u113 Z2527 113),Z6110,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3496,(R (R Z7093 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4842 u72 72) u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1389,(R Z5417 u124 124),Z1389,Z1389⟩,⟨Z2768,(R (R Z6379 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3721,(R Z7289 u110 110),Z3721,Z3721⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4980 u76 76) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1517,(R (R Z5563 u103 103) u120 120),Z1517,Z1517⟩,⟨Z2998,(R Z6659 u110 110),Z2998,Z2998⟩,⟨(R (R Z4008 u72 72) u96 96),(R (R (R (R Z7527 u24 24) u88 88) u98 98) u110 110),(R (R Z4008 u72 72) u96 96),(R (R Z4008 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨Z146,(R Z4434 u102 102),Z146,Z146⟩,⟨Z1072,(R (R Z5163 u102 102) u124 124),Z1072,Z1072⟩,⟨Z2143,(R (R Z5852 u106 106) u124 124),Z2143,Z2143⟩,⟨(R u63 Z3268 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4742 u72 72) u76 76) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1291,(R (R Z5300 u107 107) u120 120),Z1291,Z1291⟩,⟨(R u49 Z2544 49),Z6162,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3559,(R Z7148 u110 110),Z3559,Z3559⟩⟩,⟨⟨Z669,(R Z4905 u76 76),Z669,Z669⟩,⟨Z1406,(R (R Z5455 u96 96) u102 102),Z1406,Z1406⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6434 u110 110),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3767,(R (R Z7319 u24 24) u88 88),Z3767,Z3767⟩⟩,⟨⟨Z905,(R (R (R Z5021 u76 76) u102 102) u103 103),Z905,Z905⟩,⟨(R Z1628 u24 24),(R Z5607 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R (R Z6717 u24 24) u68 68) u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,⟨(R (R Z4092 u76 76) u103 103),(R (R (R Z7562 u24 24) u88 88) u110 110),(R (R Z4092 u76 76) u103 103),(R (R Z4092 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4534 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1109,(R Z5202 u107 107),Z1109,Z1109⟩,⟨Z2318,(R Z5978 u68 68),Z2318,Z2318⟩,⟨Z3366,(R (R Z6998 u98 98) u116 116),Z3366,Z3366⟩⟩,⟨⟨Z471,(R (R Z4773 u72 72) u96 96),Z471,Z471⟩,⟨Z1307,Z5335,Z1307,Z1307⟩,⟨(R u113 Z2633 113),(R Z6218 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,(R (R (R Z7204 u24 24) u88 88) u94 94),Z3615,Z3615⟩⟩,⟨⟨Z696,(R (R Z4934 u76 76) u120 120),Z696,Z696⟩,⟨Z1447,(R (R Z5496 u107 107) u120 120),Z1447,Z1447⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6519 u94 94) u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3831,(R (R Z7410 u24 24) u88 88),Z3831,Z3831⟩⟩,⟨⟨Z949,(R Z5062 u96 96),Z949,Z949⟩,⟨(R Z1786 u36 36),(R (R Z5687 u106 106) u107 107),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z3153 127),(R (R Z6776 u68 68) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4172,(R (R Z7639 u94 94) u110 110),Z4172,Z4172⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25244 ok25244)
