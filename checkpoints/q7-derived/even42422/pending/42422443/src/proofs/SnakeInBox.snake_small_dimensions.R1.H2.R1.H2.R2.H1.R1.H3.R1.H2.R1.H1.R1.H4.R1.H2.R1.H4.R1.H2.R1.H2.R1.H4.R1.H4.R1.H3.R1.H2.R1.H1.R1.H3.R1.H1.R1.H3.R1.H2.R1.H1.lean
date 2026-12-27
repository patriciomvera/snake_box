import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s37414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 891820483057057840) (lf 57349)) (node (lf 1319063) (lf 113260167282716) (lf 1319063) (lf 1319063)) (node (lf 1441222253261226016) (lf 8855446081551400173658) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 15638257831) (lf 134153237332076) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3162439) (lf 1044936275868319800) (lf 1138699)) (node (lf 31339370061833) (lf 8855392010868080934952) (lf 31339370061833) (lf 31339370061833)) (node (lf 132506252353681) (lf 1004393986301149204) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040943823) (lf 8560235080896750436360) (lf 16040943823) (lf 16040943823))) (node (node (lf 114908697059469) (lf 3391869) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288719405) (lf 136351119769646) (lf 3288719405) (lf 3288719405)) (node (lf 12618104422856248672326) (lf 105014769844266) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147479) (lf 882786895388868628) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220745) (lf 116557896908816) (lf 1220745) (lf 1220745)) (node (lf 1515577) (lf 1736788) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520916) (lf 122607895412792) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067245789) (lf 7231970444888118886438) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 990907372917112880) (lf 1409359877)) (node (lf 270365) (lf 9298122869240100470812) (lf 270365) (lf 270365)) (node (lf 127008023109831) (lf 860285394489851912) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860028456) (lf 9002677715489687502856) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 15944059559947) (lf 3277139) (lf 9002956967253887303740) (lf 15944059559947)) (node (lf 32438747504683) (lf 9297942734051098345516) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953392339) (lf 1004423673115541524) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192074449) (lf 6789167508031340363788) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570224147) (lf 9297861653864642740240) (lf 5570224147) (lf 5570224147)) (node (lf 62125695639569) (lf 8265105211006091182126) (lf 62125695639569) (lf 62125695639569)) (node (lf 1843413) (lf 114362027737136) (lf 1843413) (lf 1843413)) (node (lf 66528306077753) (lf 7231970434992514236436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111123) (lf 8855391997673941401616) (lf 14698111123) (lf 14698111123)) (node (lf 11585104750433446281242) (lf 131955757547606) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 70925010313297) (lf 1099000917242314812) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105595) (lf 828755793683021866) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1006706695) (lf 3408175) (lf 9002893911361545863218) (lf 1006706695)) (node (lf 15302230184) (lf 95668786282536) (lf 15302230184) (lf 15302230184)) (node (lf 129206509461643) (lf 105012488142856) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255283307) (lf 8560054936911655288840) (lf 8255283307) (lf 8255283307))) (node (node (lf 6346382602072256233604) (lf 3539297) (lf 1098987168515063878) (lf 6346382602072256233604)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 64327135158341) (lf 1004406082137194534) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 7453313345080875483148) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312403) (lf 8855211853688846254096) (lf 10537312403) (lf 10537312403)) (node (lf 133053390700723) (lf 116560447045686) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510733373595) (lf 846774592856358962) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018089) (lf 8117513229723985657876) (lf 17249018089) (lf 17249018089))) (node (node (lf 85837127663781805736280084) (lf 6715371533333206204444) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 131955623329876) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1004417079401119814) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 8117414162626811232298) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3440955) (lf 7748515317645549535288) (lf 1122313)) (node (lf 100616656707719) (lf 131952670539816) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813078204559) (lf 1004406080392364044) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429734148749317144620) (lf 7674674271766769500168) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13892706443) (lf 3285391) (lf 13892706443) (lf 13892706443)) (node (lf 1433647) (lf 7896026214343152943150) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 105014769352746) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676557187077582389332) (lf 9003001976861882023948) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1499287) (lf 7600878292670588829712) (lf 1499287) (lf 1499287)) (node (lf 1387172460663029780) (lf 1523770) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 68725718605853) (lf 860290895269298232) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 891803990382477350) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386137229) (lf 9150368772665060474908) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399599773) (lf 138554572243056) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852564549) (lf 1004423677142073424) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 909828284765110320) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 155655) (lf 3326221) (lf 1044942872669356080) (lf 155655)) (node (lf 1269911) (lf 123155772080156) (lf 1269911) (lf 1269911)) (node (lf 178127595151364) (lf 9298276029010826690656) (lf 178127595151364) (lf 178127595151364)) (node (lf 16577781927) (lf 6789032397843495747592) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033517067) (lf 3162443) (lf 8117450201319434911804) (lf 5033517067)) (node (lf 12416524455) (lf 9150593959243499175976) (lf 12416524455) (lf 12416524455)) (node (lf 1080987069898670224) (lf 122605479002132) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040714415) (lf 1044909887589253128) (lf 16040714415) (lf 16040714415))) (node (node (lf 114909770817677) (lf 3408255) (lf 114909770817677) (lf 114909770817677)) (node (lf 26941189333009) (lf 117659421818926) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650899) (lf 105015306240048) (lf 16577650899) (lf 16577650899)) (node (lf 16712130791) (lf 990873288056373268) (lf 16712130791) (lf 16712130791))) (node (node (lf 1515681) (lf 138548129792016) (lf 1515681) (lf 1515681)) (node (lf 3825655849) (lf 1966192) (lf 3825655849) (lf 3825655849)) (node (lf 1135028616763703452) (lf 1004410481660166204) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224719037) (lf 846767996659007526) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 120953527566384) (lf 4630683653)) (node (lf 794657) (lf 9298239962830412316700) (lf 794657) (lf 794657)) (node (lf 117661570228358) (lf 860290892048072712) (lf 117661570228358) (lf 117661570228358)) (node (lf 136905372803301) (lf 6789149491433807593480) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887580933094851559428) (lf 3490135) (lf 9003056046445689634876) (lf 9887580933094851559428)) (node (lf 102816082665643) (lf 8855256905078282829868) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953375891) (lf 122605479493652) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507124957392) (lf 801717702841729036) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10403094675) (lf 92368640737296) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 8855419035764380090414) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 120959097602096) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 9002857866071852417044) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8043618171440365453450) (lf 9150548910053085855760) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393267) (lf 138553498501216) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695200) (lf 1004413780731969604) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 990885382684278826) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4764917767) (lf 3244337) (lf 9003056040948131495986) (lf 4764917767)) (node (lf 1368103) (lf 9150368779262130241576) (lf 1368103) (lf 1368103)) (node (lf 128657491845258) (lf 860268902083624972) (lf 128657491845258) (lf 128657491845258)) (node (lf 8255266891) (lf 882780298319101960) (lf 8255266891) (lf 8255266891))) (node (node (lf 774704907278172292) (lf 3309923) (lf 9003002014245277368400) (lf 774704907278172292)) (node (lf 33538124898317) (lf 136350985551916) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995510293) (lf 909832139229970470) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315731) (lf 7231970430594467725324) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295474325) (lf 6862972500923845558288) (lf 14295474325) (lf 14295474325)) (node (lf 4094107699) (lf 113261912113206) (lf 4094107699) (lf 4094107699)) (node (lf 138003407790235) (lf 891817741525762098) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056315) (lf 9003001981259928535060) (lf 2056315) (lf 2056315))) (node (node (lf 86322065875085) (lf 7600815248872875294748) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107771) (lf 123159664394326) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 1044957722384859206) (lf 1925349) (lf 1925349)) (node (lf 1056893) (lf 9002920928561263624234) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9740061023700435124228) (lf 3408193) (lf 9002893914660080746552) (lf 9740061023700435124228)) (node (lf 819750800968704134) (lf 116559507521576) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8781650092566125297806) (lf 1004411577950584844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 9002839845076273135624) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11142049619144025096206) (lf 9297978763947629002798) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 14832803989) (lf 860288695306485802) (lf 14832803989) (lf 14832803989)) (node (lf 139104933028069) (lf 747678905225494548) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 9150404794865009737744) (lf 12282159239) (lf 12282159239)) (node (lf 11437512781245968695318) (lf 119859250413626) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725718556701) (lf 891817741928415288) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 1044926379994775590) (lf 2072701) (lf 2072701))) (node (node (lf 6936696433977169445004) (lf 8264961085922410414108) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916332482716) (lf 8265105228598277226574) (lf 103916332482716) (lf 103916332482716)) (node (lf 16443547845) (lf 1044957723190165586) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 1044936275599491120) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 1098987168514752560) (lf 1138821)) (node (lf 1237135) (lf 7896134290838605381660) (lf 1237135) (lf 1237135)) (node (lf 14228693124) (lf 1004379691844468744) (lf 14228693124) (lf 14228693124)) (node (lf 66528037642343) (lf 9002641686692668473352) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3293515) (lf 7674737350748855124028) (lf 13624254603)) (node (lf 128105521160359) (lf 6715398563727063498796) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033618231379) (lf 860290892853379092) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084186217) (lf 6936642381429482881036) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 936828446616682632) (lf 3539327) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 62125695688721) (lf 136351119769646) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798001593970114710) (lf 105015977410608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 7674647256766074994708) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 123154966773776) (lf 3959660571) (lf 3959660571)) (node (lf 8120639529) (lf 117661569302606) (lf 8120639529) (lf 8120639529)) (node (lf 778331) (lf 1004418178241675324) (lf 778331) (lf 778331)) (node (lf 1153060609606975676) (lf 8560199068592405823526) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 134148204101680) (lf 13221568645)) (node (lf 1319057) (lf 94569274638376) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 891817738707189768) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 7748380183268449107976) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887652997286160605188) (lf 3277149) (lf 8117513256112264724548) (lf 9887652997286160605188)) (node (lf 129205167038635) (lf 7822257251347178405932) (lf 129205167038635) (lf 129205167038635)) (node (lf 981902380739747986) (lf 1004396186532397094) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1990771) (lf 936825693676109836) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 8264898028930557345808) (lf 14161207443) (lf 14161207443)) (node (lf 63225878470707) (lf 9298167915131978907694) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626206978123) (lf 127558314950704) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130793) (lf 9002893894868871446548) (lf 16712130793) (lf 16712130793))) (node (node (lf 18143888187405) (lf 9150566924451595370512) (lf 18143888187405) (lf 18143888187405)) (node (lf 138001260109995) (lf 116562057658446) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821469) (lf 1004423676336767044) (lf 17248821469) (lf 17248821469)) (node (lf 2056383) (lf 9002812842170206535722) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208302727) (lf 3522869) (lf 7453331383668640809016) (lf 11208302727)) (node (lf 10846928735012546469894) (lf 8855256902879259574312) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 100949364644900102929465358) (lf 860280996711710732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 1044909887320358920) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3228009) (lf 9003002015344788996178) (lf 5301739535)) (node (lf 59927477755949) (lf 9298113870836938735660) (lf 59927477755949) (lf 59927477755949)) (node (lf 14832804051) (lf 990896932522786854) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 846753703007846412) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 7895990169053459496976) (lf 1237015) (lf 1237015)) (node (lf 7852236851) (lf 131953610063926) (lf 7852236851) (lf 7852236851)) (node (lf 9224371956933029609626) (lf 1004418177570586674) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255266875) (lf 765703199339659302) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506572230797) (lf 9297915703657241051164) (lf 121506572230797) (lf 121506572230797)) (node (lf 499757) (lf 123159932829786) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 1004417079669555274) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 882803388063301680) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9731907719) (lf 3522881) (lf 936849884811231288) (lf 9731907719)) (node (lf 1035927981531652230) (lf 136350717116456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192783) (lf 1004423672578670604) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 8560136001704948105224) (lf 7584210991) (lf 7584210991))) (node (node (lf 26939175837705) (lf 3375481) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384971431) (lf 8264979110216524578862) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206597) (lf 882810541734133802) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 8560036929110215540756) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416376981) (lf 7600896307069098344464) (lf 12416376981) (lf 12416376981)) (node (lf 135802102669491) (lf 138550948364346) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 936853738202202168) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889492573) (lf 9002812839971183280166) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8117414155484147122316) (lf 8855274910680699322396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138551150084252) (lf 8265123246295321624660) (lf 138551150084252) (lf 138551150084252)) (node (lf 7449944167) (lf 1044957723861254236) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 891816085010481200) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 990906273405468720) (lf 1204363)) (node (lf 1826959) (lf 8265096193911231774748) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 1004393985495842824) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 6936642379230459625480) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624369291) (lf 3539279) (lf 8117504244514963456060) (lf 13624369291)) (node (lf 15637749897) (lf 7822203208151649861676) (lf 15637749897) (lf 15637749897)) (node (lf 50033618214931) (lf 1004411578487455764) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129722499121) (lf 6936723446222775697420) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1204243) (lf 85771570872336) (lf 1204243) (lf 1204243)) (node (lf 7583703085) (lf 8265096203806836424750) (lf 7583703085) (lf 7583703085)) (node (lf 16711950551) (lf 108864469516336) (lf 16711950551) (lf 16711950551)) (node (lf 9150697582724241866934) (lf 7674674278363839266836) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361547) (lf 7896134284241535614992) (lf 10537361547) (lf 10537361547)) (node (lf 16711622825) (lf 123159530176596) (lf 16711622825) (lf 16711622825)) (node (lf 1827035) (lf 1044957721713770556) (lf 1827035) (lf 1827035)) (node (lf 1153060609204125884) (lf 8560280133385698639910) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1220741) (lf 3244331) (lf 9002839868166017318962) (lf 1220741)) (node (lf 15369347241) (lf 9150359772062875484200) (lf 15369347241) (lf 15369347241)) (node (lf 1486246156383641610) (lf 1004418174752014344) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1117024664621465768) (lf 9002758780282980319240) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 86321394720901) (lf 3440993) (lf 9003002007648207601732) (lf 86321394720901)) (node (lf 1053944579064430763) (lf 123156845821996) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1744981) (lf 1004400584578973734) (lf 1744981) (lf 1744981)) (node (lf 8255332435) (lf 1098955282677366796) (lf 8255332435) (lf 8255332435))) (node (node (lf 7748434236364146507923) (lf 6715389541134645952528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 102266795671606) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 134155384815664) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018101) (lf 8117504222524730900500) (lf 17249018101) (lf 17249018101))) (node (node (lf 51129237020685) (lf 9298167898639304491024) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 138552290541646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9445746397716005126304) (lf 122608700719172) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1958111) (lf 8560118005998136262698) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 8560136028093227171896) (lf 11208417415)) (node (lf 10847144912193109417990) (lf 1376296) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 131405666967755) (lf 860285394758287372) (lf 131405666967755) (lf 131405666967755)) (node (lf 68726792478765) (lf 9002812823478508863496) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956871) (lf 3195245) (lf 9731956871) (lf 9731956871)) (node (lf 11611234445) (lf 9298276000423524368428) (lf 11611234445) (lf 11611234445)) (node (lf 121510330785989) (lf 105014501408806) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 9002893890470824935436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838921751) (lf 9150368766067990708240) (lf 5838921751) (lf 5838921751)) (node (lf 7852204053) (lf 9150566945342316298294) (lf 7852204053) (lf 7852204053)) (node (lf 68725987057755) (lf 1044957721042681906) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 801731996492890150) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 6715398554930970476572) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389107757) (lf 131956428636256) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 1044957722653294666) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 1098976173398310960) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 92918464454789) (lf 3227973) (lf 9002956965054864048184) (lf 92918464454789)) (node (lf 57727649128487) (lf 8855364989270316662824) (lf 57727649128487) (lf 57727649128487)) (node (lf 1513271053890756624) (lf 122604942622732) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194347) (lf 8117450172732132589576) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907356971112272592904) (lf 3539321) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1071961176664260774) (lf 1425454) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 1004418177033715754) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 6936741465019331723284) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10805747849) (lf 9150422809263519252496) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651925158) (lf 9150593969139103825978) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218709) (lf 1004423675531460664) (lf 139103322218709) (lf 139103322218709)) (node (lf 68726792364093) (lf 8117396146029278461990) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 123155772080156) (lf 270351) (lf 270351)) (node (lf 4094107697) (lf 9150593983432754987092) (lf 4094107697) (lf 4094107697)) (node (lf 6912794663) (lf 127556167499880) (lf 6912794663) (lf 6912794663)) (node (lf 3178761) (lf 990895278289027120) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 936856480001851440) (lf 90117)) (node (lf 1319055) (lf 116558702215196) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 9298167939321234718810) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 134155384815724) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 3211591) (lf 9003056044246666379320) (lf 1006739467)) (node (lf 57728186064937) (lf 9150539916047970631720) (lf 57728186064937) (lf 57728186064937)) (node (lf 131956429430990) (lf 860280997248581652) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040943791) (lf 9002956938666584981512) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059465) (lf 3416479) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941189365777) (lf 138550143057966) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104422856248672278) (lf 122606955888682) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147447) (lf 909808493555744788) (lf 8121147447) (lf 8121147447))) (node (node (lf 1515669) (lf 123154966773776) (lf 1515669) (lf 1515669)) (node (lf 466999) (lf 1753174) (lf 466999) (lf 466999)) (node (lf 1008927827197329564) (lf 1098983324787834936) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067245757) (lf 7674692302657953431590) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 1044950569250865200) (lf 4630585349)) (node (lf 6509830173) (lf 8265123215508996046876) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 1004400582565707784) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 6272640657369000624136) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 15944059559941) (lf 3391829) (lf 8560280145480326545468) (lf 15944059559941)) (node (lf 10994736881380318609451) (lf 6863008545114027376684) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 133605361361107) (lf 1044940126843371540) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303419314385) (lf 6936741460621285212172) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570256915) (lf 6346436645261274316816) (lf 5570256915) (lf 5570256915)) (node (lf 7583703057) (lf 8855401021365870575662) (lf 7583703057) (lf 7583703057)) (node (lf 2040021) (lf 122609505796144) (lf 2040021) (lf 2040021)) (node (lf 13872528070710259515496) (lf 7674692292762348781588) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12550627467) (lf 9150539902853831098384) (lf 12550627467) (lf 12550627467)) (node (lf 11585104750433446215706) (lf 131956025983066) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332555735073) (lf 891820491177246788) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105591) (lf 846770192460939306) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1543577607) (lf 3457327) (lf 9002947954557074407474) (lf 1543577607)) (node (lf 125355869667460) (lf 95668786282536) (lf 125355869667460) (lf 125355869667460)) (node (lf 128657491869899) (lf 122604674187272) (lf 128657491869899) (lf 128657491869899)) (node (lf 7315742795) (lf 801715503818473480) (lf 7315742795) (lf 7315742795))) (node (node (lf 702640716170477700) (lf 3162467) (lf 1098989367538319434) (lf 702640716170477700)) (node (lf 33538393350187) (lf 119858310889516) (lf 33538393350187) (lf 33538393350187)) (node (lf 46734814781461) (lf 882810541465698342) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 7674674273965792755724) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408787) (lf 9150359758868735950864) (lf 14295408787) (lf 14295408787)) (node (lf 133053122240658) (lf 123157516910646) (lf 133053122240658) (lf 133053122240658)) (node (lf 138003542139035) (lf 1004406082942500914) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249018041) (lf 8560235087493820203028) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663781805736280076) (lf 6862945485923151052828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499771) (lf 136353669906516) (lf 499771) (lf 499771)) (node (lf 942187) (lf 1004418178912763974) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 8560136020396645777450) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 22541129293831) (lf 3522875) (lf 8117450199120411656248) (lf 22541129293831)) (node (lf 127005875314855) (lf 136350717116456) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717199) (lf 882810539720867852) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314407980) (lf 8117396129536604045320) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11745222791) (lf 3375473) (lf 11745222791) (lf 11745222791)) (node (lf 26941189349415) (lf 8264961095818015064110) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470319253) (lf 122606955397162) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028083) (lf 1044912086612508684) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1761431) (lf 7896026197850478526480) (lf 1761431) (lf 1761431)) (node (lf 1387172460931514388) (lf 131953878499386) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 68725987057749) (lf 1004406083345154104) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 936839987327270950) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572181645) (lf 9297942725255005323292) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100906021037) (lf 138555109113976) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443580645) (lf 1044957723055947856) (lf 16443580645) (lf 16443580645)) (node (lf 1157563659344281824) (lf 936849882931986480) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 155659) (lf 3408145) (lf 107759387836464) (lf 155659)) (node (lf 1269903) (lf 131951865233436) (lf 1269903) (lf 1269903)) (node (lf 1459221260487139332) (lf 9298276037806919712880) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15503777959) (lf 6936606350433440595976) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3195211) (lf 8560172059089269456956) (lf 9597722763)) (node (lf 11342766217) (lf 9298167911833444024360) (lf 11342766217) (lf 11342766217)) (node (lf 1080987069898670224) (lf 1004400583371014164) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8855513644349823500462) (lf 9003056017858387312648) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114909770817673) (lf 3441023) (lf 114909770817673) (lf 114909770817673)) (node (lf 62125695688745) (lf 119858445107246) (lf 62125695688745) (lf 62125695688745)) (node (lf 16577650887) (lf 122607492284464) (lf 16577650887) (lf 16577650887)) (node (lf 16712130775) (lf 1044916484390125588) (lf 16712130775) (lf 16712130775))) (node (node (lf 1515657) (lf 116557896908816) (lf 1515657) (lf 1515657)) (node (lf 8120639543) (lf 2031736) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232471708) (lf 891817742196850748) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224522429) (lf 7748515307749944885286) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 1098999263142838320) (lf 9463472261)) (node (lf 1319069) (lf 9298275991627431346204) (lf 1319069) (lf 1319069)) (node (lf 126457663250566) (lf 1004406080123928584) (lf 126457663250566) (lf 126457663250566)) (node (lf 132506789388457) (lf 6936723444023752441864) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9887652990688889487364) (lf 3359067) (lf 1098981670956924988) (lf 9887652990688889487364)) (node (lf 96218878664843) (lf 9150404810258172526636) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605092909203) (lf 1098983322371915796) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541456) (lf 828739301008605196) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013707411) (lf 92368640737296) (lf 12013707411) (lf 12013707411)) (node (lf 3691405331) (lf 9298140893534214635566) (lf 3691405331) (lf 3691405331)) (node (lf 51133398278219) (lf 122610311200816) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 7748515297854340235284) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1286173) (lf 9298122862643030704144) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 136355548954736) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095471648) (lf 1004417079266902084) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 1044928579018031146) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4765048839) (lf 3375413) (lf 1098976173398786098) (lf 4765048839)) (node (lf 30239724216359) (lf 100066832859176) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173398212746) (lf 1004384090159480844) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7181262891) (lf 891787497708060680) (lf 7181262891) (lf 7181262891))) (node (node (lf 774704907479523460) (lf 3342691) (lf 9003056057440805912656) (lf 774704907479523460)) (node (lf 59927477723179) (lf 138550008840236) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045589) (lf 1004413778718703654) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 7305757406889440149516) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408773) (lf 95667175669776) (lf 14295408773) (lf 14295408773)) (node (lf 3825623061) (lf 116560447045686) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029675210) (lf 1004411580500721714) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 1044916484659019796) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186389) (lf 7822176177757792567324) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124061) (lf 131955757547606) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 108864469827654) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 1098971775352274986) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1188972292462395396) (lf 3440961) (lf 8560199078488010473528) (lf 1188972292462395396)) (node (lf 1035927981531660455) (lf 119858042454056) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092566125265038) (lf 1004413776973873164) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211051) (lf 7231970428395444469768) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187857) (lf 3539313) (lf 1187857) (lf 1187857)) (node (lf 11142328842871013457934) (lf 102266258800686) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16443416773) (lf 1004403883382341674) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028053) (lf 6936723450620822208532) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429642887) (lf 9297978747454954586128) (lf 14429642887) (lf 14429642887)) (node (lf 11437512781245968597014) (lf 123157785346106) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12839492372788973043740) (lf 1004411580903374904) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727732084829) (lf 91266713255974) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8117288054694580748428) (lf 9297978754052024352796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138551150198956) (lf 8265123242996786741326) (lf 138551150198956) (lf 138551150198956)) (node (lf 2007269) (lf 122609640243282) (lf 2007269) (lf 2007269)) (node (lf 3219847) (lf 101162317971504) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 936859778536783920) (lf 1204357)) (node (lf 1564823) (lf 9298086840443081441308) (lf 1564823) (lf 1564823)) (node (lf 15302434948) (lf 860268901815189512) (lf 15302434948) (lf 15302434948)) (node (lf 62129454243881) (lf 6124985639985762959368) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476787339) (lf 3359055) (lf 891816087560699964) (lf 11476787339)) (node (lf 128104447402121) (lf 6862972516317008347180) (lf 128104447402121) (lf 128104447402121)) (node (lf 63227757764691) (lf 1004406080929234964) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129722695761) (lf 9002677717688710758412) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936836693155233932) (lf 6198808649475800924176) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3288703017) (lf 138550143057966) (lf 3288703017) (lf 3288703017)) (node (lf 15101255893) (lf 122608163455024) (lf 15101255893) (lf 15101255893)) (node (lf 16577781975) (lf 9002812830075578630164) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 131951059927056) (lf 6107144219) (lf 6107144219)) (node (lf 12416639145) (lf 123159127523406) (lf 12416639145) (lf 12416639145)) (node (lf 778327) (lf 990896933999181884) (lf 778327) (lf 778327)) (node (lf 9445872513900345000124) (lf 8560226090190170095654) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 6936804531906789441586) (lf 10000375941)) (node (lf 1843361) (lf 94569274638376) (lf 1843361) (lf 1843361)) (node (lf 58829979639883) (lf 1004411577682149384) (lf 58829979639883) (lf 58829979639883)) (node (lf 9150666052579048063144) (lf 8117315064743311228936) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 86321394720907) (lf 3318163) (lf 8560235113882099269700) (lf 86321394720907)) (node (lf 102816082649227) (lf 8855274919476792344620) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089988771796639890) (lf 105014500917286) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7852679251) (lf 990868890009862156) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 8855193839290336739344) (lf 12013756563) (lf 12013756563)) (node (lf 63225610002451) (lf 9150666020136072118318) (lf 63225610002451) (lf 63225610002451)) (node (lf 67626072694859) (lf 12818677808) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775456441) (lf 9002902902068126203924) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537319477261) (lf 9298140877041540218896) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001260109979) (lf 119860592590926) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304993) (lf 1044942878508122180) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 6936804527508742930474) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 7674692312553558081592) (lf 13355786375)) (node (lf 10847144912193109426215) (lf 9150404808059149271080) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 100949364644900102929432590) (lf 1004396184787566604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 74774038839304) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 3309929) (lf 9003056058540317540434) (lf 5301723147)) (node (lf 59926672416781) (lf 9298140892434703007788) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916741) (lf 1004423674323501094) (lf 14295916741) (lf 14295916741)) (node (lf 68727597867123) (lf 9002857861673805905932) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3691175955) (lf 8043564121643404345360) (lf 3691175955) (lf 3691175955)) (node (lf 7852154901) (lf 136351656640566) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956382669815962) (lf 990896933328093234) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 6789167522324991524902) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730843) (lf 94568469331996) (lf 121508719730843) (lf 121508719730843)) (node (lf 499741) (lf 131956025983066) (lf 499741) (lf 499741)) (node (lf 133056612319460) (lf 1004418179181199434) (lf 133056612319460) (lf 133056612319460)) (node (lf 1056881) (lf 936846584397054000) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92918464454791) (lf 3547567) (lf 9002947957855609290808) (lf 92918464454791)) (node (lf 1384489) (lf 138549740404776) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 1044940126306500620) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449960527) (lf 846751503984590856) (lf 7449960527) (lf 7449960527))) (node (node (lf 44531361882121) (lf 3408249) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384971407) (lf 8855274920576303972398) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330671253) (lf 1004410480452206634) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461982863588) (lf 747678909252026388) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237141) (lf 7896044212248988041232) (lf 1237141) (lf 1237141)) (node (lf 135802102669479) (lf 8043744288718243676218) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 1004417078461595704) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329366109) (lf 6936804525309719674918) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615890572) (lf 9297996768450533867548) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564859) (lf 8855419056655101018196) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 122610311331932) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 909830483788398640) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 80273610948740) (lf 3391773) (lf 1044949469739221040) (lf 80273610948740)) (node (lf 8191210140627507527822) (lf 9298113862040845713436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 1004396184519131144) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807751488355205487820840) (lf 7231790284410349322248) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624500363) (lf 3244369) (lf 8560226102284798001212) (lf 13624500363)) (node (lf 128105521160329) (lf 8264925065921484406828) (lf 128105521160329) (lf 128105521160329)) (node (lf 12470512453668972429395) (lf 1004413777510744084) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 70926084153393) (lf 8560036924712169029644) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1543675923) (lf 7895909104260166680592) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 8855392014166615818286) (lf 62125695672337) (lf 62125695672337)) (node (lf 1843415) (lf 122608834625584) (lf 1843415) (lf 1843415)) (node (lf 2039929) (lf 7748461254658811691028) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 8265069165716397735952) (lf 12550643867) (lf 12550643867)) (node (lf 136351858475176) (lf 131955623329876) (lf 136351858475176) (lf 136351858475176)) (node (lf 1827031) (lf 105015977803836) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 1044926380263669798) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221666949) (lf 3309867) (lf 7674692309255023198258) (lf 13221666949)) (node (lf 15369314437) (lf 9297933724652820332584) (lf 15369314437) (lf 15369314437)) (node (lf 1486246157188947978) (lf 1004423672310235144) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1117024664621449384) (lf 765686706665242632) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 95117487743109) (lf 3473761) (lf 1044942872938086468) (lf 95117487743109)) (node (lf 1053937981860438154) (lf 131952938975276) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 51132995625029) (lf 860288695038050342) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 9002812825677532119052) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 94567664025616) (lf 1220629) (lf 1220629)) (node (lf 133602945163411) (lf 7896044233139708969014) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139091) (lf 860288695843356722) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712114409) (lf 8560226080294565445652) (lf 16712114409) (lf 16712114409))) (node (node (lf 51131384569877) (lf 9150666003643397701648) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 117661971955796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 1098986074036666436) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 828755797172748330) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355901063) (lf 3522871) (lf 846777892263657528) (lf 13355901063)) (node (lf 100617059377319) (lf 116559507521576) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300559) (lf 1004400582834143244) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 6936804508817045258248) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11745239183) (lf 3244397) (lf 11745239183) (lf 11745239183)) (node (lf 103915460059277) (lf 6863008546213539004462) (lf 103915460059277) (lf 103915460059277)) (node (lf 134705007206611) (lf 122606687453222) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389599349) (lf 9002902897670079692812) (lf 8389599349) (lf 8389599349))) (node (node (lf 10256777044238822162438) (lf 9297942718657935556624) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7852236821) (lf 8855446061760190873654) (lf 7852236821) (lf 7852236821)) (node (lf 53332555816989) (lf 105015306715186) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 828753594659766310) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638221) (lf 6862972507520915324956) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389107741) (lf 136354475212896) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 122609103372362) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 846777889042399280) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11342520453) (lf 3260741) (lf 8560280143281303289912) (lf 11342520453)) (node (lf 31338833174537) (lf 9150512894450206359592) (lf 31338833174537) (lf 31338833174537)) (node (lf 132506252353743) (lf 1098983321835044876) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 8560172030501967134728) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1071961176664260750) (lf 116559910174766) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 1004423674591936554) (lf 1761367) (lf 1761367)) (node (lf 1135043461982748884) (lf 9002776801278559600660) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12416458901) (lf 9297996761853464100880) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925142) (lf 9298167921729048674362) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890928797) (lf 1044940129259290680) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419772) (lf 8560118003799113007142) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221207) (lf 131951865233436) (lf 221207) (lf 221207)) (node (lf 1441184869865881632) (lf 9298167936022699835476) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 16040927463) (lf 127558314983528) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 1044938474622779440) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 945863679390810160) (lf 155653)) (node (lf 1564833) (lf 117658213859356) (lf 1564833) (lf 1564833)) (node (lf 178127595274309) (lf 9298239996915272777818) (lf 178127595274309) (lf 178127595274309)) (node (lf 16040911015) (lf 6124949611188743929864) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 3227975) (lf 1098979471933669432) (lf 2885787659)) (node (lf 57727649128457) (lf 9298113868637915480104) (lf 57727649128457) (lf 57727649128457)) (node (lf 123159329751184) (lf 1004396185324437524) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040911055) (lf 8560280116893024223240) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520417976457) (lf 3359103) (lf 88520417976457) (lf 88520417976457)) (node (lf 62125695688749) (lf 113261375242286) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104422856248573974) (lf 1098983323848310826) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7986667575) (lf 936830091722620948) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458889) (lf 131951059927056) (lf 12416458889) (lf 12416458889)) (node (lf 3825655849) (lf 1785946) (lf 3825655849) (lf 3825655849)) (node (lf 9298167940976811344028) (lf 1099000916973879352) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067049149) (lf 8117414160427787976742) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 1098993765584617520) (lf 1409392645)) (node (lf 270353) (lf 9150593952646429409308) (lf 270353) (lf 270353)) (node (lf 127007486173319) (lf 860288693024784392) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506789404841) (lf 747672308155727880) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 24740957921293) (lf 3408215) (lf 9003002003250161090620) (lf 24740957921293)) (node (lf 10994736874783114616842) (lf 100067101294636) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 120410819158163) (lf 1044957719029415956) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731804368) (lf 765688909715030028) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570453523) (lf 6420223621556246741008) (lf 5570453523) (lf 5570453523)) (node (lf 91882494582086001678942224) (lf 9150548926545760272430) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2040033) (lf 115461539381296) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259515448) (lf 8560136008302017871892) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698111115) (lf 9298113855443775946768) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648939) (lf 131956428636256) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695248) (lf 1004411581708681284) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105583) (lf 882798990016774186) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 9003001997752602951730) (lf 2617319431)) (node (lf 15302197380) (lf 7822203205952626606120) (lf 15302197380) (lf 15302197380)) (node (lf 119860593516682) (lf 1098983321566609416) (lf 119860593516682) (lf 119860593516682)) (node (lf 7315742763) (lf 828737101985349640) (lf 7315742763) (lf 7315742763))) (node (node (lf 774698310208405636) (lf 3195235) (lf 8117513262709334491216) (lf 774698310208405636)) (node (lf 26941055131661) (lf 123156845821996) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327135158293) (lf 1004410480183771174) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 828739304498331660) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670547) (lf 9297933711458680799248) (lf 117108525670547) (lf 117108525670547)) (node (lf 133053390676114) (lf 131953610063926) (lf 133053390676114) (lf 133053390676114)) (node (lf 138003407855819) (lf 882810542271004722) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712016057) (lf 9002956945263654748180) (lf 16712016057) (lf 16712016057))) (node (node (lf 85837127663780156267462668) (lf 92369446043676) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094124077) (lf 138552693194836) (lf 4094124077) (lf 4094124077)) (node (lf 1594336947366314084) (lf 1004423676470984774) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 8658067569) (lf 846770195682263082) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 8560172056890246201400) (lf 9740061023700435124228)) (node (lf 100617059360903) (lf 138549740404776) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297862) (lf 1004410478438940684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944845590572) (lf 8560117987306438590472) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892706439) (lf 3457393) (lf 13892706439) (lf 13892706439)) (node (lf 26941189349391) (lf 8855256906177794457646) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832804037) (lf 860285396771553322) (lf 14832804037) (lf 14832804037)) (node (lf 136905641320661) (lf 9003056020057410568204) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 8264961079325340647440) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 882810542673657912) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 945847186716229670) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730837) (lf 6863008536317934354460) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 8043735292514105196622) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638241477) (lf 122609506025552) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 945857082320945200) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1161938600137375748) (lf 3457297) (lf 1098986069003108400) (lf 1161938600137375748)) (node (lf 1564827) (lf 136349911810076) (lf 1564827) (lf 1564827)) (node (lf 1459221260487139332) (lf 105014501302310) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 9076870068535266164902) (lf 8559919828922833928200) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403029131) (lf 3244363) (lf 882808888305942588) (lf 10403029131)) (node (lf 15637749927) (lf 9150666016837537234984) (lf 15637749927) (lf 15637749927)) (node (lf 131956429430928) (lf 860288693830090772) (lf 131956429430928) (lf 131956429430928)) (node (lf 1974385) (lf 1098953083654602760) (lf 1974385) (lf 1974385))) (node (node (lf 720655664502898824) (lf 3473791) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3288719377) (lf 123156980039726) (lf 3288719377) (lf 3288719377)) (node (lf 14430036119) (lf 105015708942384) (lf 14430036119) (lf 14430036119)) (node (lf 16712130743) (lf 81371108605972) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302433935496) (lf 117657408552976) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 466985) (lf 2064508) (lf 466985) (lf 466985)) (node (lf 1826911) (lf 1004411581171810364) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 8560172046994641551398) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 127550597431344) (lf 10000343173)) (node (lf 10805813393) (lf 6420241649148895789096) (lf 10805813393) (lf 10805813393)) (node (lf 126458200121478) (lf 882810539452432392) (lf 126458200121478) (lf 126458200121478)) (node (lf 136904835899561) (lf 7231871349203642138632) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9887652997286160605194) (lf 3391835) (lf 8560226106682844512324) (lf 9887652997286160605194)) (node (lf 129204361732267) (lf 102266124582956) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361344659) (lf 1099000914557960212) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011731804368) (lf 846753699786522636) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161191059) (lf 7600815242275805528080) (lf 14161191059) (lf 14161191059)) (node (lf 3959840787) (lf 8855446057362144362542) (lf 3959840787) (lf 3959840787)) (node (lf 67626206978131) (lf 127556167467056) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775554793) (lf 8117450179329202356244) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944730714125) (lf 8265123208911926280208) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001394393259) (lf 138554572243056) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450596896) (lf 945863686705791044) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 93465736511530) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 7231970454783723536440) (lf 9597689991)) (node (lf 56628003282983) (lf 7822239234749645635624) (lf 56628003282983) (lf 56628003282983)) (node (lf 1695823) (lf 860278797688422412) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 936823494652854280) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3178857) (lf 1098992666073202768) (lf 1171471)) (node (lf 59926403964941) (lf 8855392013067104190508) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 1004417077253636134) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 7674692288364302270476) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670533) (lf 95667175669776) (lf 117108525670533) (lf 117108525670533)) (node (lf 7852204083) (lf 119858981978166) (lf 7852204083) (lf 7852204083)) (node (lf 8191345281055680184474) (lf 1004413779524010034) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 9003056024455457079316) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230805) (lf 8264898035527627112476) (lf 121506572230805) (lf 121506572230805)) (node (lf 8389107771) (lf 136353804124246) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 122608834936902) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 828760191729549360) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1188972292932182022) (lf 3473729) (lf 8117504242315940200504) (lf 1188972292932182022)) (node (lf 1035923583082487942) (lf 123156577386536) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8781650092016033906830) (lf 1004417075508805644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 7674692286165279014920) (lf 7584211047) (lf 7584211047))) (node (node (lf 9346855575561) (lf 3277173) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328842871013425166) (lf 7896044228741662457902) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14295802005) (lf 860290894329774122) (lf 14295802005) (lf 14295802005)) (node (lf 136905641205973) (lf 7231871355800711905300) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429905047) (lf 102264245534736) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957927) (lf 131953878499386) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441811996) (lf 909832140437930040) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 68727732019293) (lf 1098969576328527910) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8117414157133615939732) (lf 102265050841116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138551150198940) (lf 8855401042256591503444) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876165) (lf 1098993770618060882) (lf 1876165) (lf 1876165)) (node (lf 3227907) (lf 1098979471933243440) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 1098989367538040880) (lf 1138823)) (node (lf 1826967) (lf 7896161312436369653788) (lf 1826967) (lf 1826967)) (node (lf 125358554259588) (lf 1004384089891045384) (lf 125358554259588) (lf 125358554259588)) (node (lf 66527500754985) (lf 666607514862911496) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624270987) (lf 3457359) (lf 8560199080687033729084) (lf 13624270987)) (node (lf 12416524425) (lf 95669054717996) (lf 12416524425) (lf 12416524425)) (node (lf 63228026200147) (lf 882810540257738772) (lf 63228026200147) (lf 63228026200147)) (node (lf 62129722695729) (lf 747674507178983436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936836693155233928) (lf 6420169578360718196752) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 62125695672361) (lf 8265069182209072152622) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711868629) (lf 107764957872176) (lf 16711868629) (lf 16711868629)) (node (lf 16577781943) (lf 6936804515414115024916) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 136349106503696) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297257) (lf 131955220676686) (lf 136901614297257) (lf 136901614297257)) (node (lf 778319) (lf 1004423675799896124) (lf 778319) (lf 778319)) (node (lf 1153060609606779068) (lf 8560235097389424853030) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1155205) (lf 3162411) (lf 7674674294856513683506) (lf 1155205)) (node (lf 15100813457) (lf 8264916056523206393896) (lf 15100813457) (lf 15100813457)) (node (lf 50033081278475) (lf 1004413776705437704) (lf 50033081278475) (lf 50033081278475)) (node (lf 1080992019110461608) (lf 8560036922513145774088) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95117487743115) (lf 3375457) (lf 9002956971651933814852) (lf 95117487743115)) (node (lf 129205167055019) (lf 1409068) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970819895442) (lf 122606686961702) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 7852679219) (lf 1044912086343614476) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 9150341744470226436112) (lf 14161240211) (lf 14161240211)) (node (lf 63225878437907) (lf 9298239972726016966702) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961242) (lf 14966161456) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130745) (lf 9002920916466635718676) (lf 16712130745) (lf 16712130745))) (node (node (lf 51129505521677) (lf 8855446040869469945872) (lf 51129505521677) (lf 51129505521677)) (node (lf 138001260044443) (lf 123159127523406) (lf 138001260044443) (lf 138001260044443)) (node (lf 17248821457) (lf 1044957722250641476) (lf 17248821457) (lf 17248821457)) (node (lf 2023647) (lf 7231952432688632627242) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 7748479288848530505784) (lf 11208351879)) (node (lf 10847144907794660253702) (lf 102265856147496) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100949364644899552838074382) (lf 105012756086796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 1098953083654111240) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 3342697) (lf 9003056064037875679324) (lf 5301985295)) (node (lf 59927477723149) (lf 9150666019036560490540) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443416787) (lf 1044940128051331110) (lf 16443416787) (lf 16443416787)) (node (lf 8121131123) (lf 7674728317161321299980) (lf 8121131123) (lf 8121131123))) (node (node (lf 5838659603) (lf 8264925050528321617936) (lf 5838659603) (lf 5838659603)) (node (lf 4094107669) (lf 9150539923744552026166) (lf 4094107669) (lf 4094107669)) (node (lf 1810525) (lf 1004423675128807474) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 6936741474914936373286) (lf 16980599027) (lf 16980599027))) (node (node (lf 88521223348365) (lf 94568469331996) (lf 88521223348365) (lf 88521223348365)) (node (lf 1024061) (lf 136354072559706) (lf 1024061) (lf 1024061)) (node (lf 1876069) (lf 1004423676739420234) (lf 1876069) (lf 1876069)) (node (lf 1056865) (lf 990889780730806320) (lf 1056865) (lf 1056865)))) (node (node (node (lf 11342520455) (lf 3178821) (lf 8117513249515194957880) (lf 11342520455)) (node (lf 31339370061863) (lf 7822347321140702724136) (lf 31339370061863) (lf 31339370061863)) (node (lf 62127843434513) (lf 1044957718492545036) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449960495) (lf 9002857859474782650376) (lf 7449960495) (lf 7449960495))) (node (node (lf 44533509398541) (lf 3424633) (lf 44533509398541) (lf 44533509398541)) (node (lf 131403384938639) (lf 9150422825756193669166) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206549) (lf 1004411579963850794) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982863572) (lf 9002758786880050085908) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1237129) (lf 8264979093723850162192) (lf 1237129) (lf 1237129)) (node (lf 135801968418983) (lf 9298140900131284402234) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733455517) (lf 945860937456959544) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727329366077) (lf 7231952430489609371686) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270363) (lf 1277980) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 9150566961834990714964) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1098999268176199772) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 936852081955274800) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1089541) (lf 3440925) (lf 114356457701424) (lf 1089541)) (node (lf 1318945) (lf 8265105201110486532124) (lf 1318945) (lf 1318945)) (node (lf 1468229558850871302) (lf 105012487651336) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 13282160193960349040680) (lf 7748299118475156291592) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7453250302387237781643) (lf 3162451) (lf 936852083834486844) (lf 7453250302387237781643)) (node (lf 1044936279962468488) (lf 8855220876281263800364) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12470512451469814947858) (lf 1004417076045676564) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 62129454063665) (lf 747674511205515276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 8264843985735028801552) (lf 3422724115) (lf 3422724115)) (node (lf 3288670225) (lf 9150539919346505515054) (lf 3288670225) (lf 3288670225)) (node (lf 2040023) (lf 111063492804656) (lf 2040023) (lf 2040023)) (node (lf 66528440393833) (lf 8560117993903508357140) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698127515) (lf 9150512881256066826256) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 136353669906516) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 122608163848252) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 9003056034351061729318) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1613957) (lf 3326251) (lf 846774593728774194) (lf 1613957)) (node (lf 15369347205) (lf 6715398561528040243240) (lf 15369347205) (lf 15369347205)) (node (lf 129207314800843) (lf 1044940126038065160) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 6789167505832317108232) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 3490145) (lf 9003056050843736145988) (lf 95118293082253)) (node (lf 1053944578930204810) (lf 136350985551916) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327672045651) (lf 1004403883113906214) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577896691) (lf 6936804511016068513804) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704491029) (lf 94567664025616) (lf 5704491029) (lf 5704491029)) (node (lf 133603213598867) (lf 9150422830154240180278) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439131) (lf 1004403883919212594) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 936830093601931284) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51131384569869) (lf 9298239956233342550032) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150619963546) (lf 119860995244116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 1099000917779185732) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 9002839863767970807850) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 9002857885863061717048) (lf 13356032135)) (node (lf 96218610196615) (lf 117659019165736) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967751) (lf 860288693293219852) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408036) (lf 7231952413996934955016) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892722831) (lf 3309933) (lf 13892722831) (lf 13892722831)) (node (lf 12684992653) (lf 100067235512366) (lf 12684992653) (lf 12684992653)) (node (lf 121510330785941) (lf 1098983323579875366) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131093) (lf 9002920912068589207564) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237139) (lf 100065222246416) (lf 1237139) (lf 1237139)) (node (lf 1387172460931514418) (lf 9150593966940080570422) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 68725718605909) (lf 122607492759602) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 846767993437683750) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682637) (lf 95667980976156) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094009373) (lf 138553498501216) (lf 4094009373) (lf 4094009373)) (node (lf 7852630117) (lf 1099000918181838922) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 882806686598234160) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11342585993) (lf 3293509) (lf 990893080339775544) (lf 11342585993)) (node (lf 57728185999399) (lf 7896161319033439420456) (lf 57728185999399) (lf 57728185999399)) (node (lf 123709085573265) (lf 1099000914021089292) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 9002893888271801679880) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1071961176664227982) (lf 123156980039726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003847) (lf 1044940128319766570) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 828743699055116308) (lf 2023543) (lf 2023543))) (node (node (lf 1319061) (lf 1179664) (lf 1319061) (lf 1319061)) (node (lf 9076653869361651826838) (lf 9298239979323086733370) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218653) (lf 1044957721445335096) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 828753598149492774) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10551960966120767406094) (lf 136349911810076) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1441222253529727008) (lf 9298239993616737894484) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16577798375) (lf 1099005865245966440) (lf 16577798375) (lf 16577798375)) (node (lf 3227913) (lf 103361341259824) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 990899676335603760) (lf 90119)) (node (lf 1826977) (lf 119857237147676) (lf 1826977) (lf 1826977)) (node (lf 178126521409540) (lf 9150666047623862812768) (lf 178126521409540) (lf 178126521409540)) (node (lf 16577781959) (lf 630578717843881992) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033271307) (lf 3342663) (lf 7674728343549600366652) (lf 5033271307)) (node (lf 57728185999369) (lf 8855446054063609479208) (lf 57728185999369) (lf 57728185999369)) (node (lf 131955422773392) (lf 105013292957716) (lf 131955422773392) (lf 131955422773392)) (node (lf 16040911023) (lf 9003001974662858768392) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697043081) (lf 3383707) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288719401) (lf 116559910174766) (lf 3288719401) (lf 3288719401)) (node (lf 14430134471) (lf 1099000916034355242) (lf 14430134471) (lf 14430134471)) (node (lf 16712130803) (lf 945837291111579668) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319049) (lf 136349106503696) (lf 1319049) (lf 1319049)) (node (lf 8120639543) (lf 1835104) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232520860) (lf 882810542942093372) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719069) (lf 8560136018197622521894) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 1044956066809086000) (lf 4630618117)) (node (lf 6509830161) (lf 9298167905236374257692) (lf 6509830161) (lf 6509830161)) (node (lf 126458200178887) (lf 1004403881100640264) (lf 126458200178887) (lf 126458200178887)) (node (lf 136904835915945) (lf 6567788562548890320904) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 80999653353768227677749252) (lf 3424599) (lf 1044938474891575356) (lf 80999653353768227677749252)) (node (lf 10994736881380184383498) (lf 7822239236948668891180) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 133604958691475) (lf 105013293449236) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663541480) (lf 9002776796880513089548) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10134659219) (lf 6715371526736136437776) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 8265123225404600696878) (lf 1466419) (lf 1466419)) (node (lf 136354475983060) (lf 122609640030256) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872496543863466164280) (lf 846758101054357524) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698373275) (lf 8855401004873196158992) (lf 14698373275) (lf 14698373275)) (node (lf 103916399648923) (lf 136354475212896) (lf 103916399648923) (lf 103916399648923)) (node (lf 12986944728738600452128) (lf 909834889686761540) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105567) (lf 936842186350526506) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 1044932977333436466) (lf 4764803079)) (node (lf 15302230148) (lf 8855220874082240544808) (lf 15302230148) (lf 15302230148)) (node (lf 128656686538890) (lf 1099000913752653832) (lf 128656686538890) (lf 128656686538890)) (node (lf 7449960523) (lf 846751500763267080) (lf 7449960523) (lf 7449960523))) (node (node (lf 774704907479523466) (lf 3228003) (lf 9002956978249003581520) (lf 774704907479523466)) (node (lf 59926672416811) (lf 131952938975276) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327672045637) (lf 1004411579695415334) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 9002839847275296391180) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 6715398548333900709904) (lf 10537312389) (lf 10537312389)) (node (lf 1089973376620322962) (lf 136351656640566) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003407855771) (lf 1004410480989077554) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445854497302812360888) (lf 8560280123490093989908) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736230924) (lf 92369446043676) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 119861129461846) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 1044943978019749958) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 9002857878166480322602) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1188959098322862084) (lf 3375425) (lf 882806689282687032) (lf 1188959098322862084)) (node (lf 127005875364007) (lf 113260972589096) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 891817738975625228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788193594314358828) (lf 828737105475076104) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892968591) (lf 3482023) (lf 13892968591) (lf 13892968591)) (node (lf 61026049810471) (lf 9150404811357684154414) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482325) (lf 1004400584847409194) (lf 16443482325) (lf 16443482325)) (node (lf 139104664576213) (lf 1098955282677858316) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 8855256889685120040976) (lf 14429642899) (lf 14429642899)) (node (lf 31339772796967) (lf 116560715481146) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 1004410481391730744) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 990883183661023270) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730829) (lf 7822239228152575868956) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905906333) (lf 9150539936938691559502) (lf 139100905906333) (lf 139100905906333)) (node (lf 1908965) (lf 1004423677276291154) (lf 1908965) (lf 1908965)) (node (lf 3187075) (lf 990893079265738800) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 936857579513495600) (lf 1106053)) (node (lf 1826971) (lf 138548935098396) (lf 1826971) (lf 1826971)) (node (lf 15302557893) (lf 860264503768612872) (lf 15302557893) (lf 15302557893)) (node (lf 1908841) (lf 630578721870413832) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3260747) (lf 9002893916859104002108) (lf 11476770955)) (node (lf 101716168335497) (lf 9298275998224501112872) (lf 101716168335497) (lf 101716168335497)) (node (lf 1728595) (lf 1004403881905946644) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 666609713886167052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7674566190327676371080) (lf 3506559) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7583703087) (lf 131953073193006) (lf 7583703087) (lf 7583703087)) (node (lf 135804116066455) (lf 122607894986800) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 1098959680723877908) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 119856431841296) (lf 1269787) (lf 1269787)) (node (lf 991289) (lf 116562057658446) (lf 991289) (lf 991289)) (node (lf 794719) (lf 1004413780195098684) (lf 794719) (lf 794719)) (node (lf 1153060609606975708) (lf 9002893904764476096550) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1122437) (lf 3227943) (lf 1099005860212703280) (lf 1122437)) (node (lf 15100813469) (lf 6715389554328785485864) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575865442438) (lf 1004410478170505224) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136905372803241) (lf 7453232278088559411208) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9887652997285959254020) (lf 3244381) (lf 936856481880997956) (lf 9887652997285959254020)) (node (lf 102815948431499) (lf 102266124582956) (lf 102815948431499) (lf 102815948431499)) (node (lf 1089990970954121427) (lf 860280998456541222) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140753663492304) (lf 882782497342357516) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 12013723795) (lf 7822176171160722800656) (lf 12013723795) (lf 12013723795)) (node (lf 7718002739) (lf 9150593962542034059310) (lf 7718002739) (lf 7718002739)) (node (lf 51133398278171) (lf 127550328922160) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130805) (lf 8560172037099036901396) (lf 16712130805) (lf 16712130805))) (node (node (lf 33537051025421) (lf 8855419019271705673744) (lf 33537051025421) (lf 33537051025421)) (node (lf 102816351084699) (lf 138555109113976) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305041) (lf 1004418178778546244) (lf 15101305041) (lf 15101305041)) (node (lf 2056415) (lf 1098971775351783466) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 7305757431078695960632) (lf 10134560903)) (node (lf 56628540203047) (lf 8264961092519480180776) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523139655) (lf 1004393985764278284) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943787) (lf 945830694041813000) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3211625) (lf 8560280157574954451026) (lf 3154255887)) (node (lf 33538393350157) (lf 9150539918246993887276) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308438262509764628) (lf 1004418176765280294) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9224480056519836713138) (lf 8560136003903971360780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954848892909928580) (lf 7822203192758487072784) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094058517) (lf 123157516910646) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956933029675162) (lf 1004417078058942514) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255266907) (lf 1098959680724369428) (lf 8255266907) (lf 8255266907))) (node (node (lf 103914386186381) (lf 9150341751067296202780) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 138552827412566) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 1099000917913403462) (lf 1990887) (lf 1990887)) (node (lf 1056889) (lf 846774590507466800) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1188972292932182020) (lf 3506497) (lf 8560226100085774745656) (lf 1188972292932182020)) (node (lf 1035927981128999046) (lf 131952670539816) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1712209) (lf 1004418175020449804) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 8117414143935113560072) (lf 7584211023) (lf 7584211023))) (node (node (lf 18143082815497) (lf 3252619) (lf 18143082815497) (lf 18143082815497)) (node (lf 96218744414351) (lf 8043618181331607306286) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416725) (lf 1004406082405629994) (lf 16443416725) (lf 16443416725)) (node (lf 139104664461525) (lf 7748380189865518874644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10134659209) (lf 102264245534736) (lf 10134659209) (lf 10134659209)) (node (lf 101717107957911) (lf 136351925076026) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 1004413779926663224) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926889558109) (lf 8560090982201348735014) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8117414157133615939724) (lf 8264979100320919928860) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1135011022429847708) (lf 9150548947436481200212) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892455) (lf 1099000918718709842) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 882808885621522480) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3326231) (lf 945870276460675120) (lf 1204359)) (node (lf 1564815) (lf 8043735265026314502172) (lf 1564815) (lf 1564815)) (node (lf 125358554259588) (lf 860278797419986952) (lf 125358554259588) (lf 125358554259588)) (node (lf 66528037642281) (lf 6789068426640514777096) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476885643) (lf 3490127) (lf 9002920938456868274236) (lf 11476885643)) (node (lf 15637881001) (lf 95669054717996) (lf 15637881001) (lf 15637881001)) (node (lf 63228026216531) (lf 1004410478975811604) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084186161) (lf 6789149493632830849036) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 936836693155217544) (lf 85771570872336) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3288702993) (lf 9150512897748741242926) (lf 3288702993) (lf 3288702993)) (node (lf 1761493) (lf 122608700391472) (lf 1761493) (lf 1761493)) (node (lf 16577650871) (lf 7231952420594004721684) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 138548129792016) (lf 10537361555) (lf 10537361555)) (node (lf 16711622839) (lf 119860995244116) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 1044940129527726140) (lf 1843423) (lf 1843423)) (node (lf 1139548161054572732) (lf 9002956955159259398182) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 8560118010396182773810) (lf 13221601413)) (node (lf 11611218053) (lf 8855211866882985787432) (lf 11611218053) (lf 11611218053)) (node (lf 1486237360290619402) (lf 1004417075240370184) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1117020816129425576) (lf 747672312182259720) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 95118293049483) (lf 3408225) (lf 8560280149878373056580) (lf 95118293049483)) (node (lf 837765199746654346) (lf 113261241024556) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1089990970954113170) (lf 860285396503117862) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 7986896947) (lf 76973062094860) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161436819) (lf 6420241635954756255760) (lf 14161436819) (lf 14161436819)) (node (lf 102816619585683) (lf 9298276001523035996206) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 134153237332016) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 7748569341049868779540) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537050976269) (lf 9150593946049359642640) (lf 33537050976269) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 136353267253326) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101206689) (lf 107764958199876) (lf 15101206689) (lf 15101206689)) (node (lf 2023615) (lf 8117396148228301717546) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 8117414170323392626744) (lf 13355835527)) (node (lf 10847144912192706764806) (lf 8264979106917989695528) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 114912858300615) (lf 122604942131212) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126030764498567338) (lf 8560090965708674318344) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9731956875) (lf 3178861) (lf 1099005860212736104) (lf 9731956875)) (node (lf 12684992683) (lf 9298239971626505338924) (lf 12684992683) (lf 12684992683)) (node (lf 14295916693) (lf 1044957720237375526) (lf 14295916693) (lf 14295916693)) (node (lf 8389566579) (lf 882782500026875916) (lf 8389566579) (lf 8389566579))) (node (node (lf 5838659591) (lf 8855220860888101011472) (lf 5838659591) (lf 5838659591)) (node (lf 7852236857) (lf 9150548930943806783542) (lf 7852236857) (lf 7852236857)) (node (lf 53332555817045) (lf 1044940128856637490) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 8560054953404329705510) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914654638229) (lf 9297933718055750565916) (lf 103914654638229) (lf 103914654638229)) (node (lf 4094009373) (lf 138553095848026) (lf 4094009373) (lf 4094009373)) (node (lf 7315726437) (lf 1044946177043005514) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 1044932977064558640) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9731907717) (lf 3195205) (lf 8560235107285029503032) (lf 9731907717)) (node (lf 26940786663433) (lf 8265069178910537269288) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192721) (lf 105012756578316) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 7748515291257270468616) (lf 7449731119) (lf 7449731119))) (node (node (lf 44533509398537) (lf 3449251) (lf 44533509398537) (lf 44533509398537)) (node (lf 855780147877691534) (lf 9297996778346138517550) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 1004413778987139114) (lf 134704470204565) (lf 134704470204565)) (node (lf 1117027414004498644) (lf 765693303735009300) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1515671) (lf 8855274904083629555728) (lf 1515671) (lf 1515671)) (node (lf 7010591510958326464662) (lf 8855446063959214129210) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 1004418177973239864) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329235005) (lf 7674674288259443916838) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270359) (lf 116558702215196) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 9298140914424935563348) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 1099000919389798492) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 945859281344233520) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 872488965) (lf 3473693) (lf 1098992666072973360) (lf 872488965)) (node (lf 2214830097) (lf 8855401011470265925660) (lf 2214830097) (lf 2214830097)) (node (lf 1468229559387742214) (lf 122604673695752) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 13282196222757368004648) (lf 8559955857719852957704) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1155085) (lf 3227987) (lf 9002947960054632546364) (lf 1155085)) (node (lf 1400875) (lf 9150368781461153497132) (lf 1400875) (lf 1400875)) (node (lf 12470512453668838203410) (lf 1004418175557320724) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 111225898279995991730552880) (lf 765688905688498188) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5570207763) (lf 8855139796094808195088) (lf 5570207763) (lf 5570207763)) (node (lf 7583703081) (lf 9298113871936450363438) (lf 7583703081) (lf 7583703081)) (node (lf 16711950549) (lf 122609103093808) (lf 16711950549) (lf 16711950549)) (node (lf 70926621122665) (lf 9002839851673342902292) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550627475) (lf 9298086833846011674640) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 138552693194836) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 1098983325056270396) (lf 1843297) (lf 1843297)) (node (lf 14093889000144529899614) (lf 1098969576329019430) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 1105927) (lf 3359023) (lf 9002857882564526833714) (lf 1105927)) (node (lf 11544100996) (lf 6862972514117985091624) (lf 11544100996) (lf 11544100996)) (node (lf 120410416439435) (lf 1044957718224109576) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449976939) (lf 6936741458422261956616) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 3514795) (lf 1098986069003436100) (lf 95118293049477)) (node (lf 1053944579064422538) (lf 116559775957036) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132995624981) (lf 860290894061338662) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846332147) (lf 7231952416195958210572) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981046450943836164) (lf 7822194185559232315408) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 102266796662930) (lf 1490998) (lf 102266796662930) (lf 102266796662930)) (node (lf 138003542139083) (lf 860290894866645042) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712114361) (lf 9002947938064399990804) (lf 16712114361) (lf 16712114361))) (node (node (lf 85835946946058649289785356) (lf 9298275985030361579536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227823600260169882) (lf 123159530176596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 1004413780866187334) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 7231970447087142141994) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 7674728341350577111096) (lf 7305658333200028598407)) (node (lf 127005338443943) (lf 123156577386536) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858267791) (lf 1004403881369075724) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016824881924623630630956) (lf 7453313342881852227592) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745222795) (lf 3342701) (lf 11745222795) (lf 11745222795)) (node (lf 103365704237196) (lf 7822239238048180518958) (lf 103365704237196) (lf 103365704237196)) (node (lf 134704470319301) (lf 1099000915765919782) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389566549) (lf 9002956940865608237068) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237127) (lf 100065222246416) (lf 1237127) (lf 1237127)) (node (lf 11363716799950966112276) (lf 9150666024534118629430) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 51133398294557) (lf 1099000916571226162) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 882796790993518630) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719763613) (lf 8264925057125391384604) (lf 121508719763613) (lf 121508719763613)) (node (lf 8389107741) (lf 136355548954736) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 1004418179583852624) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 891813885987192880) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 756683911430455428) (lf 3342661) (lf 9003002001051137835064) (lf 756683911430455428)) (node (lf 57727112241161) (lf 8265096200508301541416) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595473) (lf 860278798225293332) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194287) (lf 8117513223126915891208) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724190736521) (lf 3375485) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 131953073193006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 1044957720505810986) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147507) (lf 846758097833033748) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416360585) (lf 113259361976336) (lf 12416360585) (lf 12416360585)) (node (lf 9076653868811560468630) (lf 1687630) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053717661) (lf 105015709368376) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672121417788) (lf 9002839861568947552294) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319067) (lf 138548935098396) (lf 1319067) (lf 1319067)) (node (lf 1441222253529661472) (lf 9150593984532266614870) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 15638257863) (lf 1099005867393450088) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 1098981670956531760) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p37414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180431b52438cf619e42e9524187ea05841bb523f832e006a91ec8b911eb23dc47a523b817a07c291cce711c1a06dc70f50d18c0218ca73fc5ed1cfd42e67a490b90986434291bc7a30f561e3a916c6cd245948d60cc80b703d13e5e3ec87909f1f3bd47cb84c31f1d48ce6568def098636f2918cf292142130c847522fa01a3c3c2619024a45b04dc259522b8fb245d490a85d2a453163c3ea85a923020ffa913c6550ba50eee1f983baa44b07fc104818ca447191404285c5054a232c41ec8651079488610382150319487e908921d845608240f6521b825a12d290cc05104dd485e2cc859b095d485630486050f7d484e15483b8a42308ac0c6520f825a12ca906c75b0775482e50683c716dd45d63ec9174a41317d4023861f240f01ac902c8d30fff22cc3ff520382c20df2900c5ff085540568089015089e407a471c60104d520fe34f88e3107d47fe06782ec877b0fcc1de51fd87e61d6c1de51fb833607ba8fcc65501360af28fbc57d091947d63e186db0ef9479611680bd02250bf61fb82fc9da317ac1234ea5a3ca47b2751d1f505863a8c1638ed08587436c1618ea4a3eb3a7c75682cb1d6d3f161678fc4a3e7176c30f51f181e224941878932a3df0be4343c6870d06174a8f6c085054d47ae4be89f5014a2ad241ac2cd106947a62ed840aa3cf0a241bd8270a3cb222c40151e3a3c639140798eaaa3c703d407b8e08a3c32f4c5f0855917b13a6e14282771d35477e71b8e5304f23a228eec7c50ef9476e7af827f201147661f986bf0d860efa8ebc027239d47561f986bf0d860ee28e9c089054d474616e91c6a39f177c20648358bbe19140428027054e20d4206487d916621f28e6c5ed007a09128e5c5eb0de5472601a823ea38f00d412351c58f1a470e27386f49d0f21fc40ac865102939fe01e82429cf339fc74384c11cf147062e485cb0ecd43f630590fca37f04f40e051bd8ce20c4406782eaa377036c08951b98f920ff28dbc58f0fa211dc2d54799817a02dc3cc80550035457e042915ea36b17743ba8664a367463c3eb87bea36316742cd842ea35f08d406551ad81120a9208bcac50cb62f72088c117040604428d5c039048946a606e810ea34f04dc25b47fb8ff621da76ac023003e3b528d2c5e70485468e0118408a3430db487e519f8036440c19d837aa33b0b648cdc035048546660488444a32f06740cc8444a32b241c41f5193916e4646481881aa31f1d5c3aa85d28197036c08a40c7818e0044065518d8122111a8c5c7590aee1e528c4c67106161a7a234c59d01ce11a28c3c0910891128e3ae84a30a9d46162bb83e70f2d460e2c7822922fa16ac8c0c86f117b22fc45e517f871245f61148400a2f700cc093801aa2f31d4c0ca83a0a2ef0fcc3b191758cf21efa8b9c59907e61d943df51718076104a8b7c6eb0f2545b63668137068507ce35e85d30e121bda0f8c1f103fe07ca8acc5c522b219928b5c5f90096107a3fdc8fd0ff545a633f86aaa2cf011c03551658eb61efa8b1c7d90f1d45863b98664a2bf007c07980aaa2bb171c215515b8b8a456646b88fb1185455e3218660a2ab19141668660a2a71dd40bd51518756086a8a7c10701894536204914b8cca451e43c88db91de236a41ad1471069452638b816d06f52226444914791f621d28a2c68d090d450e0dc80aea28305e40b7821aa27f178401484cd0819202e07e89011206202a409c8e110251cde44488fb10051cb639687370f7d44f633e86aaa277080c10082fd0f660df289cc67f05f91abe3ac854e8ccf179c12046638e621d043df45bd80b209ba0bdc6670b7a198a0b8c17b02e2086a354c6a90f4a1aba89bc6430cc944d632a809b088d44ce82d82891f11049e09481270435449e144823e9057449c41544698d1211a2898c3f705f5437e2ce868908d91e660e481d5016e086c09390de8f2f1e5c3d08798a1bf030c00d81c903aa437a892c59d08d120ce16591248fef1fdc419511ba23620d2897c79f0d3e2414471c90711c5220647d88888fcf1f9c440512d800244ae2fb8254a2532204893c8fb1199222e47d88349107220c44551258006448e32282a49143058c10d47ef8fde2282467c5f508391fae3f588cea243187c2e086e091071fac441511f89da104288ec5ed0825446e47d88d6a233199433087c50d3d20b647e882ca177179c2f690baa22f17a444851158bca104a448c4f708290bde1fb82f68fe71fcc4485113905a23f441b511189da1052887c8fb105520e64778838a21b17dc30f510b825a135c0a7510991762036473880ca20f08b405c81eaa20b059c0b5801aa20705a40b2801aa203166406e80d9003612942a7854d0ca2111a87fc15f02ba006a87ec05d04dd1bee095834280e701cc03c801a8deb1bec2e586f494a70e3c1c1838d14a53f1616982c51f8943ee09590f98d860d0a87bc199033a112287ac7a90f4e07340ec821aa1e743cc87a903506a241ca87ac3570692410a879d03b20a60d3484f50f18406082c0f750ef898e12ec83c50ed8b9e0ce413850eb8256006a4a4c32312912d465b6832916a143a687486990d263fea874cffd0d3a429a873d0590d26416a872cb89170e11dc4be50e38f521e9c870c05521bf016410d4959861e0c8c4ac4417806e105a86ec033029d436e16a82d105963a7a86cc22907f9) (ReplayFast.packedGroup 6 0x202443f53438fe220ea3f6c43b111a1fb29a0c61f267f1fac43b533d8f621e5299dc76305620ef2982c3f326094ce6016804f00354cde1058114a66b00c4208529f84524a7a999c0d702254cc60d383baa65f17242e886f6a65b17ac120532b847e090400885c905754c7e157931ea65308ac0f741c383862086410886ea56b1f6c95a5327845607a2992c7d922d14c8e3d692bca643058c288531f866e006a98ec5e70c6d4c6e15491fca633065c0cc801aa62f066c8fe53158f461eac3ca5313815e4c46332930f9012237a986c14103d94c2e1469280a6131c3c3df53078cee1142982c75f07764c0e36387bea60300e412352ffa1ee11b297ec7f310454bee01380aea5f3194c15f52f78ec60ef297ac7590ade1e528ffc039031916ae2b387c70b5546268c491ff04fe03f2979c55322da0eea978c5e908294bbe11487d50b5922862cd88a0a5db051c0a0801aa5d7219446352e9918a4b9e4538504a5cb036c96652e3806e1042970c2f705fa1a0c15e52df80fa08c496692dd84220632156c2ad0cad4b6e881837ca5b3035422952d7813e4b3296ac2330b714b4e3b28552a5a302ec05a801aa59f1c140ac8504a59b01f4965c23102194b260b0837aa58f0c3406792c2a58b00cc06152c387fe4aa407d52bf8ebe4afa960c0d902294afe0cf833d077d4af61549130a577033410d4537832a14da95cc05104d91dfe3bf85aaa56f180413652b5845e15f42dc52b3833a1542958c60b08594abe115814903d54ab695288bd90de22f42d652ab8fa60ffa954c80f10dd4a9e06d9130a54b1f541ff52a3805e09128c9d19303854a8606d928aa53f1f541ff929da30216aa94dc5e30c6d4a66472869ea52f024406448eb90e223aa94ac7e510e94a4e01791aca52305d410d528f809e01fa946c0db05524a2e33f9130a5131a24898528781b601fa942c5ff0c6d49ae0c58110a49f0b748e452138bca103a3bfc77f240723b445b51ef90de22f47c551e990fa208a41ec83d1049479e01c91ad8bce09128cfcfeb1f423f7441a8eaa809f0134027821aa2ff1fc441151758cfa1ab28b7c02f047d45862608f00a2bf381c72982cd1c7544ee75a902d059a3eaa890c67f05f1440609b86cd068924460078017029d1e660198798921f035c88042f587ee0bd2486d1e704d9242e1fa919e92131764890490787ea480a482c3f723dd0b0e16782c2920717748b0490187e649aa47ec599249d14d62c8853491f7008c8f448f78eae45d2477c3f72425239e32591ac917f0b348af48b3840a44ea44bc7d522fd21ce3eb916e8b57163c2d545378b2214da228c59508a1206e439881a90e321cc438486390e6218a42dc87310b52146439885083fb22fc0fe4821917e2082432c8bf112d203e45f880e82b721940ad400d90ca0032404c8651011200643288008fe322cc3f848079166201a472c8e711c9225647388949087239c421484f91ee213a453c8f7114d23b64818900915b240c45648a39206228a42fc90310bd2136481884c9187241c46147f5920e1fd2455c9071155224e483889290bb241c42e4853920e214a470c8e111d922c647088b0915f23bc457489b91de226a446c8ef111921264778848900b23bc402484791fa211a413c8fb104d1f9647d87e4913b23ec44e479f921a1e7a465c9110f3d2326484879e918f243c3cf48c592161e7a461c9050f3d171646385c4905323142e2482791861712412c8cb0b89208e46485c483fb209c0fe481b905207f240bc82503f91fd641181fc82b7205c0ad400d8fea00323f8c7f100191fb63f6800c8fd31fa400647e58fca00320e0c2230b1e16ac45b8903103606440e089010e9a1df445a890710ba0d4c1d045018b261402281c5930a0514162c9850488ab165422a44538b2a114a2d4c58f0b5116962c785a48b4f163c2d34f8b84523e2a92cc28b24b149561469254a4970fcc92546af8b321aba906c3f32419468630591a0a36f089c8db517d8faa45f28e9c64b23a5469e36691a6a2bb014c8ae44a38b32128a89cc3f722714a0e01b8412a223179488851278072449a88fc03b223d0be61fb82f885ff0fdc17f446d8b3a11b22a5c5990a95119e2ce846688cb1674232446b8b3a11aa1bcc3f506f10df61fa837c86ff0fd41bf43bf87e60efa1dcc3f307710ede1f983b68a23166c288437787ea0dda1bdc3f506f5154e2cc85528a9f16642a7454d8b3215322a8c5990aa116e62cb85b8a4bb0e5c92e52818bd646aa8a4c3f52291445601b9114a4ff00ec88b527d8bc61bca93dc11500aa09b217dc26904de181417d52798ac648a293bc1cb043549d6014840aa4e713bc37a52718b9e1bca454c8bf1151215e47b8856a4df015410d526d8cfe1a9a935c2a9076d49a61188114a4cf066c0f44f8f84d209ac00785c704893bb67768f8ea4cb015492f826ca4c71824300874685eb1efc17a821aa4c30174305842ea4bf038c06f801aa4bb0fd4386816106f53e2e2c787d50b513bbe7848ff9036e3aca776ceed1dde13347c54eed898a1304776525b87ee036c89c5259805e486492bc5c70485495630091a5001e09ba929c191038142c626290b0a4a3133426290b2a49f069406b821aa45308a49144535832a1d4c2488534a49b08c40c6524b8eb60ee22d6c58f0b5949260188414a48f166c2cb8526a48b)) (q (ReplayFast.packedGroup 6 0xa9c14b888b19aa235c9fd42e5854600741f983f5048e172c2f585ed0682330c65b802700524fcc6268c7f03c20fa2151c2a318fe0b946688cbe85cb0a8c9ff82e50f620fcc3d482dd23a20fa42f58cc983ce1e3a172ccb319b231fc9ea87bb042e1ea41028c4d05a6332465d8295052e305c0868cd50d4e03c434a894105ae0f9c1728cae981b084c102818c85cb31346598cd918fe4f5460683f30f76085c3d4820507ea0fdc6648cbb052a0a5c60b810d19aa1a9c078869512ee255c48f896703220b9409e8221065221644d08517134d4ffe1518cd918fe4f541f983ed07d606ac16082d705ba32bc6598c4d0c8a4f8440488df199232ec14b8cd527f7175c9fcc6950cc133261f983f506960d646644cd187e60fd41ad834f1993337465b88918d860d02151ccd9054633741fa83f326ca32dc44882a319ba177466883f507e64d9465b83ed07d21da41608cc905ba32bc6598c4d0c8a021433288d711ba222c40382a5061a02aa9fac8d70cbd334615183f507e64d9465b87b10f5233449f981e50f1e0faa668ccd907ea0fcc9b28cb70546332465793d504720b040d58cdd0c8a4fcc8e881e5189a33440428903261e02ba9f9c89119b9332666e82d711230d4465f42a387ea0fcc9b28cb700720fdc2f58247058222441518cc903564fd49fc8caf05b231340578081010e4fca9fcccbf0356336416087b107e61ea41cf93e1189a078c66887950ef22dc29f0c085015d0a8e66c8891007217ac12382c1097213dc66185df239e21d443c888b11b60a8c8e882d7189a32bc042864527c133269ea93f90732060466453f999b20fcc01c814f00320fdc2f586f70ba20afc65786450dea1da412382c124fe330c9fbc5df2299332639d829c91233364448880911be200c44582a3997e00e42f5824705820fd41f99365196e332462682d9196632bc1cf864505464fec9fc8cd10ef24fda9fcc3f507e64d9465b84f527f14fee3b493f7861e05ea664ccbf007217ac12382c107ea0fcc9b28cb727ee33449fd8caf199213d49ff940099930fcc1fb863d0c860afc04d8cc8a8030fd41f9936527f232da9ffc7690cca49fc2ef8cc2a7fb1da437c53fb873e19148f653f9a7aa1bd41cc834919754fde04f87b107e61ea4102820d07ea15540de877903de1e544f5832913e5224640488df007217ac12382c107e60b5c66c8caf0c8a4fdc1f68769112219929fbc0390bd6091c66c880910fe0f9c9fb86f5097213dc8e78cc2a7ef00e42f5824705ae32bc1608cd90c8a202446f93f70cc222462ef889119854fde65986950e7633529fac3f307ee06ac0f08c4d015e02040428087195e4fce6648655057d4fc62f186f6a7df078c86e53ed811e0ada198c331104d4fae2fa93e9808e107a9f3c5e924914f962fa91f2a7c7141c88bc5ff085900b60169116a7c30fcc33280af27bf1da40d583eca7bb4f5c1cd53db8062104a9ecc6c124354f5e3d487b703061d1a9ead3cf196e4f5466e8353069a31fc0c18cbaa7ab4f3c65b83f5250231fc1a58cbb0e7e0e6a9e9c02f27a317ac12253cf87e60fd41a0833f279b172c9e5c01304894f261fa83f7278f014413453c587aa46e29e1c74d11854f061e481590e0a0ca41c183692372214c4334b938fa6089419192c292ff4f044bf8b9308ea260a4bfc47708e225fa9e0c985172a11cc5d253bf8b9e10ac255c4ab0a214ef63ee862f0d4d4c0e3659302a77716bc242534d8036497c9a653b98bd24a0a9dbc7e1046a12042dc53b58f461ecc35353b3844e03449b385aca7630114011806b0ff6101a9d7c1a70eca153a901c7c724054eb606b80d900354eae0cc8197275301dc038801aa5534aa420053a787c647f29d2c71506fd4e8e3d290e305f90dae382815906d5218642b88609193217c46453a18ab22f529cfd393003545ee047917aa73b023c064539b8ac2157c5fd51938446064c2ad91930b51045e08b8bd8a73305b428853978e021c929cac19703d14e4e09a813104354e462368482a71f196c564538d801e0054064538b8c561aa29c4c3f30336086a9c3c19b07794e163d086aa97cf2f9c23989a2a5cf056438292e710d54e0e34480e708d54d560ac9354a54b0a841e28753032a4a941d1885f10d14d069a08408a62f0f9498b538184524a9229bc7530a6d4dfe0cd920ca6fb0e0c4b451bf8d861bda8c4c57d045e47ea31dc1930abe46fa31cc6390b8e18ea40fc671019e206440f9195101a23948c4537ba21203ea98dc19b263521660ac870503fa21641b4537981c6099417e53778286052c00d536da6da068419f5375808a095a9b9c14903d94d5e3449356a6db45b49b68340a6e3172c8e8536f8ca60af29b6c6cb0a9d4dae17b82b322054da619b925ea6cf114444ac895117545e61949178a6c705649b1536582560cfa901c5a924061df29b1c5930e0a0ca49b0c36926bf216c465535d81a2033c58b535b896e13e23bfc7c70efd4d6692f82fca6af039c17e4841854246f442083a2a6ab1c141b448998dbe04f47a4481b903622629a9c1a104354d462a8820b22494d3e3d187a52695210642f88408383159c0e0534d855644c20a8c85d0fea0e840a8832706f520a63f58828a5fb4bf421d534b84b60bf4108837ca233200c403882711ba19b488c85f311854a260739288a69310249a3c0ab268b) (q (ReplayFast.packedGroup 6 0xfcc1fa83f7286650d4620833f06824f3c00c86b10ba2172c15f8c0f283a32ac63d8ded1a0a474426186451b3e0d546c18295052e311463b8dfc981f50cc1fa83f30682172c6078359189247441ab8c90981f0fcc1fa833f0682172c2e883f700320afc9e78c41286a50cc01687b10f761ea46078c49191a320c8e882970f2232446438ca30d4e1dd417186951669303e1f983f5067e0d042e585d107ee006415f86b1279e3104a228c0f18c647441ad8d86981f133460791d1194d303e0168c5d18a20a5414b8645181e31dc6394ca7899a00b41ad8d6119da0a5414b86451852365c63bc8fb0bee47a2620d4351c0250cc6db8ca718ee133462083591afd340616c82e4988300b41f983f506824f3c2e88273052a0a5ca0d8c411bf234cc680804511f617dc1718875221e0952a22d4450bc217746db544587e60fd4a0e85df11223802a21c6450cc1510600a80c4a87f004c00c80c2a87710348a38660a86f1aac31c543587e60fd4448541d864e5072a19c3f307ea4d92a0dc3f307ee506aa18c645120550ae295843a9b97011c6e554298bea1a4c30e5421815e158489b52a58bea4a92a0fc0692817481430e52a58d3a18726e5c44f0839362e18092a49aeb35d4011801f18c535d66168027181d35a62fa861c9a93237440394189107220c21c4d199076201c9f043338d8212ca016c02d07ea0fdc199828d11c533662e882be99a31cec3184c31a2ce304e3fd840a967302140438cf12822369a4bbc02308161fec034433587ea0fdc471829105263032199d145005a33641fa83f7286250cc1998b39058225dc6098273051230946b4941f0bea011c69d8c310fce107c27d83350c7a17342e8882704e21ad435d80171b0635d4633c4d509650cd666c8d69184a011c3f3841f09f6359401183f507ee33446c18335010200543f28271024a173c6ba9421023a323219acd690fce1074226888b07e60fdc15f8c67088e33a44138d6d0112474c19a87e499a333646b48c25008e1f9c20f8d6500461ad46688c8d104e319c27d8c2519b235a40238d6500460fd41fb8081002a006413885cf0fca04946ba84d7096530c64668c3099a31ad408e84cd081621d43f388270fca0204633c3f307ee0afc6b48ce9083a192c22684471ad93086325883d23a525de1fa83f712ee3e3a5a8c2870046501a4bbd4310666507c4bb8c21183a0fcc3dd87a907ea1a9c620869516a125de59c941f19b250c419987bb042e1ea41028cd11a3235243538dcb0d2a362c0868c6701e225da6c5c2dd1b1525de1f983f512ee0ca44b34d8b8692362a668ccd1004650cc139940aa84f008c90451118e424822668cb39066650c466c8da3185a011c1438c1322223454a0f88d31a8a1ffc6688c6323ff007ca134cd185ba0d246c34c1387ea0fdc7c74b39866650cca188cd919a2304c13982891672368c61680472222234c3ff91ff003a01aa8ffccf11a2a35943dd87a90f6e3b446dd87470e4236dc3538695058e2b52888ccd91b4617d468a82732866187434a8db6967333648888c1305122ce4011827307ea0fdc8ff916700d601bc01f80f104e2319c92bc5c7238d47fe01191671a31304e1fa83f704d2003c92b4b39a862309459c85eb048e50c401c8c13283e0d2c6104b39a86230941098205188a50a48ff943528622ce492b827323e6234c43e840b099a50aaa1ad431003a00a4a15cc13048e172ca15834d1841495e1fa83f724ae09aa888c80111aa50c4a1d801d004600a459c8c13224e3094768942923e60a0c60e4dc7a3fe091a618cd7f1ad217d46184c3d84e601aa199cdf9286636cca1a8cfd19b2371ca188c3d008e008c1fa83f7287e50dc139826904d6444400a85cd0bde355c1998dd7088e113420e87e7282950fea198db3286230f4a1ec02328772004a1cc87f081150de66c8dc7286230f4023802300d550d666c8dc7286230f402380232822375c6fc8643081221fc43c880111b6334416082d90cc231cc696831f284d33461f983f507ee0ae466882b6a86750cc6d985df1bf150ce2eb85db1b6d50c614593c8a85f0c34516542d8b5e1222a15c3f307ea04ac1a35429988a1c84612542781e201a2a12c5d10de5508e07887e51006029aa10c12d09c612ca9eec3f527b944461f983f507ee09a413580172221507e1f983f507ee0d0419f85cf002e09c2a0ec3f307ea36ec4488d44a837023c15f5419810a02aaa0bc5af0919505643a8408986350346864b3999b20fd41fb85ef0bea09c40288c30866719141f983f50112102443a88270fca0cd41998b38a827011ca02541187e60fdca07c65501360afaa06c6950c39502e0239409a346501e43f880100d550163ff806aa28b17b48a254038c8a209aa00c64b08714ffe14491aaa7e7004c20a53ed929a0c3c4c953d58b9a111a8a2c03d082544462e7834699bb1134075914499b30fd41fb8cd58c1601741384cd18b9a00541384cc3802a030a65fc053085932ee2f4840e996f004415f4cb38bd213c420b4caf87e60fd463fc1370d9a0d1a626c03b2221305e23f811485cb0fcc1fb93ec854700f4208402d87e60fd49ea82a305ca313400f8027004a305c6618c7f052a4d9465d8cb7069a00b466e42e585ca0b0465982a300064f541f983f505b20b7466c8caf197e19146688c7f26ca32dc1a4839f1976) (ReplayFast.packedGroup 6 0x1674214803f001952be21c859b0b32469c26d8d5906a637faa42c4e908714c4e02991b09bc710e425c8dfb17ee36d48e7802917cb13a465244398b3616649898de3290a2f94a5784391bd2469ca4e94991ab237fc1a98ca4887337ec5fb8db51722126424b94c1187e10e443a91cf0052060465244399bf62fdc6da85df09ee376432188810872113c6e48053236217bc41354c19bf62fdc6da85df09ee3764321859b0b3a008c8d18875110210e42278dc924c2335c02287e4a95f521427b8dd90b3a10d45c754859bf62fdc6da85df09ee37643218b91295e52146528dff293237a42488181187e008c8d194d310ea21fc44088010876001c035531388de4c4aa42c4cd0982530465253139bf62fdc6da8b910f5e1e9c2cb85990b02160c0d5931318ea078c0f38ca50f2200a4a57949d239e2ef46f4887f09325212989c5990b2e160c2c085551bf62fdc6da85df09ee37643218087004e4c4c16a82d31b32079465294af253e2efa5fbc4f71bb237ec3218b910f5e1e9c2cb8599249237fc2ee93f31bd253645fb8555299e1244a6d8c75010e4cd42c08583177e30fc3c8801f07824c4c1699228a9b71ebc3d385970b3216042c181e70f21533ea6c93f31bd249246ff87a70f6a53242628ca517e3060c3a3924697cb16742cc8be50b2e2fc43dc87a71bc61a94a674bf7a9b24fcc6f492491bfe37ec27b8dd90f5e1e9c2cc8df10f1e12f4295877317ed53669f98de9249237fc27b8dd91bf61ebc3d3859909ca37c43c7852b0ee62f5a9f9c4d30b32166c25892170b964fca924c5e909d6492493f94d7a442535639f9246a9a709cc94054d18b361674a4954cf88e22fcaa64c599172d52ee27394c89afb062c1ac8d7ca863173c1a144e189c252628a5c03d048d13de27b8b1f1bd134c61669430963f166c2cc859d088a110c00c85d1096d13de2cc859d09ee466463a44f7a98e2e443de87b9043208543d387b50b321674a5d8ca51bf6452c6f894cf09ee34c489886a7163e1dcc6ff85eb25021bd437c83990b9e1744361818108960a7400a890c963f2c7c2488c0529030c3c5954b1f97fa0c3c58f4b758256240e1df83ec89ef33fc3d78597041e16640a484f71b320ef43bc83c316e913de0a482cd0c8a13dc6ff890311ae222ca40945c89ef052425c84f71b6a520441a54cfa97632948a587af0f4e1e543c794ad07ce13bca66c219298e1ee489892810bd600e43de82150f6a16642ce814f0032005c095844b0b9a174448686f70732060414e514ba97632942cb8599299a0794a6785830ed212e4279914b1b69533e2cb85990b0d53366fd94c719fe0b343228d99299a532425c84f309ea36d46ff91d7228e46d2a66d4c7013e1ebc3d3879129970b7ca5653138ed237ec0d59312a993165c2cc8580a98f16642ce809b0caa112aa62c78d0b09530e3618344a97737ec09d94bb298636d4a6294c709ca52faa63cdff013e1ebc3d38207041e37c40f5878f0ee6283aa62c4eb297d530e012811f09863a1c8eb54bb8b2e16640d581b9036e37c46cc94bb1bfe1e342c354bb837237c40d584c5298606e46f881ab0b2e16642c1914b2975530e2cb85990ed2161aa60d4991bd152fe2cc859d088a110c00885c9082952f647a8728a97713946da54b98bd6471aa5bc3a507d552d62cd8599234d52ce2cd85990b3a109c21485cd002a112aa58c3a507d1452e2cc859d2332110c89a8c750c7a33fc6fd82cd0bbe452c8eb4bcf8b3616645e38559179d52b601c8ed09d0f3a1c09f4b91972252ae3dc87a70d4d2e462cb859b179252b42cd859d1722165c2ce94aaa95f13342618dff293a37a23fec8050ff952b62cd8bcaa957120c6f154a987ce1e5294cd299080123263a988c922f12e462388b90a5334a6443654a781d6122aa52c429084e003c2e38412a947166c2cc86b10d6631bca50c12d096d52662cd85992931527e25c84cd098631f4637949d8d82485aa4dc1e90b05526609684b0a92f07942c24ded8c3a37b4034549598d24984627549380a610a2a48c5db0b3616749f28c6924c24434627548f8eca069c1de548d8c8650ee2ef943aa563017495851658fb24592a45c39306f952262db810b0915521e99f861c98cf4e4c633540d850a5032a42c815027d4d8602582548ceb095412b86750e064d82a15c0872855217e42f83a0a907170c24f5481873a0fb2a3fc7b30d4951f624e8009083d456e8ad9464a8f7123c2aa854b28f314ac5de54778caa1122a3ac5af09053376321945f28e23374330547381e251c604380aaa8df06240bb821aa8db16040ce858aa8d716042c59469833a154aa33c0f1015551963498660a8c70e941a254618bea011c20e545f810e190c21c4dcb8bea372aa2ec645059a47b2a2dc36d04dd51662fb9374a8af17d430f5455905a1fa2a29c36d068545fe321917ea7331c5c9cc54518b92171c22b842b002a111a8c4c3e52311212615781a3076d20be12a8325109220baa27c033029e513600c80c8a8970d9c62e544999061c92a23c0190189511639f91c4a83b0b6c172541b86ce35fa700c1250d76127a6fec2e519e137b618882549b0719143324cc9808a01aa653c73f0ded320e43888f896eb2dd45bd855b13e531de1f687690cc9314602f801a989314ac24f47f78fee21fa620ccc907d1303ea228caf005a)))) (q (q (ReplayFast.packedGroup 6 0x9fc00f8087081221d443f8877221e220440087eb04ae095421d843700d2187c30e870301aa19c432480f30e3e4bac22940498872137c0698ca1193611546568ca1192e131c2ec8027081a21d44408087013e081c10781eb00920486090843a809317c426385d9004e103443d88e110fe202443a87e7010e166c2c685990a5614c464f91a719161ad427f871d0e3e209c3238433118e22a433985010a06012420e46738b2e166c2ce8be90ab628422f8c59b0b3a17dc2fa8c8124c2326227fc6b50dc21da43bb8561192602bc16083f0893727f42ad8ba688ab16649f98c9f0a562e120fcc59b0b3a5292090c6431951034e26f80d309da285a069c7d109be10e45c885f10bb6009c06981211ba6377425d86b3081a21d441381238b3616742fb85f5199649846df4121804e10e42ed8b910b3616740918def0242131c47d887f100206d48b38dc324c24ec466741b5850a349a091c027097650ac444840c82432e44a6440d39722034c6e986431bd5034e2e185bf0fa2137c2f880270872176c2c684bb081a21d443f889d10124ba46ee8181186a034c700849b093e002c00481210246372433981f9199611540da84ff01da25dc05582870582449c6b744ff903611420dac027036a03bc0544455813e0864103846f01e6043c4be41f990ea443c013827f28b209543b58b5101aa2162069c0270bb612ec20688750fce166c2ce80d328c236fc9308ccb04fe4ec2069c58d290a19cc297874f004e176c25d840d10f6238443f880910ea22743f385c30ab21b8438e871f1186231c45a886501a61154a5084ff28f9034e0fc80d328f616b2a50c86503fa168c22854858b2e2e1aa3ec5c30b7e51f220dc49908361f92a3dc0270ab611cc05452e98fa2227e295888f8b322e122f8c4391b5236f42f887210306359a3fec59b0b3a17dc2fa876f998a49846d2476b836a03bc3fe80a88be336f45c88daf0872021c2ec84bd0a561acc2c6889f0936127c0aa947b2856223c3f988e110461b842f885f30bea1dac3b792e8913f227c446843b28f7190c6dc51198b36167466f92611b9d2f2e2cd859929411f4626f87d1087237dc5e584ed1b62176425c840d10ee1fac88c8721030635e2a10c5970b3a25dc30e914b81d61a342445119887223942ec861f030230ec5f8c2851a552f2e01384ed1b611f463e88027003e36c499a8c3a8fa337540438df7087252646f385d90b36166488f81811b6230ec26091a317762ef43e88874942f1e9c3da8bf091cb166c2ce85f70bea14ce66992611b89137e21c84df142e49fc8a5947b0a6636c23e8c4990fca16946e28047030230ea2d2c03f0b3616742144533804e10e42ed949d1bce021c2cd85990b3a14cc5dd8bbd1762103424b8499086621d43f28827007e106ca584533a842009c21c85db293a379c04387b90f4e165c2cd8df3290a14cc2488495179216943538bca8b4b190c2cb858d0b3a1a3434987d10d2a37842d28489116a22ec07588e5223251c2a42c6430bb610ec4409414a8f7452c3d794d30bb651eca6794849bff165c2cc855f1bfd533e01385db010e165c2cc840910fe2024a1094cf1bfe02baa42d49d290a37aaa3dc4bb28f5534ea4e809f0f5e165c103820f0b3236bc295947b17a2158c2b28bd7140e07bc1f394aca99f021ca4e852b0abe36bca1085db2873009c0578809287153260c08c38a29752746e98dd51b5212ec3d787a70b2e1664a108bbd177e2afc2ac855b178a52a45014a17a93a027c103820f0b32328464d81eb193e14ac8a58a170976325c9f3d3e729ad452e64d8ca1293a327c29587af28f6165c2cc8dff8aca2f4226fc4ef1942326c6548087097210e42cd85990bae190c8a58c9f09be1b0464b84b7004e1034009887510fe21e4440880911b610ec6ff82c11da1452e32184b9087250ac440887511ae475c64b85e929920b048a554c98c86175ca60d3f919115216013840d10ea21fc43c88811012236ca4254b18bde46c46e254af8d86526e0958344a90b021c321843b1bfe508616094ac9bff021ca104dfb852a4a8a6f8c5eb1bd300bc1234de3a7c24d148e74dd98b3216748cc4dc98b3216745d947238e46231647a88c48ffb1ff40344db59966165c103820f0b3249fca4d4d998f1a16026bec04b0bf210726acc107090933fe27294da994b1ee43d385970b3a1a9c24144d98b36166426c8c758962485c00b8bf78b9e46c240bd23d0e511fbe453881689ef003c214443989ee37646fd864317ee36d421c8df11afa37a429584bb0fde31d46ff86b3093e002c002843b1112473a3f7c643113e1fbc446887b0876000c8e74c7598ea32945fb8db5087237c46be8de9097613dc6ec852b09de532263acbf71b6a10e46f88d7d1bd212ec27b8dd90a5637ec3218029023e473c43a887f1102227440a942b0876380409f8c75011235640d581bb19fe366416d94b09afb10e46f88dfb17ee36d42cd8599234e35645c88ca50052132408e91cf10fe205409f81b903760d4c63a8d991bfe2f9616e94b89723135ca4c443988722f9427b8dd91722022467f808718ea020421c84e71bfe0d4c1ad8d591b320b741d291d1187f172415e4b918872139c6f1887f17ee36d4a428ca500522e4427b8dd91bf6190c43a8881087652bc6f484991bfe35f461f94c11b92011c00654c18b36) (ReplayFast.packedGroup 6 0x191416685f10bae009c09187d08c23328432282cd0be2175c25c8611195a13ac64b91d710f2236ca6046118c8a0b3440d8773192e134c37f8c9e89db136ca4e4123a29a1ac49fe40a7887219cc02484ed024610cca6380a70c22191c3b88cf88c8f531c359871f0ee2341a308c4330f5e083c6d786b30d7636f46a38437077a52ba053c4330bae531c2cb85990b3a184467987fd1b5e0214166864509d2191c8ad880311ae36ac0c085810b0630bc3b481ab003e197c8a580a68c23175ca6380270ee21844274871b0302060c2048c1b19d621fc39082871002341c8b3806b0bd61bdc67a803f17ed1c7e04f871e8ee3009c2eb84e909bf102432282cd010a009c26f46118bae027c27486110e3e341a3b5d33f23e518462198cf90b2e166426091d710f6238437087690eea16140f28cee824713b421c85d7298e18440918cfb19e62e4467c84bb23ae21ec43b88e10fd61dc4359876a8ee3531c21c8d07250209cc9f294b319e91dae3b986e08d1f0e7441a4123859a13b421c85d7298e2e44347882f0ed636bc32388d70246345a3b5c43909da2e44347882f0c8a0b342eb80270ee21f44358876b1bde12ec35d88351abe0e74a4d476b8bd613bc3b586f8905f531c21c87bd0f72086410a87b50b3216742f785f70bea44642f584ef0ed61be42e886c3089600548d88cc7226224323e8c0270c8a0b342e2882722b2201443a93e10ad2475a3b8c039087216642ce88e51bee17ac277876b0df21ac42e885c50896201400c93e10356053a347c6450bae1a3c40d88e51bce13043b6c6b323d2475a347c645059a175c6d787fd0eda36c2308c4ed0872175ca63871b17221a3c3088cf31b5e1ff46d88dbd059a19143b6c7730dff1acc8ac4611a98e10c43088d070e42060c675468f89de1dac37a4611804e0b3441787d10c8a0b3404280270bae165c2c685990b3a453430884090ee21db437f887510fe21e4445880911b60a949f0941928ca19842b08567019e1a3c5f592eb260d1f463e88df6905f0b340138b911036379c35986109037131c698914723ad1f46322871b0bae453430887690d62472a308c6450bae102443a8879104e236c30886608eff1b745fe4673809210e465486730bb613b46dc476ba95a1ebc3d3879507ce5332339c439009232a458f8deb298e340c33a85990b3a110c31e85c909da36e4013867328291c7e21b94ca8ce719cc38ec2c1260113b627694be8da70b8c41746758b3616742fb85f508a519ce445882723da1aec359839d1aba52bc701464990fe2024a0c46478c8a222c413945d0d761acc1ce8d47295e36f224ac4831939048e6dc8cf3015319149fc4049809202a4091801f004e13a424a8db9266a310a24ac433004e007c21c87b90f4e1a9c2748647092a007420846479b5e4cd461c44958bae009c001859b1b52345c3fe86430d2a0b4c9fc88d71102209c21d86b3092e12546de84f517d9048e02480a902461b442748a168a63120c6e844ff889e35f2278c40d268a02ba091c1230152012421c8d351bb6380c043803909ea52b416084111b7213c40c08c4289e3176c22ac0f12691048e054804908721ee43d386a70246115425c84f309ea377469c8dbd0d2a0b4ca4644558bae115427886951a7252b401c82c1082214042048d1689e3190c04385d7007213c469c84371da2344c160866111ba201c1e980ae89e3190c04385d70b2e166416993f911ba201c29844558866027c10c859b040e16646e98d1f1bba1a5421b92811b1e0fe46b78295021a30d4078845482471ee43d386a70872175c02480a9086613c427f86471ba6048c68f86b300721a542088da909822b34206887510f2209c46d864502f633dc3ba82d71b1d191e21c85d70b2e166432186471012237c33291b527f21da4a4b8d128c8f021c2cb85990a6302bc0d585828a03190c04384df8b2e166443f88791012137a27fc4f1015201242cb859905a60b5468981e50b0513c602484e90151137e46d80af0cca06ac3b4858489b317dc022827f04a911564d089af0922269a229cdcd24c2336a21bc1e50b2e166427a94c488671374a4c40d584521f548f784008153326c06a80a8883b0b4c64440d5994a0352090c5970b3213c46cc8db481ab3274227859d16fd02a60549145192d02a60248c9b015210e42f885db004e0484204887d1952190c20e88230ed21ac490b8c9f092a0352090c4391932009c2ed859d0b36498464085f10972103443b87eb0242534460a804512ee50840798c9c883b21e446d85db0c86054e069865c824309e464440d5887217c401385db081a21f441186b110f2236c43b87eb01a6197430c86d30e36472c65640d38d2a3222054cc99010e155404f84390b2e081c10785990b3a03540d581e90782048464b85db004e034c25c857f081a2f445d98bd710ea21fc4408809087602a4321864908e6089c3bf40d39932081c107809f01aa07a40908c970872034ca688c1481a7009c2ed859d0b3632649308c81010e17c42c6827f008a034c2048cad10ea21dca4e910f11021f943f58c9f04ae10ec0a981250c3e18745a886490f9619d2090c087087217c42cb859909b2327c27285810f1a32a465685d70c861acc97e40d58872326404394d1182a007c06a8c970bb6102443a8881024103562cb859909ca160a069c5d9008a)) (q (ReplayFast.packedGroup 6 0x6ac0c980410c2a1b843b485610b0e2392297c59b0b3a2362282c5f70bea141426a88c709ce23942e084b91652060c2f8811f15a61ff401185bb081621d444e849f0a5e127443f8801102a1cfc2f985970b1a04fc0d580410c2a126a282c5f50bee2ca40c185f10e7e2b4c3fe80230be616ec2e085bf0b1a527437a88c70ed2130c08f840b10ea21fc43c889d102a200446d849d093e04fc0c9804104e6184c2f582410582197c33a404180de01ac10f804300821fbc2824b298c1e034c577c06111512b4e2fa85f715a620a45779119163f13ac65d4aef8c1e0d640694ad38bde21642fa85f7198e285e14491cc942313342619119293a231a147ccc7051e0144a2d49af8dd60fc24bfcd8d24c2330246ec1e30b0523666a592611971231e2cd859d199e49846e148a982764882444c5ed2505221e145921889e704ec27948598b361674213482f8b3616746199261183120a62cd859d1ad6498465e47718b361674a4a476da21e1fe238fc08f0575186640088868b8b12eca3c441f8b321674048844a82a7326ca638c8481a713cc21c841f01a632a42f580350f721ebc3d3820f048e474416c8c9319121a9c1de869507862db2069c4f3195213cc0a980d3192d054e20f8cff02a5034e279859d083e166465691991936190c38f84390bb217c430c80d30b891866279841f195a1c7c21c85d90b3a16648cc8c9b0c8617c406988290c3117162e2882311b621f432e86d908091c7e2cd85990d661ad464f91a719151bfe274858289e7054c20f81e30b2e166427985828d77165c2ce86ff12fe37946e88d4f1b82190c35d85f522b11bfe2ce8deb1bbe374c6e186930c8f113c5ca44f389d2054a20fc1530092107c62544938d2a315a20fc183087231e42eb82150f4e1ed462f841f06fa313c2fb827d09261d1c63e872129461bfc2798c652922191c46646ff892631f42198c6f00721bfc5aa836718b604ac0a781e506ae318237fc4c108223192249c43721f631841a48c5a883f16742cd926118d2317c63c84390f721e9c3da8c5705061a9c34a841f05164a043a38c7d0e422a3220fcc570d2a17d42eb8c11008e503446687e7083e124c323c4df18a6531c63586118c86209a249c43318de16643598c7d092e124c27a8bf289bf175ca014153809210e43d787a70b36083c2ce815309be1da43c787950bd64a04a5682d723a209cc16093a718a631e462b94af0c8a175c34a8c5b0cbe235c46c910f0fd6060c62f8611189e49841458c69182217d4a0646118bee0b8c1b3825289bf054c02484390f721ebc10c87a70b2e083c2cc84df0c221dc4323882f05b21a9c89883bd0dfe1db42f594af27fe1c7c6f98cdb1a6a36746818d5d05c60e7c577855915e11c7e10787af077a08643dc91310e3e34ac6aa8d9519f6334c34a839f05c62bca38fc2190f7244c42cb85990ef2344c660871f19dd20be01c8ed1105d1dc621c87b904321e9c2cb859918e231e43b9877918fa31842f594ad05ae4ffc8988c530d4e315c627871f85c61a5459485591659184621c87b9043208543d387b50e3e0df43088c7118f2317c62787730ef231f463094ad21f60b5c62d913118a61a9c62b836705c61a5457246118f6a1e9c30888590e8e17ac0c087708c2300e47688611105d216616e86ff24e61db2417c6ff0edb380c3b68df68ee31c7c01c829d0dfe4a041218e031bee0b743b6c7791b411c7e38f92730f721e9c94086a7051609cca5685eb0b3a166c930803908721ef410c82150b2e1ed438d84ef0df2173c36184150eda0b64898890d002e437405e848321ca36ac61b8dc10bb6509a3b6cc7918ca304463485d7284d1c7e37f8c7d1c0637dc3bc86471b411bfe37f87730eee31e43238d9c8dff31c46f987751b2a191e16e861183c20fc2270c343077d137e0a9804908721ee43d787a7041e1a9c26f86110c8e13846388df305ba0b6434a8d95077a0f0c5be46478f7208642cc8c050d2a31e416c91312901138630882c10b361664323869518f219d416e82d91bb236746818ddb0ce6469c2708bcb1aba36e4358839f0bb63082308c2c10b32167462b8d351a560b7416c85d71a26338c30891991a3d184632291370112235c445888123a610ec1cf852b1a1652d469344df8f721e9c353803908721ed476884df0e8e184469c8d0f0e422f8a308c6110d2a380c6c0872106322b62308c6110c8f165c2cc91e08c2337cc6958df71af21a543908c0a89bf00e476887b90432449c980823f05fa17542e485cb0bda09cc14a8bcb09be37cc6958df719a636c461d8de70d2a01142608ad7166a0c0c4bb44df84321ee417e85970b32167422184df0c8e1844339cddb0a5637aa323cad3180a0c1459544df8b32347c26f8d2682a7012421c87af0f4e166c2cc859d189617c46548ca10bae191c656878f0ee6466464d864317ae14ac64f91a719161ad42e288db02a5191e6508ca90092312c21c87b90f5e1e9c2cb859929720b743ca8c890d4e184634a91e089bf14ac5eb41239052186a053c4d52939012602494c7087219cc2eb80a70be23214322812309be12e426884e709ca327c656876d192d137ea638c850bae52fc64b802709bd048e0538049298e32143398439194218440918cad1036191a091c4390ce6029c02494c7190a184465081230c8f52fc64b41238bd6) (q (ReplayFast.packedGroup 6 0xefc48683ed0b9a1da422584830d751ae616b91308a031b0c1b683430682005c2804675836a183c27e80d3023e114c39f804904e6125c1c286750052176c205887f102a141409f86b91a260a1461546b9836e0d3c62d44fd8ee2012624b828f0bb60e14307804901a61414229802918623042024c38509fa1dbc3078aef009113f614780410bb6183c024802508a6102c43b87eb0c3e18743e5887f1012200443a889d110206d408f813b092e1b441c28597040e083c2ce85eb0a0a0a2412082c122ce1ae427e84e7187607ac0dc882913922734058866f08e24eca27ec7cb0b3616342ce8a7514fa19bc27e88c5272d1ae644e86b9093e1d3c41341b5892e0a3c2ed80a7070a183c6378049004a114c205887f100206d42829167187106d60538505036a30e242cc4831bbd125e24b828f0bb60e1430780d308a600a4205887f100200d42f58505048a09cc8b38c42905f17ac4174497870a125c2f58035105f0a24122481197461f348c94497870a125c3b885f1850e0a0c2f84771870a343c142876f8a0a309a2f8c505183d125e14785db070a010430780d3006a114c014840b10fe21dc40087eb0c3a50a434a8d2322ce307c028810707bb0a2c03f43858c1e034c417888719be0f7435883850e3617ac37b4385902233142ed8453051e0f744438cdf105e183c2f8840b10ee1fac3b88ccf0b3616649f2838517de125c5fa4385842a1ed439f8cbd06fa0e145a043dd88a62044662860f0be2176c2058875113a1dbc3b88ccf093e20bc43f88150b2e166409f81ab113e0f742c28cd287bb1da42298811198a183c2f885db081621d444e876f0ee2333c24f888719be21e446d889f19a621643c68ccb1982336c1ee9136913f20bc22985970ab62efa443c453051e2044662860f0be2176c205887911b621ec470887f10021dc466786b306b2221c65e8769113e1b84665818b1832336c8b386430c2e1972443c0410ee2333c4088cc50bb620bc3598886913f114c4088cc50c1e17c42ed840b10b221d2443c5970b3216742c08cd30b8a332ca6391991962336c3e88c4e905f336c3b88ccf08a62044662860f0be2176c2058875105e334c2738cdf0d66216466580410c21216602094c71962137c66d482f88a62044662860f0be2176c205887f10121dc466785990b3a227c66594c7088a4664658808119b6313c1669142905314aca41942a9023183c6528771199e20442758cdf0d6617642728cd3051e01042cc859d199a20a466594c71bb232c462784430c7a336c166915a905316642ce844f0a562eca408c453051e167430a8ccd297e332c2278b8e8ee3166c2cc91a71972204426a87709023166c2cc91a7197252743b8c35319bd1dbe2cd8599023e047466791a7197117c601480d28a030db43de82190be1114e229876f0a0212e409d859b0b321dc441484cd2466204466f48298972166c2cc8cc51b5e204614484b1279a485a3fec5cb04891dc625c813b042a166c3da85990ffa33143b88dae8ffb12e409d82150b361ed42cc84cd2466337c3b8d1a7242e48841bd85cf110d14063b78453097252746d78ccf0bb6140428288a88a0312e4a4e84c91bce17ac01485990b3a0a2432f8245048217440088035058237ac225949f1ba61404204476f88a612e426184bf098a33146de8db10a0a22a439f865f238a1b0c6c4834f1a8d197e2f58ca688a717b4229452f98761276010916688a712e4207428f851e176c3b7803d0baa105414785d92232176c3fe428f9052114c26988c709ca1dc488c849d09720a3c417860f01a6008409d91cd0a5e0a24910452f807a17b42978cc719a6197ca59881119962274624477188a613ac414465f8a5e04fc0dd81b9048e197c16e877088a7114c2ce859b10b249843b7882909720a3c41788fb10ee1fac020940d196921663b7882909720a3c41788fb10ee1fac42c48298c1e034c41482a314221dba414c2a30ede0a3c41788fb10ee1fac41488598082114ca068d1a9053183c069828f105e236488c85eb11ca2164007803d23621dbc2e788fb10ee1fac41486f690b3183c06988d9223217ac472828f105e10543b788fb10ee1fac41486f70b9e2162414c28f105e010438d873f23e60a1c41448e591ca231c261840f0edd236647288c70c1e034c262859d0b364984147882f11b20a1465a48e58b36166463a48d98b2e166c46c871b0a4d2366147882f0082187c469887d11f60a8c3b744538b36167422947fd89d61dba3f7c3e50f251dbe2cd859d0edd1706095814e8a5f047c08e85c1118e1b34297467586da0e6a32fc59b0b3a25fa30ac60f1949184e2cb859d090917c61d282fa8b83166c2cc8119023e12dc463428fa9a20a3a24ec59b0b321acc35a88c7234e14ba147ccc7051e171c14592a2851f183c9898cc7093a14bc147882901a614141ac91188b77130c206449da626331c02882150f6a0c9c0c5837b051609ba020c60f0bde17dc2fa8041105e4c4c24e80d2851f4c4c147449d8bee17d4020882f0bde331c14592a30a0a172c88c835906b60d4c414849d0a5d141614593d2893b1ee410c8cc71b1a0db41a18341002e0e9489882708083183c06985f50bee141488c8ad30ffa008c2f985bb0b82165c2c68599099a0d4c205887510fe21ec44e88151002238429794b5118e047c24e813f093e) (ReplayFast.packedGroup 6 0x377e2bd848a99af036c17b436f8f5a1e943c885e721ae0f442f382890b961eec3d687b91b7e2abc187832317be335c17983d5128a0f4c1ad835113ae3d2c823819b045a1bec1b7821a99af0ef410582f697bf0f5455046d782461b5c3104a518e8a18e236bc5e71ab2435c1ad8f4a8c43179c85341238bd61b5c0918d4b0f5a1e943c8860f0f661e943a382c705a21a542ea85ed14a22f7c18b830119ae18846e8cba31b930e3c03e89ba8c4309cc14582f10c41335e5998be11669188671f8fc71f7e1c8431088d310fa30125efc60f0f661e943a382d10d2a41745d686db17bd294630787b30f4a1d1c16382d10d2a335c1418a8d07161c845288fc702c2334c1be4cd7858e0b4434a8fb319a63dcc13c8a6e999f25041868a9c97c31b6c1c7905c8daf17ac55a812307a2183c3d987a50e8e172c3d690ab20b61c8414186d704760d341ac903d1e4e04aca4d83431422006c0d183bd05660c641808b328daf0c64546465981b608b408a4123999e09cc6e48d4b0bda17ac1448295047619643d687a50f220b4416985d51ba2048c86c8cd68cb30b1c16882d30b9219642ea8dd10ee238fc67f8f548cb33efc3b88ec882470b1c16882d30d2a17545f08dd10cb238046ef908f1f021b5c36d85f7024537267a38ccf052a0e041e885ed1b913d1e7a38ccea25b023c062512783c6513a7a3c5eb224e3d1a891c1ff0416043286cc5cb0b921eb43dc90d9011e0aec06480c505e6066c0849122955f2b2c1e68aaea24f1eb43d287911f05448e1dd938906de44660978342a1b30ef49c381a301913e0e1ea8aca9e8f0a542f683811b9317546e4476d8046011426c876d00d13bce083802b018935f611681e8999f333c34e8a6f06262b1a667cccf0d2a35f41688ac69afb333c34a8d4b05a60b1c5378279050a35f47c18e2b1d323d54017808f229d35f666991c91d45352e34a8ac69a0711648c64ccf9a060f446ac85eb0bda175484e908d21563c9c01484cd081621d443b910f0fd6352c6678f890bee35f4182861c999f356479385eb2156333c66683532079340e3d687a50bd61e446ac8f4721b209e488c8d03199e3e7c1ad8ef2a2333d1c3d687a50bd61e4418f90d987aa28ea7a3cd4b1461377e34e85c90baa33fc6ef8e3f05c21c7a700cf811c5603dc602802310fe20040374ded80a610aa6efc5f70c3a2334469910f10fa44b42044ccf8b9617243d68cd3199e0ef41b681330685352e1428d4a9ba33b2474c8cff1c153726139908d226633fc7394dc3a90e10226dfc7ad0f4a17ac3c88dbe99ff17dc67f4dbf87aa2b5a6dac027291935f626c912b1ce6012c849845d22b9334e2e485c719a535ae32193f69ab300e411f4d4f845a04326a5d16f1ce5340e56b83c9156533fe0118c0519b7011443a887f10ee443c40087eb1bd9335e2ea909d0bda0a2414a90871f0639b42fb91a3267e32c2669c2f104da005415d4ccf8f5a0ee41dd82f1012e0aea666c5cb0b8e0db4a2d8017068d331e0cb8138921f082c4874c67814e319a662c7ad2709207e184881e997708949614cb5859a488a3e8c5df0fa116ee01485ba9963175ca064ca7844a4b1a44cc569113107061e681c092ff04cc4bf48a9844e22a2652c5db24e932861f99164881b009c2064c9d8bbe44da64dc55b2735326607193a297ef0b345fb4a1182d2284263accb319fd314e13f9458989f0584a4544ab8e1e12aa624c3e3263516ae11185aa98631f5486c4b7d805e2df2271c4e327b10e161c28cd6984307fc105811298330fac605c3f103360efa602c5db23452ff62f691d097ef02148914bf58a7211225f9d2e1056d2fbe01c81e5029d2fb6093814e97d317ec2fe87be972315d45c843698e060da25d1c5e705392e56047808b22612e462508b6c971f0064009810903ba030a5bec29923492db60ce854e96571ecc3d686cf24852ca6104820103d52bbe00b8167277d2b4e326844a94fb180c2154a7580ae086a508c26106f9281626384cd1e8d273614c929293934a048d585e727b925fe107820d11fb4c0c1a248e58b3a037410d489f8412227a1afc32906bd236632a809b0aee1122463c2970d51231634085d291530c44067847726f646da44fc22d03d6441c05990fe910f1f548c14541813215042244771811e0af23b7c7a50f5a1e3a3a7c23111fa4ea435dc59926a519d611592df00fa02e405990ff0319187e3e693968be33774a638d068a5f166c2cc855b178d14062cd8a0489fb166c2cc86c1096d125e36186f2836b165c2ce8d588093183c069813b036a183c069849700920e1428288a901a6141461785eb0f7208643d38207105e0a24120803518ca13f416b8d17021a1a9c89891f089fb319409d8207041e36240f481b71389125e0248385092e141461782851a2d125e13991cc836b13ac9f34049809206d424b8287070a183c27e80d2892f06d402483850c1e034c24b84fd8a0a0d54615449780460a3c2ed8453186106d627e81b5092e0a3c2ed83850082183c069850508a600a408f840b10fe21dc40a88010fd6459c30f8c110e36471429781b9027d13f602485f10709012630784fd03060a3c2ed873f0cea0124139818b070a140424b8207041e47140f580a708321ef43dc87af043208543d385970f6a16642ce810d0bd620bc120800f00221a9c16082d72262))))) (q (q (q (ReplayFast.packedGroup 6 0x1e948a1868b01ba0e4c11892cd127e1c7c7cf8dd1077e31027c5c123226e4534144914f047617242e390d91f15449e427881ca1b304443448cd721b2023c893515b862e0c044ab514f862e26128a6d1c92136452e18b8313126544663a693629e973d2c88c51438d12120a89bc319024533fe23e8cfe945b08ec1448a2ca2673cbc5028f4ca24f120c06481109e971a7434c8f4aa2333cf434a8f3aa1b3036c344822d2177120c08a50a98f861b6c392508382ca0d12832c38f07062aaa823c7f7194932d61718cb4a07b16bc3c750378ede0fc27dcc45d00ba10aa7cfc08d039e0322700c51b084d352e023897699ff08d42e485c7235e40f256ac3ab012e4b8254dc3ab0579205e3e688168247048c56347298f9e089434dc3fd0d2f52f443541238d2e048c34c869b0bce17ac2f680730e522b5467f823b153608c403e8ec895370e3c2e4908320ca41bc36d81071536399438f80231f7219149fb4cff847e472444f802f19a7036c9654ad58bce17ac3d987a50e8e40dc11d830f153e036c11892cd00fa045454dc5cb020e25145d1493f8f761ee41a18341074e04bc10d469780e6048c34d893f04760a5414486970d321ca456a830f145a0e042e485c70d1603741c98231022a2a4423e8703153608a440b4ad7811e0bda56ac399061e2a7c516ccff25c924fe11f802f2392426c36b489f861e0c7c516469b9a96048a32cc2291e8d048e2f385eb00e61e943d981230cb21d1c840869b071e2b5234dc5e70cb242042f590d70d3608ec44f834d06b2411c7a5812b275a4b343d687a503c20fc486e84e90f1d227e2f385eb0f661e943a39081071e3e7a34dd081047e00e41ac8f4a8cb3179c669827305120a547cd8e89008a196434d80eb1c02179c2f590d72176175449f469b8bce334c14a8e890bd6435c4a080f11dc638043d687a50db61a6c56b46598cb2334c14a889f213708c4764489f8cb203ac2f38cd3052a3a241448f9b008a08ec13985eb21ae42ec2e485d50b8e1eb43dc87a519fe1a2c06e889f0f1e25dc25c84cd224e3d2a32cc5e719a60a5474482891f3601142f590bb0baa196477180f104e6435c1cc8f9f127f1b744bb4659a1ae1eb43d283991f3e1b7436d893f2136196249fc323127d334e1c085e70bd6435c1e085c71ab208fc8e48f4b001e00bc7718e8901e242a489181111d9211bc10e822d046a0fa46698f9b04ee3d1c51a4cd38b8e1eb4669945b077d42a6491827706a63e6ca2d90468247048c55d509b8f1e15fc0634ec99d924256108810ca07b045406e868a9f171a2c06e92689eab3e2c8c08c309e8f1f5445e8c309d9f48140344a318af21e3a091c07302463d545188be1805e01f411f4a318f66179c2f587a50e8e3d545f08ecf14612f862f585cb006a493c5d18f47128b1eb43d2825b05e225143c781e707d22f840644a31a06e185c5185037863e28e27e3ce6701e23b127e1c68909113d562f585e70f661e943a3869d0f5a2b643448f9f1eaa3f0ca16878e9f873e7c32c838f0db642127cfc32312853d56838872121992f8600c808d09c1251617887ad0f721e943d983eb07e2066c0ed8be105e9048e0398123128a1ca4767d2e51e8d2516039812304760a24767894519fe3d1e1878a949d1b01144bb489f87d6227c1f84cff8b921ee466b80db0ee2023c064889f83c2079c0ed889f271125160918295051209cc2f5894519fe0c8c36d894299ff17ac2f685d5217e3e7c67f8e8c9d9f01cc1cc81229ba3172c2e487bb0f5a0fac1f8819b03b6239405982bb17c344641df4ad9861e0c8c49b49458f5a1e9432c869b8f1e079c063465986462512091c3c1239208fc017812286df0a148ef412387021a6c34e86d7061e0c7c51680db021a087411a83fd117a28d2039c12306de196403982c705a20b4c3d285c90f6617ac2f3874720b23b3c7e1808f05760bc418c83171ba24722039c12306de19640394817902e16b251dc25b189d01ce3d287ad0f6617ac2f387910e8e01cc56b8ad51e8e17ac5f040738bd61ecc3d285e70e8e1eb456c8f5514760fe41878323155e420c550894507a60d6c1a889d71e3a40dc9c3812b05e20acc0398ba29eab1e942f587b30bce1d1c56c8f478eea0fe48414ad98bce41647a3838f15b13d1e2f58be1271d19662f586589d9317242e387bb2246043447280db0d151ca6191893c81631c0c39440ad8162000c0564bdf80462f7a6dfd1e9227d3376029920094770c7c51d46d786460c7c49146598bda179c36b827305120a5411d865905a2422c7c38e71008a008c16882c71f860b4c76785d51d92426c07b8bdfa87a01a232cc7ad0f4a1e4436b823b052a33746df8f470eea3d54187832307a62f7c4a2865913ad3d1e34c8cdd0dae08ec14a85e721963d1c7aa4f9da47a16b27aacaaf061e0c8c1e98bdf128a275c06d822d21b204327a3c3d519bb179c85486d719ba2b5c36d8e0187322b5266ec5ed0bce1b5c14a828904761a6418783231596426c73890a90baa1dcc8518e011d923b3c66e86df09d22afa66ed09b2116008c8548f25227e2a5c43a887f10f21a24440880911b644d466e90949d93172486c87709c032a5c66b893c8daf179c36b82d305a2472476746d7958e0c7c51946219f3a09dc745436f824618842f5836f0bce435c1ab908086df048c310836f0dad) (ReplayFast.packedGroup 6 0x1e416b823701ae036410883810726060c5bb4c078cb2301a9b5c64d088d2dde1e082310f5a4dac5bb851b0b5e07ac1f683bf064e287c588cbab061e2c4250fca1f282b0c3c57c4a1f8f9e1dfc1ae884f109a21ac4799353272e287a5bbca7d0f5a19a43d985270a2245b400d83bf09522bf45bb540da8064b3406e8503269208c476486f702221eb43d2878f0b5e4b34600c0dd09052dde6038b5b861e2cba57ec7cf0b2316441878afc8b232d6c600859116ed500e2818111259a03742908482a5d3252c97453ff87264ddc0c653e795fa0c3c5d2450382224b3406e80d701b2448c11880790f5a19ec33c8481088e4f9c16f823704720afc20991050776149c281855327e64fe49bb81e927fb161c27c53f98d86472a9f9c7ad0f4a3e5c2738794a7cf4b3406b811101b21a8433d8211046201e43dd87b327ce063414e823721d624329f3c111090211bc1c093d8a7cb19645d353d987824f3632c8b86a77f1eec3dc9151811a022c10d4ad58f761ee417882f315a9449e3dd87b9224e48148a85361801e004407443a782660e9c19f52fd80ae10aa03cc07926c1453e06e845d24d12a7e04b821a80f301e455a8319229e01cc97e8a9ea6bf453455a52fd81b6471c9665275a42a09c254fcab500f245324a5c5fb0c0a0a7203ccab50cfe2a7c4a58073090201e2930c0350191252e4a580730cfe19e49308ab526be11bc97e8381238e49d416193be92972ad493a867f12954efe32c8afca76702e400d53a3839203229cdc34506fd4cde0ff9336a587302436f8bf880f3091c8e380790221441633e87bb0f721ecc921910515de4b0a9c7c22d184207aa9c2c4e709a22caa9bdc6d10e4d4c1e1009306a24f193c15c435f83221b7409e835f224e06fa9b5c59f09053f167e28ea28c770f4c31d53698bf618d29b0c07304814d7e03e811100e6471a9a9c22107a60ff249cca91061a24e29a4c5cf0ba21a2a1bcc37b06f205a4136531b84220452983c2110225088e3e18222a5fb471c975d30125bd4ba6138829c8f3b058c293422384461e72963c6e70f1d23fe327871e8f3b0f7c2b386db0f3a16a23bed3c30e9a0f3c47f877ca5874eb410d4ab78bf618c2462c30f1531227e34288c490af08a43ea838b0b5a22e40acc8f502b21b449cb479b84ba017a395c383113d140e36685d2891f2ae42388ab682b31c140ac87ad0f66229c42b850326aa123c19386ce8e4f1cac3cd8726a53b1e3437a4a9f8602252a4a1c943061a2a7a54aca95061a24ea949c4810d5140f63d287ad20794a460ce84b4a4f706740f5407380e649d61808ab4a4e70584964818d17df04ac2748beea4c31c7c15d8093259948fe074821aa47b19f48d8522387aa1962910c3c30cb101ce039867f15f1252e18b894aa3eb1aa433e859f090923b636e86db15091e7645c88b711ea23b4392879d23e9485e1f28790a40b024c15d51f3975e1b745cf51f18db61b7c58e477b91ea23b436d877aa3df1c7c15d809302193ee63d98fb904e20164288436b8e960daa8f6d2b924f528c63778a30961715dc9594aeb8cfa12122c8c7030b22232256ecb0516262bac56e8b0b0b2a1f0c38188c8a3bf2c348dbc473160946c624286a8926f006400b80e8924746c44918313060e24da491d1b112460c0449251b1863a0c5ca1751af8aa613442c5518382b2140a56bcad725c1456e04394548ef71dec3ce872486d71c149af836aa297159c1ed8f54a28715fc3c940b1871602c2884c5510a960684259509b87a21962841c7d5253a30c2732c08d017248fa54ec6dd0e49227e1e98658862b399456c8cce838f071c18a889f060e2a7256acad5043541c60238fbb9d9e35a26e4c133043531060d3819f096905b60b6837c81f3089c2d6910901f128de2fc9360945b079c3b74945826628b20e3c315113e28da0e2c1c503ea071a36bd14b0dae28dc18e8940927f1f1c0e048b38856038c17b45b3a06e01743448a7c8247154c2c240738246456c039893f128a426c03e85e70f661e942f58747051600bc3dd87b91cca1a2456a8dc905e622cc7dd85b329124a42459c5cb0f6622cc1be8c4121060de27ddc319228516ce3dd87b91f764a442d990e49f773b0c16990709b933eec18c83171b91456e0918945213601f41458e650056460c015912d05ed426e8b789449ef708c40894945927e048c4a28f7b1746426c732825b05e20c647dd9143862e0e0c4b34fbba2b63b141628fba9ef73dec8a58ec9046a450c18a515b85a60b1c7504f7b8222464a496c933125a24c62388930928b24fc0918073235e17ac01a8ba30b9625148a64e658632456a714cf7b1cca09e47144f7b850a09dc7bd50bb846242ea8d7d24f00e5464e18c914ea2970c648a5493f831624fa8c1c0df0189460614a916ea29b0c648a650d98cb62e3218ad0d9060a0c54520516586320c4c530514d86022bfa89bc1a7077d43661898301148d40de02e826c9f17196c5394ad781be2b5a415c5f709b220ac30e4a318f5a1e94518477f8db61dfa2d9c22f0b6640da6e8c8950b592b561058ad505ed33fe02d850d0859214642888ca945b0e9c1a2493f927e44dc03981230b92171c8a7823519fe3b243458a2d249d3106620821126d531063dd87b90f66086c9b4837e927f3e2c03981230bd644dc8a6914f0476172c2e485c70f5a)) (q (ReplayFast.packedGroup 6 0x2e5a4a5c5e3156d242e11680bd021923ce00c8344912b180c213484f840242520b4c0d902d2017a253c5c7094d213632c93e69043417478a83532065206602e8a7c90231eb43d286e70f211dfe508890a8b230f0c1e983d513e5140e100931a87bf0f0c5bd83df13dd11661c78b4686d750545c4435f85be0eec15f422382564eb20e2c1c500f2116403c82310a0602f411187b30efe2dd44108183038a027c3d287ad06d611bc08a820b01b203749a482d905ba197c96883bd0f220d0409c835f0a3612a457c830f14522eac5d2881113f50d7e3d982310a0601e405e82230efe2dd441081c506d611bc08a80dd26920b743d682d90f4a197c3c880bb082202d404f85270b2228a4874835e8eff0e4c0b092c9031a1a2e09590dc86d70dac2c8c1c516210dae2c88b750f6601e428181c50a361a2c2888231017a088c41083810f4a1eb4334836b0416036406e92d126920b6416e84a90cbe0ef43c88a290cb22bf21b5c231017a2dd441087bb0f724e4c1b592d08b232064111852700f208c428180bd16ea20840e28591046202f45ba8821030602ec20880b5013e0b6416e835f061e1dfc7a589dd027a2bea3bfc0b5017a1eec3d687b90f4a19a423e81010b5e4dac9a4821b22121e549688a29033e2b721afc3810f5a1dfc08a820b13f62d145cd83bd04420f4c1af8b628eff1eb43d2847d0b5e4dac9a491090f2a197c2578a290efe425c85090a50b8a423a410c18d053a2ddc00b90dc9033180c8a784268d17180c8a792fd2175164606c836b8512017a111c521038a01e428180b5017602f411887ad06d611bc08a820b0422036406e934905b20b749d693ff26ee0ef40c68341070204e457c84d109aa0c3c3cb8ba517562eb411189fa894f1724345436b838a01e41b5845984722ada1b5c821094e071403c8503016a02ec05e809f04621ecc1b584590a421eb43d28b75031a13bc3c88a2b27ca0e0c5af830f15cd0dae11887b306d611660b08a1127fd0dae14e82491296145c29082310f4a1eec3d687b90cd22dd4138818d01b204ec88584ef09d249a410d8791090611640c7854b14521f3c1c7865906d515860cf8c50894f20841c08521038a01e428180bd0f4a1eb4253856109ce1e5450f4561870201e405e87ad0f4a1e4450f44a78ac21a0403c850301ba49a4681882107260e0429081c5017a1e943d68669094e135427387950a961f3c51486590b220b648ea91ca894f15848a781770f7608c447280790a06037405a80bb04720a2444f805f180e129a2b0c82102ee060c1c983810a42071403c8503017602f411887ad2692120c08a820b27ce0b649d683bd068204e426884d50f2e15843e688189043140c16e80788327070c0c9819116e520767aa8c310aaa21ac3b788f526f5206611486590b5a230443893c507a627fa2b0ca2b27c90d8e2b08bd0838b01e428180b50cfa4dac05d80bd013e08c43d687b305b20b7411c8821022a1aa4105821101b2183c14b828d077a06348828c4f21d604ec885855326ee149c9db855516561b444268a0d07a6071440e8819109e22ac1b18383167a2d545ab853516b121363e7838f0e4e23cc47c884d10e20d8c9a983c313d9215e2ef8bde9043140c03c80b5017608c43d98821072605845088b5a90431a842408503020211bc03c823905ba02d433e936b0cf602ec05e809f04621eec3d687b916ea086c0c788950276060c8858bed053a3ee49f984e90492152c921882114564f941c18b4690430e3c3e7866910ae0dae0df8a1d144627a4513859306d506fe11083d326a620840df48578cb20f4c1ea89eb10ae288244ac7bb04621ee428181010d422dd410d818f090211bc03c823925060b7416c80b5017602f43d6818d07020a245128527167610642839243112a284c7cb8a2b0cb22fe4961923094570f4c1ea8a2a94270e048ea89e5a4164f9244ac481070211bc94180b50cfa4dac05e809f0f5a19a43e7889513ca1bd42c5854b142628645118a270db6157485c4a13a6a6070c4378c9b10ca2c9c96c8bea93cb0e043d687a50f2a155450481c384420f4c0e19352912b1f3c33e8669045227942d6889514252cee3dd87b90f66017c9cf8510942719641e989e307aa4b6450949e58f9e08a42d688b911ea19643d68f970da21bdc8ea87250e060f4c1e189e4944b08c40c683810f761ee4080821b090211bc03c82dd05b219ec33e80b5017602f43d6851727e6109c02f8c0707722cec905865917fe2d745128b79181208849e04b3b8f9e3b243688b3b17924e5c47c887124ea4ba61e183d313dd49d63e783fd044227e259dc7cf0cb208a42d688b911ea187c39283c30e062cea764d243094f1eb43d986cf094e006a603c13325a12dd60af817725d1140e11880790f664b3410880d901ae08dc281839316b74b24875818c943f28a432c8b5b180d276e1e983c313b527c61e983c313e1140e96680d90222140c1188ec9156e2dd48918b77053a060c0f4838100f208dc06e934901ae0844a0186f7281a120c28d85af16221eb49a4936b0aa212bc00d8139064e287c514d275145150363d687a528ea1e4a93ac30f13c70f4c1ea89e294530f4c1ea8a2896ef1eec3d687b90f4a49d25bad4030462140c96680d701b20844891811100f21eb411b82d7281a2ddc0c6801b25da2dd25bbd2cd01ba) (q (ReplayFast.packedGroup 6 0xce446549a9972e26a44d6885115c61c0c1c3822512b325649e249ad93522e5c431867d061a0e3c8db9223162526a65cb88630cfa071442a89b7176e2de4911499b8456216a40cc7b3103214421d0c3d507412556a249352919708e492145ab82c605842d58b9713360e3c058886311962e5a30fc7cd1f3a187a465cb75052e232a1d0c74d074116ae431867d00f202c40e2866910be0f845cb823705ae1d2c21885ab071e0714431867d01622e5c0bb91b111970a6435089548b5726dc5db85aa90bf08dc46545ab936e278442a885f26ba4d9c2d548cb85be0abc87f48639646326a3a5c2090422027487f43698e960da242dc7bb0f72193c15f8a250126086a1d0c703070e0ca4465885b10c607ee1b481fb074120463d687a50f221eec3dc88110d860eec0ff820b033e2fb400d8075244926761918a2892f715cc3c749798f5a1e941f1879126fe1b0c57449758ac6480a4b2c67b0cf21eb41f182391f2e25942e949698ae62cf24b2c7a50f5a1e5440886c32662160a393cc830e4d256664190a892ab478c4a3cec301e2398242fc99d061a2c5a42acb37137d095e025825690a30c34598474b90be215207ccb5f128d02c60e2807912aa19f405880bf016e08ac07c8393181103e603c82dd12aa19f4058822b1d92146c3d6867900f246345708adf016e071433482d9270e214407c89b316f61d2a48ecb030db64f1443588f515b91d2e4bd874b12bd214619f801713b91d2e36d83d50f9e1c0c4b683290e9a3504428835c81f3266c4d88b7b12d226fc4bc89a90e961f249b140b1838a02c40b08ec904662562058c07905ba01e40e280b1135a08cc4aa80f9136e07fc10e86790d52340c33e891d15c61c0c1c389750f9e1eb4334830d16c60ff458a8b3110ce16544b288c292eb2fe435449658e9a1d2c57892f3164d247603c81c5016226b4119895501f226dc10e891d12ca2dec51087cf0e0625d443349ad81620714661499b861a089459b8ae715ea4f0459249758cd219f44cd8595118619e43548d0312ea2fe44dc49758f5a19a49e1874b12ea26b4a4781a70aa6023c5ad4ae18ae24aca56ec30d0f9e4e5c570872493670c3458983d515b925ee3e7896b133e25ec4d987030b2a0f0c4644ec9838a255433e80b123612cbe06880cf16292b8e1868ae2936f2cbc4db4beb8056030a518c57914622cf49214959a77e2faa4aac0f9038a01e44aa895915be071407c8955016208cc661cbeb277e2dd60b0817516e92fae01a80c292b3071407c895519360c8c4ac8a290a36269c3e1c6db0f8608941c793c5166b320c9cb49d98646276257fc8f1215128a61868b3493b30c3458d494f93420c3c4a740f981f202c40e291f481f32fac3e680b1013e01e43dd87b91d92326c51480bf016e08ac4ec90ff15fe018403a801b01f2065c95d4a2999362bfc5f5838f193601e47648beb198628a45af87b3259201e43d687a505ba08e461887951e971b0c27386f693b302fc05b90ff0f761ee44ec4ec997d601e41c0839319362d7c661c703044e1f346618aff0b5a22e447a90a90e4a1b4436e8323044e1eb43d2830d1e8e2c6c59a83c12285330e57f8703044e1f342d688b911ea1c943688c311453089c5144c9b838a4fb2618c7ad0f4a0b743c84b5f86462d7a514ca291e8d27664ec9211053a005c3cc4c098f66284496480e915fa006a603c30d0cb20f0c57a4bf98cf2340c3d687a505ba08dc11c8f970f2a030c921808d17f12fae0e28bea97ff1eec3dc89ef24de09c25fcc8110d82154c2c14bb788e62eda5f5c959016247d24f0c30d13c12cde1868b3693bb03a457e49d9816e20769769210832704dc25a40b18f6602c41468c4e81632e5c599838f103a1e941198beb0d4214842dc8b970a362ccc307809f00f215543d687a5044a0c343e780b115be15bc0c987910da21c9c47c887126a627720c9c7cf07820f8c4b3819313b102c61868b0307aa02c240ecb97052e183c591862b0d4220741c78b79861a0e0c573481d8cfa2ccc03c87ad0f4a08941868b79103a0f041e987910f2a27740f18ae923be1b0c78c834f20692de6112830d16f22c0c1ea865912ce2b8a5f5c5fb00f208e43184b97838a25f25bdc38f26f92de618691de96e705844f749678e060e2c34d4947928e259a4d2c6db0dba269240ec69b103a1c0c571492187aa0f4c49040b1844a1f3c18680b095c31c0c5704b5f861a2b924a3c30f128d2cb6211805e95ff11dc57f49bd92b60c3c4de4b2386462bfa4dac22116bd269e4da89a712a125565918954936b0c344da4b2386462cb24dac323164525564aa89b4934f0c3c4d34b33861a2c02597c30d165d2cb61868b2c92b32dcc4ac830d16652dce4ac89ba96c7247418689e2923b0f4c48e4b5f87a61a6a4aac30f12a92d6e8b68a1296b31ecc3bf924296af003c6614b45a87e0d1257fc30d15fd2cf63d687a5258d071603e81c496770f9c2c04b2b900e02aa57ec7bb0f7204bc6e44ae98f5a1e941f387950f2215fc37b4adf8f5a1e942be94a8956f1eb43d287910f2a15e437b4a2b852a0a2c1be4a25812e27aa510c7cf07f9287e06e84668327088434d870103251a6e3e7869a81630ff443588f501621c9c56f86d915d1287606c805e94271eb416d83bb13d527ce34c864693df01645bb49eb8c9e0afa4f4c55b0aca) (ReplayFast.packedGroup 6 0x10025c9c5eb0df12de63ad83be96eb461c3b1865507792d961188077017625c25b1c7e1090245a2383c7090e0e174a5afc67f27792d6e1cb89068e6f51c439b945e94771c3451d4b5988f619f459ec7e10d592cde23786ac964f10fc2364a478fae1e3a457c67d095b1f64355406f895a154a036c06f000201b22b5c4cb227e22bc2b549d98bca1052499cb27148e0c34499494f93b2253a598c6070f7d2cbe5f48630950752b43c748ed91da2a0a58ac3d516292c8e59193ec96573f9c7f587731fd92c9e191830f12492c9695882fd0d122252590c4bb098e434a58ec14702820fdc92f821b03324bb258dc01b24be014417e4a8f90be49448994a8395061b7c5474b19926a0c8c546479b80ea1e6a3e1c7c314c92c5e11283fe962b0f0c5b240fba55203ea587c16103192c2e36084ae9613400c80c84c91e0924ee8c9893b06462aea57ec3d107862ac242fc85f21792bde1e88f8295eb173c97e49999332401c81584cd1e112bc6264900494c701fc026805308d5297623a8b928f87297453187c312512bbe216805722492bb6029807e95d3408c80484c31e151a5e34b840086d3401c81084c31e1100ee01d841083ef194422141f583ee07d41b44ae78afe1e5a571c7ad0f421a9a570c7ad0f422ab435341c58452071256ec6290c46463a55bc16106fd2ab6312862b231d01260248438953b18bc3ee86ac948b17fc31a4a39808e1a542eb82851f7528bea368d7d0b1528a60dc81bd1dfd287e5d483db13f127b613a82831f0d278613a82831f25277e1148d8a93bb19dc96c49bf8e1e2bba4dcc759161505b638b816c936f182c81b44ab8c9a340a0b3c167095526ce1f2937e936300a4a4649ad872226b22d9c6050b6526b61c48b469357117453e465d8cba10168a384048b7308d42dc449b89362f524d4c1070d5126963268442933f014c53e481990320c7c1838b0e9337014445e48af915e21e242fd0d309863d321b0c85f06c248ba4ccc9991e1e131c7804999899613248064979860e0c7c58d49758d4204424b9c23508fa46a24b8c0db021925b6302826a907b192c41e88e692d339147f4827f1eb5259e2fd85e70c69123e2478aba92c728e41c58a2e92c308c408680db23dd0e861d08b8892ab0224a00491d965620ea48dc4c709763a0a47cc2e30ed923c687f924c91d729141878a809197008ca4648c99e2e3c7c2608f1a917b1814136476d84fe1db245cc8b9099a130c83c48b9a0d21314830486590ca386c70e84c11c41219643284cd09863a0a432ce7d098a39da42fc85f245d218e7818f091e021714783485f898a13348024855802651322cac6170b2921462819337022a239497e481994820c3c5304811a642149a3fac681230e287a3f6c047008a3d820c9c6cd03251f3632282cd010a4c4405547c79f460b347fe479d8592436c7d647518ea20f5c1e38aac8ea3274c1e289ec8e4f08844b345ab8f3a06322cac7cf0e4e10022b0d393096111467a084c11e590e862388b7e86c3458478341c5917a45f20e1c2290faa4ab20e0c8eb2555043e1008211021d055e154819b07c20ef20aac5cb068905463d6819f15fa0efa058c4e50545028e0e280790f66218c051851b016208dc0a88393189e4b2411c8b59051a006435494c3207a05544be830d16261f0c5844155966626520a8c07910c602c4051851b038a21540a8830d044a0e3c0aa8adf0a42276c510886b11ea0c3456e86dd15f505465bd807902ae2b7c290815082b311bc354415182a21b744c041578f9e19f433481570b2a05644d589730742258a0acc6690cfa1f3c0ab8521134a1c042ca87cf0e4a23c446189890e9a25b20abc99f12e2266488c89608163218c03c87b31196055c051851b10aa02c40aac30d044a0e3c48e40b190aa055c05180b1038a01e45bd815482af218c051851b0cf619f4213807901621eb456f83e304723e5c16f8ab710be08dc15786c3102248341448295041615820aac51b04661eb40aa852107c2066c4d281e9077604ec19383611096214c4c6935512b905564c486db02a31f3c0a8896312361c0c4aa41518f9e4e5c48b85ab11f1028e431867d00f202c43d287ad0f6607040ac8393189e058496487c7046e21448808819172e215411c8b5901020064a618f970f1e0f042aa87cd165e19a43d9830d044a1f3c1c78af1162a277c59093530b2a0644437886702a21fd40e188650ea21d4c0aa815701ea028c3f684508f9b058433e830d236e089c1c787cd1e8d21565998b9690a308ac1f3897482b32e5c0ac8ae30f8e218c33e81c110aa01e411c9243070e1c0c334830d044a1f3c5788b15078616541fe88c910d62c9c47a8969153a2c620acc0790162218c3e38b9710aa089c11c867d061a0e3c8db815902c619643e6c3c110a2276a0acc7cd1e8e16b41e188b915da2b6c0ac924292eb216c16f4855972e1f1c431867d038a26dc5db885492cb0f9c8c5485596f2301a428c99b05bd1f1e0e0886300f208e44bc89648b5721c49a941c190c602c40e287b30b562e5c4d689a90726313c9648a2b051a4fe4354846f03821f1c42886db071e21523e3c30d071e1f1c36d88559cd203c476347c7871e26c20e0c9b710aa0c343e3822707aa2bd43a681c113c248440a48b1d23e225d24d8d22115ed26b643180790f6626a4465c3932592)))) (q (q (ReplayFast.packedGroup 6 0x1a6422b8cdc8fe710ec6788db71a2a1f245fb883b100e2ce404f8331058230b46ba946689b310ec6788db71a2a1f245fb888b11ae20ec3f98807013e191419882c128be4fec2268db319ba30b46ba947288770cc468a893918c610ec0788c2d05ae361c4a18d4514522aea21dc33108760b5c6c3443b956610ec01683f507ee250c6a28abb09b228f44e4897e89b30cc449c8c631286351455d8b39058213640558a291ae9136621d8d151006443c26c88d495770d3c64a4ab39a2a00b4554c27704f230b454cc9cd1b6510ee68a830d0875138e01281b7015d10ee1fb83f3281e369c6db893918c6190c19882c105ae361c4a18d4509c635d421d94711b76202446f91b4928750d4a198dbb06b63252271c4e306620b5c6c38943145328a41a88dba94533454940829511a9250e1fb83f3281e369c6db893918c6190c19882c11a2a325401294711012237c187866089c736dc2ee85d71b7636cca1a8d45139a10ee1fb83f3281e369c6db893918c62ce419882c1005a30b46ba804528e2200c44087e50876049408e85291b5a138c64a493985b20cc66db8d1506620b4c1638dfd18c50cc668a83311aca00b413a8a33128634541988d65127200b410b83f507ee2a441b38d4525ae303a4a1cd150662359449c82170f920b9496649398f760fdc56c8939277a333a49cc3f507ee250c1c589388663301c54c8d15061e0fcc1fb8a29057217441fa82b700320d1c6a28db705ca318c169863d005a1eec3d48db30d4e17dc9fd85d715522acc19888d6953334546db8a2905ca318c16983f7152d28a66db8d1507e60fd41fb8cf10f920b1c5498a9114524d9455d4a299452361c1fa83f715220fcc5498c9515322aee1948d4495331ec41f987a907ea0fdc63f94351b5a36ec1f583e9098a1e3c2bf8a9894530fdc1f98a930f621ea41e083c9073e2a846a294350f2113660168295052e30b426c8db293e717dc30e497f86ce359246ac3f91ac91f2601682e319e11a662ff82990bce18d431b87dd0d55191e39d929a8c2305841fa87bf06fe0ecc4bf45a58712092c7ad453394523a3c0dd8eac883f280c5e28567177d0c4634c85331876169421c831108de1ee410c87a71a561ab434e87c90c220c442d284391a561a743dc87a708de1ab434c8533187616748cd85c70b924c4c20f8dc50c8e37523e4c28b05fa453455d46998622169421c8d2b0d3a1ee43d3846f0d5a13cc3d78207041e184416c82dd1b2a0ef40f689f08a67169406980210a6610e402083111a560a1407b8069100223546588df28c230c4423782190b2e081c2ce81131e351696188846f0f7208643d382070b4a37646388df31a56044c35580f50d32264a2d2cdd51be642ec6e2831108de1ee43d3859d1a561aac4f943119bc245146d88c3d0872176c0698029081221e446d887f101221d45f88c3b062237542d28c710c2233ec0448d788c23034c16c94b9230235522d2d1451b6230f421c85db01a600a4204887510fe202443c88db0622375402080870b4a01246fb8aff0c2237ca2d2d1451b6230f406980290f921f942d2804b1b8935e68a28db1187a034c01487c9087201042ed864b0fca209c2d28aff1b8a37dc02580488623222c8a28db1187a034c01484390bb6531c6ec8d7919f631c46f98bf72832510c1888d2aa1a702143f24bf19bc245146d88c3d0872176c0698029081230f421c80d30a6621fc40091451b6200a45f8806a9af3531c6ec8cfb18e20b346f94d559bee0d646bc4c3d9be635546ea91451b62273461d80230bce177c32191a310fe21e440088db187a199c122803518e2021c16085df0046165c2ce86610d1a529c6f34c3d8a6630f26aad1451b62273461d8023298e376467d8c711be602142ef82cd1aaa379a51cc0f1147142ee2cd859d20f1379e9a391a29aab03c469545338b36167402280470a651f2608f811d0f912bfe35a86b30f933554a5a8de68ef71f241c791b910d61dec4344387823e1314359849e83f70e1c19487030e9a07ec57f41f5870e0ca40fa41fb90a621740fd48ad936e039c70d4571833a08bc2b881ec914b157429a46ed915a2292372c6ed0dca174a854c22d017a07ba83cc5ff084d06960d290789e8f00ac7a350a18fba1f6437847df8fbe1f6c37a5037a06e11aa35fc6bf0d822db284bc1a70eca0eea84ac5e30d49423e46b9442a107178c37850798342006a81ec20b08c2154a81bc2110a2140d61058552a067069c969475d8eba1d842e94fbb8cfa44927dcc0dd08d53eb604c84489f4703748f2458f8b1e2e1a7cec8111f2717f438785d297eb141c268853917ea17442574f8381ca006a26ec4dd24353d1e048801a806300c488e443b8c8610ea5a8c04516a100f601e85ed048d3d0695185c725713cb6114908287bb00bc02883dc9e3725f45c3847316fd3c5ea0791249e071b8c374889e9dbf0fd438687be9db3026ca3b4ec982c63b0e3a792689c37017470d4e838c52188c2e94e618026511a70ed0e104e1386e305842a9b170eb49b74d418b9a172431b4d03a6060d0264dd1f30dbe326a362c6c90d8a1efa661c70f0f7e1b242884c9b8db62f0a641c0df2261313e76e8ee11db2171476f4c0985ae301e14b866691371d14942447988f2226c43c4bf98d7e1af43df4bb7852249125cbc73d25392cd611287cf166a) (q (ReplayFast.packedGroup 6 0x8c48f7807127524b4499951ef822249a406c92d08af70c7c30b91ee845f08bc2bd81eaa41744240ae815f25a24b7a901c07d11e147d6011836704ae504c41851f38a0e4ac28f7c22908e219bc8db4c1781ba305a8f4c72f0e721efa8efc1e323a7024496246d3858e1b4a1b1cba906c627e2743c0291d0d470623b893ca3731c243064e879d0e102a8a5c3d5141d3bbe33e8c038e8a2a122b4c55f0ad2159460145338a663bba542c7dd0d4d255e3ee913c9267255c4994a1b8aa615343ac858a93430f541e98a1a932729fc4e5914b150924be4d08323063e24ba3f1c9930fc546de3e99298a363178420551a98fba49b28c1c0cf060603f20e2c7d50389450e3829142a2fb149424644918922349a8bcc7dd0c5e1d1a8b0c88112a945763d68792a2a71c341be46dd8dba0e3c59a514f80465022392c75b07c63e5a1c5c70307161c928a6c75b242d16561c88594914b450c37688a4a28712448c15129a252515a88ec5db194a17d48f4511b8cfa1a9a6bccd790d4d44662bf84f88c3f08a41c7861ea21301f492651058722452a870c7e109021aaa86fc3cf24a5436e3e9830f0d3d423e10787be9f5f443c12b483d85c620f27bdc19b076d239e473888b211d3dde18692289d9303c404385df1bcd39d62ef91a28bf3177c1668661228e468a12bc5f904ad37f63d587909be70afc16f4ded8f660be26f0c67d08c9374607390de9b93530c88081330d5d37162e385cf0c46136253ed2e3007607aa4e0c9c114d9299e1159388915b1f8424247c1915a44c23cec22b24f5181e2b48a088b5b014c2d6879d14ce22b453e90fd0c0e4a2c3e083dc94cf16b43ce805324b6299a53ed2b126ae524a3cec79d0b591f8e6e28a6e8f830fdc11880771142062c04b8dc925911e761fb94d100a600bc57680db04622c9445081a50f8229f470d85b321fa1e74303916f25464af48e0851d0fc529f69ab8a7d05f91f06029802f07ee2bb406d8b25046222840d293ab22de4a8c2e385eb1bda4d5c944879d05ae1f043cb4b3d8f7e151451f47e38fc61efa2d6c0530b5a299e017807e947f1b1425a49d19bc224aa4e1c3e124cd27064e3914b14e5267e23f86a88c0f181c38b8cbe9127270c4e881fb138116b673a85ad1032267c2408b3c8b5b16b440c8e750832267c356846f08fe37f411487d5112627761838af89127299c5218dd113b91f0628b85828b5b16b440c46f181ba11fc08945ad9be639d43ec87c10d5211bc23f915d27b637f411480530856173ca4989b7083206040c585170a0e16b40b68a3f0de222d45298893119227745834e759be618e42ff8cdd1a82267c65f80dd1a3211fc35587a91cea3b248c34e7581ba3dea6fecb0d060e29b26f9cdf3103122665348a731132271a6f9cdfd08fe37ca6fec8190fba267c35685ff0a3a32fa6fbc54509f137ce28e9492933f19f44cf4de1861a290a6ead151247d3726099801a9b8b0c8c4954dbba6ae4dac6dd4993863e0c744c94a878b92509253cca7908e62a1a6ddd13505f12c6636084b495031b8c37485d293772c6418f831d137526864d0831d150136de16b8ed09b670b5c8c042a5858e0a926d8c02708110a9617186452256001c1524dad852a4f4a6d3c2d122a5255e18f830712ad253618e83071299255e18e89569b47037406b84469b2b176c2fb8dc29b0f09e47bb4d798cfe028a6b2c2d90e3d355616784e29a8b1e8ca3f4d2b81b60bf268cc0dd0cfa11fc8924c3d8fb249b23cec47d0a364ac49c145bd82c216f2161c3c11d460b0c3ce476b8ed63012430cd1928b9211e8188eb9059a3eba41bce7501e23ffa30dc2b1079b1d8c1df4329879a0ca48bc886126a9136e26d8c3c864b20dc423832484a709e434a85f70bae2c141718837105a1fac129838b0c3528e600f8a389a2b0b845fb4cfb8ca214fc2244cf19db24a242224ccf812a116c2224c958b9e172c31848e384de238c02a913098e314a476c4c63a8a2115c209800f00224f542154c3d8d8230ee29c84b4985b096c17e4b5b8e1a2d6a5f8c565110d2dc629186f8907f20fc8de4b498596199488d91d2884719f4211846a967317242e886f8960b0b8c5fb440d898e103257fc76907d92b962cd930895b7173c2e5863694bb0684252854c916f049c0a7817324ed228e11681ec899f16a426788a3116d03460688a5c95b3011455dc5db12ed2ace2e385cf0df107ee1e681fa953f0adc0498a9e955314ec25748c99172232254cc1932731266e3d9899b06f928fe5a48b0514ce169618385a4945318bc35449c98c4e18b42e9497f8f560eea1e2caaf07b20f145b84943a68a02b249cc5df0bb6178486b48d58b8e10b23f9c5cd0b9218c23e4c3f502ca3724386837a8d334c640f44595863e165226cd2430d4d0956a2a825488770fd41fb832915210cc601683f307ea0fdc68a8331087633c43e484d918c6303c6a287f30d3230b413b82dd1b0e0e7c56d8a3f06ce0a5c6b247f389b2303c6a28d1508761f246db83f30f761ea41fa83f71b661a9c34a8af306522b9234cc69909b2303c6a28c631a2a10ec3e48cf106620fcc1fb82dd0532361c1cf8a3e8d33345401682791531136668a802d155210ec6788db71a2a1f245fb8837105a00b451b8da309b2369c21d8cf11b6e34543e48bf71116235c198864505821eec9fd8db30fe6) (ReplayFast.packedGroup 6 0x155410c8215040e083c3da84fd078614bc5ed87010f9e0654433935307fa282411281f513222d3c05e890b06f605fc0f541958b2e16645e881950ea616745da82190b1a217446183a30cde19dc14f8bd925162c32297d4b509fa165c2968b6b0aaa1ebc3d3859b0b3214bc5ee86ad0f2621cc58546ad8b2e029ca5a852d16d613f42978bdd0aaa1ebc3d383e71bfe187e375878e8a5f165c2cc8bd10b362f24194925d169d14b605387af041e0eec1f183e10cb513f610a85970f6a0e041bd8383169d06d62958d1e814f15543d787a7036a1e3c23880a7007a13e420ed3010bce13ca053c7a70f5e15540da878f0cb6029c103820f083a07ac98085cb179510763dc87a7238e179c35341b58aaa14b42cb8599036a2f44562859d1bfe196c50486ef295a52e4123841d0022004c22284fd18d614ac637441d83721072296c207041e52b4a5c81ea8633011414741b5836a199ca5580a6836b14b418c81b5014e15542978207041e29f492382730e3618bc1cc84391ace309c020876a8a5f1ee43d385970b3a187a296c319036a029c29687b90f4e165c2ce852f0c3f01f478d84851ae60a6c356452f8aaa081c107814903da0f0410c85970b3a196423781151e3514b618c8555041e47249574493a7422f8a248c01500fd06d61c080a70f6a06d42498557071e0e0c1c68bc316961244534449387021ed42cc838f07060e345ea8b4d14d612468bc8b5b0c5e092402441b58702029c2aa8215040e083c0a492af031a06d43dc87a70d550c664fa80a70b3206ac2ad852f1bfe0c642918bd486331c042cc8ac30f721e9c1c789b52136183c59b40a7814e52142ad888e814f029c2498319029211c62cb8599092a2f445ee855d177d0c6624980a70292155424887af0f4e16743ca83c106322afc5e08bb11ba50c662cc859d0aae2f4c5d98ac3063211c40e144918b2e2f642cb8ac5063216645e8859b17920524a4c8491177d125624a85630aae2f5a24acbc50ab22ef2249c5970b32280450489d514164b642cb8a0906320f440e140a78aaa081c1078599014e07ac500849325b212543d7865b0f4e15543c785010cb637fc36886eb0c3e283224ac555041e081c05381eb0926166450092d9092a165c2ce81b9090631b2249c4950aaa083c10380a703d6165c50481b914022f64337865b1bfe1ebc3d3878f18f21bac5ed87cb0a5a124c21c452d8b36165c5e48555041e081c0f58dff0cb61bac5ed87010da216645e8858d0c1e1354391852d18dd196e2cb859906c70d8c298cbc7141e156450344958aaa083c10380a703d628042cb85990b3a12540538c4b0b2e2b1420ec41d1951029e2aa87af0f4e4c240534495a5b21252053c0a71952165c2cc859d23c2045c97a865b177211c424a40a78aaa165c29894b510b2029c08b94b91bd5029e2cb85990aaa14c442c91e1040e083c97a8bc71bb6283c0f680a70782165c2cc91e125ea376c2ce8bb908e252d48e385e7087237ac34a81c29bd735741a98e029bb752d42cc85630ab2196c5de8d5d06a613547014dd38632070a5e3c55b0ace2f5a42cc7af0f4e029c3c745318b3216748cc85550f5e1e9c42c8ddb261216642ce91990b2e045c8f092f50cb62ee4238853090b3374c42c85970b3216742958bd317a22ecc5618471178e2f5c32d84831bc92f1e2cb859917a2166c5e385550f5e1e9c3c786d10dd6187c5ea48598aaa1ebc3d38deb10b24c263c78be50f2921662cb85990b3a045c8f092f50cb62ee42388858a5eb2b0c2ac8aca9ba71554103820f0b3237fc0f68dd325e62f946f585550f5e1e9c3c78def0ee6132c5e24dd38b3216748cc8dd3097e2afc5e083191a3d4bce29584bf17794b662388a0b0ab62f4a6ffc5991bfe4b5e4f48a070aae280a500c5970b3216745d98bb50ab628024edc30f13b54b4e0228047051d4b1e00794409b5f36bca5a8d469bff165c50485971bfe2efa280c52f0a014b0e3d993bc9bef14fc6fb52bda716490c35552bb8ade16e2956c68726b14aae8df8b5b21f50c962f38324a2534fac1439128a553134c909529b8fc219f423d86aaa533085410c805e94eb016c53a5285834e1d949d7922d07750296052831719754a0e98c81eaa4f7026c32a82baa4ef11243288794a4eb08ac91281e8a4df092490a86010091494e05980b921fd485e2ba9216926311d4498523f808e03dc76792a4864b0a5c8d542c5858a0c945fb5231823e127a917c6010bfe3142910c033011a04a40e4807d03fe305c312820f041a082c104801b051a4882911c7590f21488602f84270a2e2fb28a1c08d2745449e66686a6a1b746348194ccd8f661e943a34c83851233341224b3187ce07c2301c603166114d629a914292b30e3c4ac49a5a26a33c44d28c82a11f1dcc0bd46af8d5e0fb27a0c20d211d15ee1c8857a95ab19c486d497b8eb225ea3cdc0e30f35284e56a8a1291ff023c47f4aa98d922aa2211c0e5084530b633f8c2c881b17842064c6785163d02037c1a100dd1fd63fa8fb89427193c89348ff942623fa4dac38f13691dfe388877e97ff1b0463346058c0a2ffa31dc2210c75486e06e912492ab1f6c97a488d911a255290bc19d04564dca8c8c02727c12296290858890d31b6c7ff46ed96f20fa229ac6ed0a691c1638288a487f7464443483fa97632ec42388bc0a3df))) (q (ReplayFast.packedGroup 6 0x172421c85990b36469c6bb80d30bda359c2ec80410d6616642ce84431ade190c6df441d89ce1be20cac319009634f436187b5042a19cc024824906fa0d0c00990fb068217ac1238327191e10e43dc87af0f4e081c1078d63077a0b646c08c5f1386343c35381b70d2a282a025c04b069e0c641a88437083a034c64780a7062213d40ca4437995a114c279441d814e0c44069873d09ce491a025c319083a0d4c0258d631b42029c18884e729a9012e20e804b06320d4c6c28327814e0c443c694ba8097107421b843900820d4c08e87b904320c9c14a8dad1b664734951924f2262341c6de85c718fa34e4633808500524c4c66f8dcf05c609e40258254864f10740538311288a10dc21c8353064e311c22a82730512337c69c852b23a231f4078869b1b7a00f416b8d071bd60b8c34a82c48d3703c402285db17bd14ae02085d50bda37ac6de86950c3a234c43e8e7488ab10dc21c804106a60c9c8e68dbd1bd6301443b87eb0a5510de1a98327139a179c14b8c07181247448e682c108aa10dc63e4455814e51141884437827616346f58d071a7236f462385df010a115220ec319086e1074647843381a61ee410c8207139a179c14b8c07181230548e8869b226232146258c89021a0b8c13b80f11249107618c80a7062210cc279852d1aee04944e685e7083a187c61391d105ae360465e8c5f19d6343c356c045003e021424cd3431609114e1928d84886f324c18c81831ac50c66053831108a60c6424c84371a161ab464483551a261e3439d93f88d5b179c98584f5255510de24c8453014e0c441a58349191210dc6894499840e0e0418c89cd042a0634229831907f2179c98580a7062213d495582190f720bf41c087b5042a0df421b9281139a165c2cc8cc11a860d9c46e8c2b040e08640868c6101f203c43178b7a88a70c642f389cd07021ee410c8215040e1ed4229824906fa1ab435c91ab05fa12641a683570e46474408687bd18b6342c3a98c228f7b029c5f783108ea70e043da80f116f645e45914723870200e43da821506fa27343d7820f0e46350a24cc3810632179c35c80a7062210cc01c86ad0f6a0854229824906fa27343d7820f1bde12646d083491abe1c8e0959365077a0abc00d90bb2531126662380451a72092410c87b905fa166c103859923a20b5c0868c7d1a0e380c00f80f1010a2c14171883b12a6254424c87f08d730e0410a8319139a081c0c646ad8702085418c85e7139a081c6e344538632179c229866726020a3466f83591901114e18c80a70622114c1ac834d06ae1a6c30f8cb917de330234dc5e70f7208646408c93051a180416b8245226219de007826c88a70c642f387b90432337c30f828d0c0232b41228355001e368435c826c86331ee410c843901a60d641aa867700920e14229828f1b420c6416e82d718fa34e48988e031472319c6234319842a1ed401e8dbd194a21fc400831924b228ac8b743198632311a33bc43901a60d6433b83551b421a6c3da83810f4e1d1c10a824906fa13cc3dc82191a720bf452991090d4e0c5234dc2dd05ae31f46838d3904a6380a33bc0d306960d542f582490702029c18885970b32139c33b869b1b32350a34dc0a70622139c2f587b5042a0df43dc87af041e1b0c5c9834306821e3400983bd048e09141588a81053a53448dc4677814e0c4494e86f70d86350a339c0a70622139c0ca466f859a378a18cc287004201ac24e83188cb7220444e88288c3f179c14691aa8b1b163401480231829163664b8021185d10be2cd859d0bfe10ba1d1c5970b3a122c1d1452f8c0218d2296c32509e514ae6588d388a0336e434a8d1689fb03cc6f3449b889633da249c2190b2e081c636811321c911ce69c8ddd1a0e1a5416382e311cd11c610c8597040e04548728c3687fb148c1cd43a3a1ca348a0facdbd1c0626c46ee41b596a230120cac73b248d05fe114870112b1029e0bf87af014e1e9c2aa879482ff029c0bf8555040e083c2cc853126e611c2053c0a7036a0f9c2388523032906d60ca85550f5e1e9c6ff861f0cb506561e085970b32065424d817f0452140450087b90f4e1664380838f0d361964307846f0d4a4b620cac3c102fe029c10c85990b3a0f9c5e7849304521c041c789590cb22ee4237847323ca265a0bfc0a70aaa165c0da8b6b074605fc1f3847103ea06541fe8bda83eb165c1078225132202f4957417f8746165c0da8b6b078605fc2cc8bd10aaa081c107859d03de36448cc81f487fb0e8c2cb859917a206d45b5817f0b3a166c5e480a70aaa083c1f3847117ba4f045a784fd0a5a14ac1fe9199255d14b62cb87b9043244c458687b51a4e33e4187830705c62f6453683950c5e01248bc43fd8aaa029c2cb83a307ce11c427e8bdd02fe16645e8867307fa1dcc6ee44fd841e0b6c95743fd9a3e165c3de87b90f5e08643d3913119ee195c58682e30dca49bc66543a38b2e06d45b585550f5e1e9c6ff865b141208840ca861f17b506561e1859b0b2e2f24380838f0f9e28840ca8866836b165c0bf859917a2029c10781b50cb628241f193a707a6531c6c881f58a56363a0dac59703ea2c340bf859917a2029c2aa8207041e16741f090a903de26448cc830d036a349a0fac0a70f5e083c0ab82a9274e196a0bfc5970b322f44a5a852d16d61d4c2cd8bc9014e) (q (ReplayFast.packedGroup 6 0x34e18c85d90c2a065400683c10a5a10cc069835d188634d46f28021050a48fa1aec615001a0b7406987b90f4e183c35283278432081c0898493074628e42384319832a00340248e031a72095416e8c7d1472062c62342558082065400683c10a5a10cc0249181007a311c6de820f99624cfc65241f58b36166461191a71871054e82382568243029c18884e50b2e166c3a2852681a7062c0ca4049864e003602580a70622003402484ed296a357a024c00d032a012c053831101a6357c6a88d431b5a17ac6118153087201240fa81211a8d07d613f8041032a14b40258c8b0042176c26188fb19b6342a0a9c1950a5a012c6458021052e473433382451a8e0b0401a84c318b606dc0a98ce7298e35346ae8ec91a15054e6f18d5c81a700340ca852d0f5e083c12a81f5077a034c4e682970bce473433382450b1a0b040078013006a10bca618dcf195a37bc63e8d07188e36f4023811f036e434c401919081a71ebc10781f5077a09540068319013e034c16f803c81a7034c01281b706ba10e40ca852d02a637bc6838c471b7a48cc08f808525a64a5447d435d832a14b414a8dad239a45bc6838dbd24660b046f18e02863310e43d7820f03ea0ef400681950b3a0c6414a8dad005e4a8c63e8c830baa17247018385231a11ca18cc7af041e07d41de800d014e0c4418c803d06ba32cc16f435d814e0c4463a8c7c863310e402081950a5a054c63e8d07188e36f4919803511f6320c701887519be443c26f827f26ea1ac41b2834082a7065405383110d8617ac0a941f584aa00340ca852d040e083c24c81e9063210e4069804103ea1b0c6d685eb00920d74139843718ae30446378021249231942ed84c308ab336c47d4437843206541038dad0932043413980d30872531c0538311086e30e461a8c1f010e3554404887f08aa176c2dd4455824230ba21bc049049208643dc82fd0872010406994c725a6115421b8d1e88ab034c0db87b90f4e03c448a830f0d4e247a21bc087004a1b0c693811f0fd21f94416880326ea0d941a180131da20b04271435d8492034c21c94c70f7208643d38207239a09142c6801306861a9c08682fd06ca24cc60f8d2718ae347c9698c53023e456a0fac499298e0a7c0ca852d0be231f41ae8c47052a47348b792330582380c0fa86951a710d760db8025010e37bc08f92d31a720b3ca11431989320a7c00681950a5a273414b91cd0cce163416083190be231f46238dbd1c063b2469c4319832a029c18886c30631095600681950a5a029c1888d911926368408f86c304aa0c6639e84e727e1095621b849918c2531c6c78087032a14b4649800d1b4236b4615802100960c641ae884b10a61ee410c87a70b36081c21c804900824b4c13f82550fe20b84418937526aa1a9c689810d134d10de0068da10bd61b0c0ca80a706221ebc10783bd02a7530c1a08013048a0e547a5400d832a14b42cd8599086e469c0a980d306b611546308499001a33ba24cc035032a1ee410c82d9048e47242e4828905fa3592006c5990b3606542968437234e054c069835b08aa31846c8811f0d6610e42ec8041093220942798c2b00424b4c00680891bb2363a279c5990b3606542968437234e054c069835b1b2213143598439052a47349518d890b8e44749898d8c88ab16642cd81950a5a10dc8d3815301a60d6c6c884c5023e1acc21c85d90082009422a8cef010a1264413882310ea1fc49698c2b052a47346c491d71b3912663228d9c88ab16642cd81950a5a10dc8d3815301a600941ad8d91023e1acc21c85d90082531c6c7808708aa36248e68a17052a0e146ce8c2b008a45fa22ac5990b3606542968437234e054c069835b298e363c0128d91087217642dd887911b61154615829522de0b046ce91570d2a344a22ac5990b3606542968437234e054c21c92d310fe20042cc859b032a14b421b91a702a6034c1ad84391a260a1403544378096350c1ad8c8a82a7179c0ca8297048a003c21780350cce0b044e6852d239a16340a9835b1b2230ac6c48c611b1a047c26285e1008e102c43a887f1012434c67794c71b1e51cc6894153832a0a5c33382c1139a14b48e6858d1926325c64f85e10982102c43c88db195217843ba8c9d1b06054a0cac04b06321ee43d78219042a1e9c2cd8207041e1ed42cc8d3d234e35dc0ca8d850d6610dc6b1835b191e034c4e685e72602187c61382c106fa32f417e8d0f26ca0ef4a6382d91ade36043c88c5f021a1774321877501e245644b5824f12b510de21b8319009634f43dc82190bce115416b83a50cce091c146801105fa0ada22ac319086e2734613804b1a7a1ef464780210b32166c8d38d77023e179c8e88c5f0f7208646758d811a1e44c42298cbd051a180433b824488a702140228498886f0c642cc859b009634f48d38d77032a361421c843708a6034c8e884c518be11546758d81063206546c280410b32166c0258d3d234e35dc35980a70622137c43a91d70162359a22ac2d7296d114e18c85990b36012c69e91a71aee06546c284531ace13046c084370872010435991d118be475c43a84df19d60b5c1d282470022004c15e85d10689114e18c8d810ed206546c284390bb201042cc859b009634f48d38d770d6600f416082d71a1e33ac34a84df0c8a4fd221bc195063236140258d3d1b02) (ReplayFast.packedGroup 6 0x29de105820303d927fe3d587a10e8d0f661ec83d713fd29d60ee81d104351db624c91730b010c6e181831b0ed9228611588a094d70c5c4944a67a1fe198a531c52d0ba528fe28684289443176c6e14303808a17dc14280230bb60c0a505c5db290e36c2181c82b0c3a0c0c7674a07808a17dca0f430186022be2500c5db254a113c8b088cc936310bc13849a78b2e03124b5c18702ea086a4add319043525663b987791ffd254e752941892a301d4115931903d925061028217022524963ae854a923f1e8c3d986aa893f454c1be85fd0c61112e2e1863d093e14a42254915a832434c401490f89260d0a485c90716b617f431b45478a8e3d022f8cb5b10ba18dc2fe85f091fb19145a448f787620b7a473c75d0aa12376193878f07e60fb2461c1a31047067c00d41798cfa4da20b7c03302de05e42cb88230186072402748b788fe44f2447c22b00e24eac10d80d701fe4bb40f548818aea243a163c22d01b60b1c086487384064b7242ec3f502c2086a42ccc0b0771214ea478192909708b4239483d8462036c10d482d9f72298a414c43d0ec240d42364825874a4402411c59700664bb406147f1864e00344d547e9a4be0bfa02cc05900aa086a3e4c20b232e43dc340846a8f8304dc36694528f7f0b64a5c44fd804613f23dcc047050e1ee23dec5d922191ee6010806a8f6b49043d7c16d245916ce2d987c1136d1e9e27987998392086a3a9c4f527dd114622887531e8a131c7954753897612f4798445188a23d22396c09704351c8e55a90d917111b5622384450ca2153a238c10908e100360068a748c07003430146c5801a47a235cc00d1a051a6e0068dd48d27003459e4673801a28fa331c00d14cd18ee00688b68c2b00343314613801a51ba308c00d153d17c600686108bdb00343e44561801a15822ddc00d1985167600688fc8b3700345974599801a2c722cbc00d22a1163600686c48a5b00345fc452b801a3872280c00d251d13de0068ede89e700345f644ed801a450224dc00d17d112660068ca0892700349814473801a4e22238c00d22f51156006939288a7003499c4439801a4c12027c00d009d0bd600682f4886f003447b4433801a48aa217c00d24290fee0068798874700348d94385801a1cb21aec00d22ed05c60068170824f00340934327801a1efa10dc00d04350c661f3819d0aee4ca2188c22107a60fec31d42c7801a02e405990ff017a08ac1fb80db0436299c98c825d15ad0a3e0068a7508550016005800501550956349915484331b0ca31421580a20a4c95b420788ee29da0fcc5cf0b9618d20fac5cb0c650656a0391b082431c7c069c5c9238d02c616c91c8814f1724122404b8d66137a024c5cf0ded010634a86d2801b04842cd859d0162003420c94d100820c6427b8246808300342cd859d0b8e109a006c195031601042f385d50162048400680a70622034c0f387b904321e9c2cb82070b3a1a9c0868489040e086408684390b2e43941d18471092636ac969804a80830034053831101a6079c0ca852d0f72086410a87a7040e1ed46fd810d00821d146038297138609141cd80130c261aac86886330b9e4e6a020c1951bf600340588121014e0c4406981e7009210e40208e031b9a34d463c8c431b721764023804b81e20a144bb40418f4e00340ca87b90d4e37ec053831101a6079c0208439014e0c4410c8597040e16740868ddf21ca0c9c6e040418872175c020800d032a1ee40588121078214b421982190b3216740fc91810482091c139828900220bf40fa804b04aa137c413863d0c860aec24d425590ea23346528da50a0235a20fac04904aa34e2025c04100961acc36a8daf0ed607d20fcc00d014e0c4406985970b322cea058c0a701620c42090c4b905460482069c0a70622165c2cc80d30972160a090c1950a5a0124025859b0b3204846af91a7246504860ca800d078214b4219804b098a13346d740d381a6065400683c10a5a10cc024804b0f7208642cd85990242301c8c0803d08721634020828f04920bf40fc8d391a1634d460f8d170bb2469c96988fb1a4e21d408f86b3104e137c3f2863d19c6020415d41f98f4e1ee40ca8c070d4e10e401e91810432081c0fc8c2f0a0236e4163810d18ca0b4c0788940858f012401e8dbd009636bc3598195180e10e42ec8041006a126494b8cf31b520b1c41e41f984321ee412482fd032a301c21c80410a5a460401e858d0f4e1a9c0248939041e310c34a81f9006a126494b8c1b186a0b1ca4641f9832a460410c8207021a0c52090c19503161ee410c800d05ae44c416e80d3014e0c443d38207021a0484353831909ca07e44a78d1a8633048421c828f00821e9c3dc86a7032a14b4024858d0632380c6218d351b7217641074319832a14b42c6828f001a0b5c16e83c10866012c18c8c2f1a2e36bc6328cf3023e114a18cc28f040e086400682dd021a0e8c2eb8041001a0b5c16e80490096083c62381f51822306c3598cb4841f09e422a4121801a0b5c16e82c1032a14b485d81211866373468d8c6919ea36942c6808501e24d1c8eb40d3832a003405383110432081c2ce80d308721d140c58c0705ba04349dd8195052e1ee43d3943681a71ee430a87a70c1e1a940208195001a0f0429684330432165c10380d3230200f408a90e5074611c46f2820f1b55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4841608961233a00d40848101011e0c4c2e385c9057a0324936925b0336438c54f496193ee048416082410b9225823e3c12119250b0e16180690f8e3a8a54dc5fd0e3127de0908c5a90b3017c98c48558c56471a090c3d110aa0484034807d022221644448fee90b32154354812100d201f472380eb04e60a347ae804510ae3ff242ac12101d61a34139806908fe45147f788551ff6176c42c8ff11c363d742fb807d1c8e008c022941e90b303ac13989f700fa391a42ac121228a03ac139828d053201a47ae8ffd1c8e3fbc022885682430b04090807d07321f7431793bd24da371459e86790bd62a0442c41218582048454d8c2d006a3e7c11886a91676040411d885d21fe02cc1f8937110a930b66168a9a96872e9c5a1872713f130b601a82c10c56091a4efcb8515f22e1c4ef8b6095370484075868d04e601a403e811108fe12048a28a9b276a44ec96680d9108e0a242388a87184e01b6a05806c984f176c2eb900a950f01a48af4847a59a036406b829d25be386c01c937725da442c40844718bde17dc2fa842b1ec10a4e034884685233e847f582cd1d550486160812124b619fc543829308e20a441638c2688e3048492d8a870526023c12e80db07ee30b43548471006a23c2616c12124b6036c61682c124a90a4e14989a8950f4b94090c2c1024201f4160927b1a3203ac346827300d2044461592cd090248142e692fd15364ed421b8a87228a325c64d8e55202240bc4fb900c992f145c635cb83171a2e2c0bf8b8695370b046354a6b910e2efa38ec1c5170d01ce38a837a80d301a40398a6a8603025c54d407380e601a48c94079a44a2c3c636407380e60b045be8073052e01e4039862b0e3901e618082c100e601e4439828d05f90c0e32b85d280d301a41814c938582199a647c5d3257e4eb2645d245274932262f3919a8ec70efc3af8762990b178c29686f2990702442364c818a0630da034c06900e60b0463ec5e7260101a60348073052e4b7a63cc08d063531d60b98c3680d301cc62f806898df2e8c8e84c6d8c0214aa635c2970c564baa634c3a522da1b5432b4c6584763186019914298bf179c8e842b587e60c9c1ae82b498a7195c7c94bb98f56314a561d0ff1585041607f810500564eac0598bb898b70b048b74c5788aa12da1d6c6530759314e32b8714989704bc4874c478eca44da621c7d90d4d30e65e384f6986f165c0644859a48619e43d68241048e0a74007801116ee0aec42c471f8e3e17248e843ad875a0ae261ac58d096530ce0c4818303d501ce039830086e30dc44874c2f8fba449a615c205042e0432613c6a70fb20fc2611c2b7057200442e48246983f14b48e54c1b801a10b260ac05904d1304611d859703512fe611681ea86e30dd41b8829c979310bc2954b798b9a368a111c039044521561f4885506862de2269c4d30545286e01c910b09d2286a59bc785179108ee0848101043501ce039823b166e4a845354bc78f560ea41bd485987d60ce442c43ef801a10a2039cbf907de08ec160807287df08ec1778a6b17f22cdc93687d90d520fdc03482c100ee042c5e383ef18174eac4b54c058b16161c268903297f308ec5358bf9166e49b43ec80690582036c6a783f097f301a411d924e97db196452f4b378476459258ec1cf01722ed2533c23f0482003c59b493b885e09ba11dc93b24da08ec3f086a925424a2424243ab89921142169c451099a42e215ac75f0ba508ee11d893b05164d5c169423b927630f449d806905822d7c93687a30f421f841f883eb04560e9415a82b3075632649768b1d053a16ac12f8a67006a08ec0f585d3238a13443674b1d80d20b041f8893b24da0b1c3f086a905122c725f4ca8119992f8e390912897b34afc1df87638ec6174a5ebd2bf077e1d942574bd3806a44b25e7c4d50cbd2f2e22a84b297931e2c19347158e2a1c442e94bc787ee0acc1d58bb9a1fe086a5a4c75d034a1542597c651064d2b96572922694cf0bbc1598a6694431c6419348ad864e0efc2498718862f1cd43a18326862735942e4919a80d301a4181c31314b10b4e354926d24b622b2039c02f048601cc9ac82fd002e4a1a167c285144101a61808bb9058209cc17082cf062e179c5be828d048e4c0418193571692003c00e9201008a0b4c51b88310ffe12740348b2f1d210c5e49d86a924da1f8418b828b00fa2c769ab8484862f2ee45e38b1d127649b43ee934f1f8a0a7417792cd062e2dea5e3c93b24da1f84354828926ae496c242493b85822f1c017828b048e01cc695893a978f2ee41608cd312750b3e5dc82cf07f22c72167cbb9058200f414b8289052a0b3a5dcc3010582471c0398035172a031416091c700e62e542e480351a564a9c12e87710036067c5dac3f721fe20f25d9caad0f290b4e84982d31d952ec6102821702292d3e08a821710a12d3604980e896771ea43dd86a693ef008c2ed907093d32e644f489f68e0f1c1c3a3431b82e605f410d4305a24635f2181ce7305a6382a168cb3b1d990b3e16882cf1c1e3b8c74e8ed706360c141814b499d320b4c7c44b3d999a4ef259dc0f501e239b259bc5c704dd2cbe16980f11ce52c7658e82d1059e3b1258ecebd05a6416a50dca1b0b052c2e124802d0436440c2954ad78fae1e42561c19f043529ae1898a6a953f09bc98c91030435) (ReplayFast.packedGroup 6 0x330c14e912304621812661c07d06792fa6353835d8cf219ec5f4433d80da0cf46a3835c995308c403687d9116e247c8f78cdd2216050c408435d867a330c4e6833d867a1f6493686a712da0544654433d867a01b41ae8d47817646b26a1c133043534f6016827b04ea307269cc02d1a1a09dc6124d359fb6396c13b8f729a57496c2f3924486bb0cf41ae8cc382a2179c4e0c84f23564932463d471261e455a1aec9cd067b054403680eb067a231c05e89a913820d7457182d9228a523c1de819f25a200fc5298587198629b4298907d1cc641ec83185d717bd31a60cf823a86bb0cf446389a900da02ec05a80bd07e605443ee86a9276a371408481010e8e0d7437284f311e1270618288c7867a0544634912315c6231c11183ba918f31a4891806d067a4a340a883e105ae3e3c4638a5312d22702111c84f2596088c92648c7a76a1f746e2874706ba1b944634cc38b0e2c346478531143d323e7318fe7050a41ea532c9c507b62992634c33d07e600bc354810300e2330a270c01903461382602c7dd0e8d2c3682c8fdb050a396a19ec33d14ad293e5298659149d2a2e7aa86590aaa11bc9c746d3808a17dc3694a8994b225a6714896893db27b47ae827d1ff528be7b98fdb04f241624f5d06f1b0e3f8a4e0ca5313810cf60a8806d0fba4ed43a3833d11ff02ec9e8433d8fba1a9c33d8679276a1d1c9368ae3116e01b437285eb048a4a045c992a300221b0489189eb088e51a42c0910682a30cf40a88481276e15f4354860f0e8a146c5c189f517161c044da433d80da28bc05d8151090208d45b187e115162a249c592930316189499b811521c219e464788ff257a0cf49d64a8b82a24a4c3a28a569513054424090e10d5219ec3a2931c94af2e2c5b08b8d03f62cfa037c06f0b11293e5278a8b151207ec52b4a2f82a212049354a099a56301497c430794da282458683070a6505460a88b86858b0b8c1624a07867e26fc1a048c7a3b22e4a16dc7972446160a0a8c38102a20b6c1cc82970fb21aa493686a708de028c0e2430585ba01b216dc1510b3e0e0403682db060a02f41cc8183118e11bc14b82d9047245145718a07291e0ee42c3853118d1281e05e8a2e860b0b6c0a8859f070201b416f8295052e08dc11c81112246267c571841308de44d450383051a56060c2a88531145e0eec634d16d092e0b4c27c89a10cb10c1616d818b03060c125a3c2d923aa2e4a16dc151168e01b469c82db017602d405e83c1070208c460b83ed1a6a1aa49349337198a4e2c3128c8f077e19e463485551ea90c0e92183029a730a6c4d44b4787820e045a381111a6b11bc32c4b4780fa0542503c39902a305445a38a069a472b7439e8f96968f493c0a88b47140f281c619c7450735281e3ec86a715c60e6c33c867b140d2d1e0c583c1022211bc1c08658927f2e345b0893f13e9092e580824b168d0b4e85c82d321621142432c58b1382264c1b48865050a2a3a4f1c59f1a4505461cd87450fba08c41c0806d0d5211bc23f818b02ee14746e286a724da09ac2138a1d13c6040405e82d925a20544517c5910cb1278e3ee86a70cf249b457185230b3e0e0496591231b4628bc2c585510a62270432c80d5060e278a4f5c3ed13d60b7a517d1230a46060c2cf838100da28bc61983c10aaa3cb2695d1af0b0d349e22a86729a47107c2b18565141d27764ee871c945f28bc91d49dd93ba296255ec38f1579347e3618b929a372ab41934a818c5e1f6459d93b51b8a2cf421b8a809a33386c2ff816d084d345e921832699bb480466e92c09a27042c081821a93a7274c55c4d0f8fba3712685c2290ef70f543bd4d0786b64032681c5bd0462016441e826c98c3318418d4cf9943a4dda036c06d156933de1d4834099eb02642224cf381664eca677c3a90b39212e1f8884b07d514ee29d858093a70f4c4e94ceb8a5a4fc2673c75b1f2d338e3d6879493af0f541e989d699bf35248aa4c538f56314a555c85d128a4902376c6ed07e10e261c883891555336e1f98cc2880b177c2028660821f0634929810e99a70924135842f805a10ba55cc6591571332e3018c1a958700ac561801a9987230c4b543b3876604cc1a34a038eca280a660c1a51f5932f61a18c189973070c5df4bd1a5ae2f445df855f141132d62b28a689943156c5c34bc394b2328457c470f8e1e0ad2389c7130c19280e2a8855309a212ca4c9cbc51326280c5e19105177d32ce80f8cad9e0a0d4c7e94ca995f229642d28b3e8f8f0fcc10d406d80da1f1c3544a0795021e42441c03309e519de6ac924c88f311e46d8465d84fe281a325c241047e171c33b40898c96022227fc5df098e1dcc32e40898112113c44184fe9943092c59f4c9f8ca60c9a090c1c514bd01b664f806d0fba1204237812100d20b0435382410bd633341c0871c993f01b4090862905820902649c3831495316e2f48412985b070c5454a9f838629b251fc00d147e086a4fbc241047e1724008844692c32e1c5c689f50ace11c694f8b8680db048416091c900d910ae7fd8e4704fe3d72036c96125421f1c9da812113ee11fc3468069058239fc89d8c27150e213c0758a9f048208fc2e385cb001e004c00e842b04da1fb41bf8471068a0e74033806d0ff209fc4458e951ea251747b54a9f909e0b0411f839b007249324b0c7c71676)) (q (ReplayFast.packedGroup 6 0x44d2432c97911d5218678284cb203d214656391c1158920f6241846d1db2425ca0743a187422e1a0fac5cf03e920be1059130863f296418f8b8882a3054452d482b840a07a2103c92d14f224b449882069053227c235479b9d5e0094780471f94b22e2c30b8b888e074de49a646f1a17a132c85b46e59f5e21d217dd3c900a24f1c06d82fa87af1c5496d4201840207a212ac5d704a902961eb80a48d1705849cd45998456166233cc069227519be1e889d68c370b7438f46058426312a2fcc0b316390b1e03e82c687171f3c1c545f1804e19ba2d2c06927f515e601c86f08adf34f469c45538d9633da2a5c2d917a50c4e16c83128a631a0441444ab87ee20f2248c7db257512060af879a87671b2c1d9447f874a172c16b85c911e60af2217c249085d10ce0118de6880b19142fc433d859a2182188c27f10550c1e0348ab4860b25344e842359f66416c32284048447417c78c84cd20e5054657d85a5168104de00884908213326c7f6406d8212120403684ad276e15bc2bc857d16c604dc51480a3171627d45c08b85071e0c4209bc10909021812036c109090201b4354406f86c22e02036c1090a4a04249db8481046a1f8403690e1198a19e44e68975022a368c05e80d9026e05449c592d1257a4e140374151821243842fd931c826f04249db806d21c227344ba80bd046a120408a86791b46331499b80d925a204dc2a988a482171c0c4da410982a2042492e806d060e0c14085815102c202ec0848223276a2b8c964837f105e3e5a183c223060a042c30d846f00da02f40848ae305b20ee4183422382a20584084822302a90c16182810a8677440c1bd423da5da4c9a085c23d224605441fa884f107a042c084822300da4ed457192c906fe340c2e385cd0b9e10cc96580d722460d7c1e083810306152c5458b86860f24fc5c3423d82a2042c08493b503164b22085c10904460544085884f02ab179c64586368217088c0a881550d421a8c081810b047a08542f385f0847b088c6954169871e0e34538415582124c1c0a8891f04460fd41bf86011842340a084c15107ea01b40aa8169047a02ec05a8101020e04248818397249a148c3d3423d82aa1f746e2822302a20fd411e91231a062d6a11ec1550fba37140a88223139a49b495c8b5a82d301b40a881550fba1aac354862924860cec8f74155844605441fa806d02c2186c23f868b276a45140aa83370dca08f405e80bb04764b4412281a70b8e17ac392830707020db40b484270306161c28385170956264c776833d06c10c1e0b0924d120e442c02e939918d508f60a883f502c2186c036822308fe1a2c9da8ae302aa0cdc3728339251a4b2c9d6823d0072490c4e0849906da4fe496580d913820e0411889c301ae448c8a2846f27b20b7c89a82b11412174c18385510c1a14c421485070a2e2192372cd1303464ea20aac16107ea1b9405d815504751bc63fe949a8dcb4514237823102c21b94965897101b2035c88086f1249a0e0444c824500260d14a6185cf0ba2214244cd1450b8e17242f58851a5fa0afc40882df09f20f042aa8f2d170d1bc601c90ea8dcb05841fa80771a260556099815504891a2e30d8231044605441fa806d0d421a8c56d85e70c6e491424d85f1020246b4009834519de23da1d5c4bf075642d230dc2230c0b1aa403691ef002646b22ddc01504d912ae2c38898867b09e4547422380fa08c460b8151072605840c6806d044602f419e85230d16497219ec0b5072601f41188161031a0cf413092d126ee149c0959148867b0e4c03e823102c2063414e816d0dc9088e19e8151072601f41188161031a043406c80d726ee088c317925d1a3e2cf2111c151046201f408680d7072605840c680d926ee088c036433d80fa08c40a8839302c206341fa806d0fb22a0419e80bb016a1dfc30292bc867b0e4c03e823102c2063408680d901ae4ddc111c527229204ac11b93ac82a30cf411187d9046201f430d810d224630ac4b880d902a226c46368ae282a30cf403682230956054403e861b0462043406b920b01b24ddc29392ed1856213c3ec88b7053a25d455692010b764fc43c8878f0aaa1bc422cc38308b11cae423838f16a61cac5064847871e2f6a378c3c1053a183c7aa8b428c3701b40a8833d00fa482c11882230fb222dc25580bd017602d487f861b0c0a1ec40168b3b04921b9463785171f2e4fc44df814e8c370cf40a8806d017602f49058223095632a4354460580da02ec3ec810104761e9c91084ef18621a9a111c4ab067a054403686050c4a088c05e80b5017608c403e8c17241643fc9108bb50c36040411d8b0b0f6e442c37285170a22437400b92008dcb149c83c8cf88c3701b40a8833d00fa181490582310c4a12ac8f78bb110a204b40a1891f1021088e19e86050c561894255815100da08c403e92df259a1bc44ba9123022230ac42780d701b24bf435193770a4e088c2dd85d30c36295a302c4ab067a054403686a91676181405a80bb0202042490590ff192e1e9a302d3b5067a267c255815100fa211a2a5c2d7120512ae19e81510fba18bc540926d067a0544036862f258645e43ee8605017a26a414e824905ba0b6411c802d277a28a45718dc509b219e42558b7713de042437286c123aa005c608858b0a9526a631789a88c0b054419e862f277a) (q (ReplayFast.packedGroup 6 0x16ac236857f24f633ec60c47ed9f9a3fac77e8fdd023a0d4c2ef8e871fda12e46754727928e49d21eccc7d0e4e2af41ec83e918ae1c9c034879b08b20d94920816d161e0e9411985e70cce091c2938273001e12e488b8a8700d2101e3f6806b0ff22004887887f080e3d7c12b900087b303dc4399139181a489439386a10d4601b41ec9065248205b44838b0f0bfa08cc2f38247001e004c88b859d152a49ec66143d981ee21cc89c8c0d244a1a84351894705862f4c2f38667048e308c93d82730c4a245c0098439056a244c3d583bb121e05b45878a03046612dc29383d909f1251e42a866687b301a467c83d91ffe3bfc7238c4b1eb924861198b0e8e4f01b42f39301238e21cc89c87271b0d245e642852d131e4fc2489d18f0f211c9e03689808d57248448b895d0e4e261a256c00d04360a3c070801a85a30e0c1c78b5c8217490c25640f782161aac036895e81eb0b4407a80f71c1522967568ff501e6391a085c10b0d57363c22c410b821609cc1d782c105ba0b6466286ab0fb233d21d7c0350bce091a085cd9102150d7e6b788a4821733bc3338d8f128e179c307806d0d1a46b48f38011002648944398c0d2272042c93a82d712562bbc1d78c508217251c036835f126a244c085892686bf331448f89470d1a2bbc628835f05ae0ebe1d78d5486bf01b469a8921086e3e5c87c835e9b331c544834d9194a6363e48f89069b1b294c686477b844a1dea560cac9127a2b0436e8abe98232e044be8b8b0dba2e0a589c0bf016e43fc908472d81261cb254ac4391821263e2738bb2931b04ac2ce496f988e49ec819495f928e25f2382c997131625bc4af898d0e0a263a3e6c6f519d61da41988d7518ba34346128d7f19d2177c07887cc9497326c5254109a24204245d986f5193641fc7bf90851f7a41743bc82e3162504266868ceb0f2e0422355c27322421aac66280a31fba39147f58fa119ea008c322876927ed26060348a948d272ab48b145098a121a4a394c9810e522e7242cd0f110b136264be830d15f11b967248e071c4a392c37291d69b0f47ac7554cf989ce33e26c2c06d1b0348f4353435d86ba12626b9c7830d891d9e1d887669ac7425c2c04d5d8ca6359251ac1c51469337e1608fdd249e46ac16b8efd099a35321d7c06915de314492791ab05ae177c4a38d63075e337c6ae4d6f850235ca452c8a504f635ba6becfdd1fda3f9426088ca9aef0c340e14b2d9ffe3ff43b98ff892eb25d48c3416b82d62cb26b9c2751c260d6471c4d6f9caa0d6470a4d6780d2359a641c08b1905359e7868ef7059a3a3a6b1ce0904ee3a5a6afc2e30621357671e82771ea535567228eab080a3e826a8cfc701e235426a4cebf075e3522596c0e51659232e7ee8e451fd6232c7f04cf599ea2c549c38b0b19e9354672e8e091b6a397a64fc2e5193e1dc2162cd511aaa39747ba82c51f6935568eb8d4310f2191446d8fb7211e3ef26a8ce091d7e3a840118d389a9b3f747f58eab1a7a3e82162c0f105893526762948d1d81351e3d592da9a87009ca1d4d3d804e34e6322943a9a5702542244cb5a28e10225f8c43f00352d8e3ad83e895cb07c4a56879683ef4e1ca4781f694ff172c123454f8b16153a252c4a516d91c3ea07870f244d292e8428fbd20d239a42028ec68ddf5044572424f92d201b434683051482292c7ee8e451eb63fa41278b6300460114903861c8dcf1b9c37785d29397272c53f8cb5110d29a65348a6d17e2271a689c597018502267d990511ee6414c044904e9a0703cc76344af8b1a12ba67cc52d21051c0e33f870299ef0ac42e94cf5a0a63dcc72d8fdb209a416c02280f710ad33be01a91ac99bb19fc9ac4c519cce3df413b8fea95df3f7472e82771ee91d2e5779078846b2c5411a409d813a1d2c628496387e60ad43d5830309260ee211ac23520990e261c489628ecf194c3b34cd988a20d0a526c3831499335e0368484998711b42424ca98bfe306a645c46b01ca4ada4a3d1e3128e3f8a636c49b0ba5305e3448c1698af01b40634c4b899a4ec260bc0e705fd304697b85d291c718044714bdb864e180c38c4bd380d2402c7f782d51d5d019e0118066976b17ac8cd4b638bb6177c84043af804600a470b41a9875e06a25a0c059256d2cf6228834496773e2c5374b2f89ce162a2c3c58718ae13e258ec0d51731099e386868704cd14de5b7853717a906960d28cf484cf099c1d14b0b87a6452a100c20904012bee0ef81d304352a3e3c1849a9517321c69b83531a11076e0ed81cf04352a062e3927094f33bfc7ff83531f9d29c6782835b203d11460978d4287571b5c89c892285a70b4c22884cb075528a69ab8482940b1edc3d4874684cf099c8dc49ef92ea110a4ebcf0109763c1a4e8c2fb19ad151e2a38d2693833c2c81783531fad26d64a2834513630ebc16f49a9a1f21b0c3e3c133025e1f1c1a0499f92ea11224c9cefd1fda0d4c7e649038fae1d1a378d13312061bc24bcd3490a5925d63268b2e929b0d6c817493f927e2662328c64d0ca20c5a49fc53906c11e6e3cd8029004e3a3a116c22d138524c6a498cbf0d0a486a496c6e90745226644c927a920744cc50284c921a922de45b902f06b23c2a29ec53d096923ce1d78cd9068d23ae94491f91ba122de13e88a59dd20d647b646358b9a172431a4899a706) (ReplayFast.packedGroup 6 0x130479741518026006461f82428213017c317810916b6324c02f862f0e7618a408491ab06bd04260a8829d0212054602f862f23ce21cc218805f0c5e188c323862900da1a340a891390c090546439805f0c5e148c28e86230c8e18a43ee8b5b122646b4009913902a223248b684b1212e2082218c05f0c5e199a084c05f0fba04221eccae31f2d0eae1c7838316a90b460a08147039a497c18d42c58416085c665424fa236121211ac38f171504269da926d120e093a02fc05f02120a74529805f053a2a22084d3b5120d03de4f1860717b90276045846c80cb022c18d405f80da03dc35186a10756019411582350a36148423d85af20f20b440a0814702e6042402f83e107ce072c0f086f5013a0b141fa843116f50b1610d8c35012a1b5204ec2d7013a085c2ce924108b1017e1d5806501ee08d42d782d102e6051c28d847b20f208ac162810901ee01941d582350b5e0b440a081730a3611ec83c86a30a421a8405b81c925da017c10b8c350daa05a422c862b120e0b645dc410981ee019403683ab046a16bc168814702823374290810907ce1bd464d8d891fd90b461159225162607aa084c2350a3603dc23d90790b5e0194115921f028e05cc08482c590b207ba084c0f700ca08d42d7921f028e050466e81730a3611ec83c86a30a420eac16086a100da1a3405b81c925da017c10b8ceb186a1b546be830505b2042211ac065075603dc03682350292149c0b682d1058a0b7c0e583e70dea0f645bd848502d64bb407088a10863326c69b8c7b01e231121ecc065046a05241d5806d01ee149c16882c505be0f9c37a868d14950b161d582d700da03dc1d58065046a052429382d102da051c11582c508b20f62203c0f11fb10b160f782c526310f6607b8065046a05242938147028233741d5806d05a2179c35186a123ce189438782c1039a1214226816b25da024c4508d75184a35fc6868c5d1ada03c439b42d1816e4bb4162c16b090908d6032822b075603dc350846f00da48944398c0d16262c3c2d588a103d2270c0f58ca9078215542ba93bb08da10c49e68b7b05a2089c2d388b511560e3c29b421d802208dc6a0844880cb03dc35083ab00ca0fd410e924102561a8c2ce806d07b218ac483871505621eac32b91d30e2226d411b814f22160c6c27493af199d019610e83ab01ee0f6411b86a10d4601b4032847b046a448429085af1222053c00c8129287e03a416f831b0f6e1ec446e84590f9908d607b806508f61a841d5851b043a0f6411b86250c561a8c03682d905ae44d488585210b5e053c5d98925161604a437a8c9b189e10e441b870480cb03dc3f680f7080e08741ec827307560b04346850b0a4e12e427484ef046a31bc6a682c51d8a3f1c7be8e6720ce421483e8027008a01943fd840c846b189431582c10d421a8c03682df1766474c34689630469142e203821d01ee0f641d582370c4a18ac35086a30a1631bc8858517029e04a40958bd907da2ab432a86ab0ba6059c22b89be8d5701b42e8872722c6121421e86fe8cab1894315830318a61f34367450b843a0eac03682df0a2e50fc86e440781ee11bc395840701ee0f641d582d705b2087416086a30d1a149c25c84e909de2ecc585904d20b63af482e905723ae451c847440781ee1fb407b83d907560b5c16c821d046e189431586a10d46183c0368517029e04a421c84070d5616447ed8e5b01e23af2203c1290c4a18ac35086a3155a2ecc3778a1a843b142c0b68b0f0466149c25c806d07b20eac32a82d706ca08746378873227209cc36386fd080e0e3c59944078f36101c3728e528dfb0e3c4c346c787560b043468d4d00da3622285c3d901ee195460686250c560eac35086a30c1e142c1f68aad064e1b1c8b185af01ee11bc39580f70caa183c1e0846f0cb22d0a363c52d27e2145c54d450b85ae0f04606922500da0f8c15a87630752307c37e916d115a145c22c88c90e51087607b83d90756195416b8c6f181a4894312862b05821a8467f818d043a08cc28589071a32115c5dc450b8c4a18ac35086a308de183c36383ed155a0c9c37e850b084e149c22b84b90e5601b434688cb1a9227946a8881713211b1e15a87630f56142c3638bda8cab03dc1d586a30d4230341ec89170c561894489885502da2c3c1198527120e1c44912843924820d1488084f9171e1c5416f865510e644e400c8a0890ab03dc35186a107560f643158625244a10e4606891712261ae422c8821962a20823f6c46f0e5510e621c8cf715290f668f383d88e4f13bc9f8449981260c6a1ecc3d901ee0eac351806d0d1a21cc60691390bce242c529872709321812393c0f70bce242c5298873227230341ec83ab0d421a8c036868d190a18161828cdf1fd91266547864687b3479c07b8d4107561a84439913907b24c742fe849919de46b465b82de87b30f642f3890a87b3303407b86a10d463214439913915b635041d58a5307b2179c67791ad0c6e0b7c00880130bfa0afc8b984b5119205421ecc0f7181a1a843518c8510e644e456d8d410756145c2908a9b19de46b416f801100260afc8b984b727f90eae63e83d9045606ac07b86a10d4601b44398c0d24222c3c302872714a60eac3f6472784562c3c35186a1242218143939225181a21cc4508ca9227201b43158855048e2ca400885af2776)))) (q (q (ReplayFast.packedGroup 6 0x50c0a593ad0b0e0fa41f98c6089c3138416e8586926332fc49885cd1981216e0368961195226f414e44e197c20fc41f4875b10b6161c01a824711e2172c2704a2980ce008c609485b8b0e0b7442d858701ae498242dc85b0b0e023c046809f228a1bb4607861290b749842c3c5870422307c06c80d726ee442429180dd0a4220f6036857a8b0f4b2c03e8077188201c466d81750302148428b8c1f228a08c49e992a30b9620f41fa874f167a0dec3d187ab0f22161a41ec517259601f46208c4f2546171c65f85cb0462044c16f806d00ee01c466d81750a4248641a08a2910b620f2627cbe125951fa63f48906822f070c08b4c45a692243a620c52118810dde1bb837b0c1247b2620cbdd188208c4622817507ea2394036807d0a4615ea622cbdd00fa31040ba84ab00e209a4036852310323112625c8191b19311631c890a98831484891820b00fa307c118806d254645bc4e685cb05ae3084241928918ce2aac2918a5310321c7c7f44c3f8a4618e260fc18b17b928661f985911431305e23889f519422e1244ac5d10d150bfe95882ff182e22525fdcc2b17f530066838f0097f7448c1f74bdd8a422f6e11886af80da2f6c088409787ea2174228809683534ebc3574097812e06a25d2c1c517492f6e600810c974b2e9c30b8ba4844308848db44e1811e13825ecc7b10f212f5e1f985911a212f5680683511fa12f4e10881390e6d2f367ac83511ed92cd67fc902b06a23f52568c03504892b3e13f902e9563390c70a83531ca92a9e06a89909433367c69f8353192128568578e871e7922ce459828504f238ca0eec0c703ba269a504ce8f1d720d4c75446d98db22cd2487ca09121d142e06380330a15279e26384bb204907ee5538acf15a207ec558489793ce285450c92e7112d2f0e13f8f649773381c13f8e94971f1ecc8984b558ace265a34ecff921321a74851420f8bb6083a424ce7104ee3e1a411c3b71092208a51ec30d14791836193860d0eb928be36d876a940705141fd49e382820fea330d021098240aa1edc9e307b5195633086549053025441446d3945e52e210ac2770da501e610a8078841f008c10742a584f20a92388c27d0e2123ce5ab8a028e5315fc39447278e761c9a0fbd13503ed1bbe04b88f28cdb48b433646858d0a1bba252c57509492d1e27a929c845b02f4116464f8c9e2d52561c3f315850dc63d18370945f0b745a346d38d2a1b4a03ccc0d00f11e9e01987a6841f17dc10749ed812249da464c9ed145d19b609a8bd6859f008c167466b8cd619b441342439192090c13e8eec9143135c4504b7b829a051400d4b6fa1de41a2475c8cb212e23aa5aec343068204cc8fe4b5585e648125a9c393161d1ef6a4d86fb02c2198a388c7210f790de62e7871106f12d0e92f868722612cce9bc82650f664b6a1fdc249005a0fea168c3f705a12c9613d91f496072c4c581462f8c5e39e23f4c7b30fd113ce01c84f296433f6c7f683511f992c4e5898f0f06aa3ffa589c35706b23bfa581cfdb15eb3fb41ad8efc87bf45c442942c584060b121edc3df07b52bc689284670d0a10b2544ca89099612f479b4aef84fe3ba23e3d0fd1ba21f1a430c861203122ae23489b711552ade39b889f22492a6e4a281ea952b2a2486284c51e712a3e8108f09098a40aa544cf3f218e12fc8644a71868a1c12178c25d05e129862b184ce94a309749a647158e2a0e6a525c01328a6173ca2d404f83ae072c0274a2790b611b2511c97d06462e2250dc73708d528261f9833e85570aac4a3457b970e2e245c58a590af62dfa501d43f1e8d0fbe47283ee93cb0fcc63445b98fb616e24e7c47d1c0126f642f8cd4933b26744de485fa512217a4c7cb2501c6039c2144905920a4afc4a348b39d0a09dc7cc485f90be386c2e388b292c7144c9ad48a5852e294207ac0f511492586080939092bf003c8d648939126273a4aec4cd2005251e92f82f685e30bc49a649299ec6406c13f8e4c90ab2154791909f06a640ea492c279050a38e248dc85f136d245e00882448abf27d45c0855f1709242e5e1871f1ed123e65d6830f16052376802900d097a401a465d2891db2374245ec369097e2bc245ac9790ded1c5638a8704915b2fe406e94749157119c23280e511792286283922c90bf4a2470d890515ea0bda42cc2892341215642a8f1106b6410a42ac34f06a23cfa2aec9a10b22157416948538afe2cc241bca711fe92086105820303d1205e124802c8ec71d8c54f47fb9f0a39bc8448fc111f2428a3f6d3ad25951f361f985908f8f26dc134896d00aa11b23b1c92914c211dc52f473781c23e0a395c05508d51ca60a48b30833f492c9d3819f21f11c3e3d2915c8e0b2adc1cd46ef88421c4a0ecc1d9039a086a29acb6f179a2f5429a8b528dcb150410d46cb93ea1b1e1e38b608d734d9437d86cb270d1aae00b945a8cc32c8485984bd2179195686a90b70982433a317c91b1cee12f473e4569978a0f245b343db94320f6c5fd455da91e064c1dc83b70d9231021efc3df291e15a4513855d14451896a47936c8c0f0d049a486b88b0b1f1c1a1436399361bd458583630b0a4292302c85318fd169e58589608a6f09940b085992421142e0ea89a6887307740e8869a886332d43304109962649d202fc10900be0d7e3ee85251b09090e42f92511e86) (q (ReplayFast.packedGroup 6 0xda458e408f97c2023a086cef11f2a130c7c640c980da120a048ca992291023e118810d0192023c08a8bb10a06123c1e8408f821a472408680c9011e18b48e3408f8a92043406485250a3a08c414e8035049200b40e38b53049200b4118806d249a4894901808f0122120c42d928916e5152608680c9091f0e648e440c98192472408643d190e600cc61b43af99363ffa064c0c9075e04320e3c03318e903260e3829d049200b40868035046232040e3829d07a20924016810d006a08c408085af186e05cc064422d9fee3fe47f785c51fe5032601a80c9011e08c4020806d2972471c2e5822d0f2e242a1e8c231021a071c01a829d049200b4020852702c630da0e3c10d238e172ca5c8035072605dc11881c7167a0434020823100da04042da85af0b0a30dc10687b105ca1bb43c7890a838f04348e385c9297200f41c9818307020104118806d0a4e071c08a80cb266e037490283d1091e274a1e8c06907a215248b68a0706c225dc86d89e88a931bb453c41c7821a471c2e594b9006a0e4c11881010b0a4e740bb810d008208c40368c37041a1ea43d886ed0f22242a086c231021a1494357410d909e152433b8bdb022216bc2a481830462043406d804100da00f499681c712991526118810d01b630ac0888549240a193c2e685c90ba2194c4f8839317b6146c2da8a2093e308c44278dc692ef0d8458e45498462043406c80d7109e448c088804100da2f6c2da85af12ee063401c94ad21d61524376890a92ef08c408680dd022216bc2da80db185601040368183054625dc4efc9790cbd25de036935f129b26645c048c5918a2b3219fc33f0682004c53f43b59e820ed464f490b8cde228e64d87232155220682a905d09824132425c05d003517566228342894f129c9b4457b849200b458792250a5515263c78b630f2d138639d8638896f05b45ad85268093171c02442c78a92267a117cf031ae508b658792250b0a1bb20a5d1c312f21bdc3c085c7094e2882020c14b045e010403e806d0a42148c1168fa30af508b6036804100fa148c31c81750a42052c11780710462052403b80bd0d320f041168729058e11bc08193ab10ba086c5298a4f005a35ec13c8d0c845f08bc04f804100e2052c0a4914502ea13849d5810519e6228c60784b689c301b4020807d02ea08bc07f82c7029605242fc81db038e4f4c6438d0d06b234da117c04100fa052c0a4823100da13846108941260e08bc25588e50742148c31c81c70e3e406a2c3c98f1195138602081750a46040c118814b058e01f403693ab12d612ac42e81c71b190b1e0c5804182962f7405e91c902962f7405c81490a4202f40d59145097201b416382470baa17246b2804101ba04049d688810742046450a8723262e0542020cbdd02960b1c05e80b9029202cc47882470b9235942e594b9052e0a241c9827324a6145c8a280eb0cc60d0417d92170082399467988a3096f134409c4041897200fc00b84b722322bdc02042fb817a079c0ed884b0f521ec43c7415193be2ad20a5c2310b0e052c1fa81610b2e0bec038807700fa03fc083801b158611440a8818b06f62e3c1bb415185b2054217dc06d05f6148c31c890b0b0e138429182fb129a13a4277816914b20b744f88b0c929b060c485c58709c2052c29182fb046201b458785211216045406e857a921701b41c080bb08de120c52c82dd05b24f449448819174a3c2c4a68ffa91f319143ba88ea89c3161c8e482fb82960584118858707ea165c036839322124ddc130829d1746127a0a5c06d029601f461f858709c20b640a5852300fa01b417d89d10ea3206448544e189c2161c0a588f900fa0c1c07f807700e2148c66d8a530ea23f6a47cc18b0295085674482791c6d010660f8215008225dc55d85df214d01067158e711c7e39cc2fb8040842b0854846484d91f21b6c588419f80da03ac1b58c1e8297161c0a580b509c202ec0cf88f126ee00fc27784e90a46451425c80eb08b221344f8c7971615213672d904d20ba1784514419f87fa01b48a2814b0702148428b8587016a138405d90ff097208c40758273033e04545d880cb266e03741f783a1109a2c2c4ed82d9274d21368438e6d213a42442ef8d4a833f09cc1c085230a42161c0a584e1228a12e4036846f090608e416c8289052e4a24426819f1562276e4f892e913b60712558c06d01d626f61b58e471eba011460f484d80da14842c3814b09060b6494482970512040413991450306138404f84b9046203ac4268ab1181e1144968803f06d630044de893906b625dc70a4ab1961601b4075924b13e2276c5ea8bcd13822b64558484d80da14841c0846f0b0e052c24182d925120a5c0808273228a060c270809f097208c40758c13181e1144968803f109a307e7f78e4715763fea609c06d06d629e2606d02d1d1209dc7cd4b778f524cf20cfc19f23aa1bca4dece55157640ba475c5dd0cca451c89f4215a11639ac7c082151f7d052e4758d5918fa05cc0a581830b0e08c414e8249005a30da475c52109c2161c11880352392091c2f385c70b9626f4439924d181a23c49c68cff19b20244281806d0906258414e88eb16ed26f62c38035048e17548e482730a42451425c823101d60e040bb8289137a11bc59ecbb1186d26f64e9806907a23fbc7238e8d1eb913862c382dd09c2) (ReplayFast.packedGroup 6 0x11bc1fb856f0195048603680910a4a120c06e8089011e08c435780b50176010444188f0819720640904091811200fc020823100da08841fa8161019601c403b8181020625ac048851b08fa16bc3a781a50ac205a41b5423b8c721c7c40c809795d22e02048c0cb020608840b083f5011200fc02082310a4e12dc8a4874f0122025c2d940cb844201b401f846f011229640658231161e05841fa804112e2036c3d3422188de022401f8041046201b411081750302040c11d851b08fa16bc5298a5901960fdc4e8874f226a15841b540cb9032032a1b5c6390e3e41ec8358f1d25e641da11dc03f044201c40ba810300da120c1b58269008218e4044823b075e1d3c38f88191a590ebe31c858317a2294c83d8fe704f23de21b5c3f725124d5c3a78ed90f8d08ee237806d007e0104529881914d10886036803f0c7202240478041046206842b782210a3616bc5298969191e157c11d82dd12aa2c349428590847725c48918c148443022403681a10ade010411884830b561abc06e8882834300fc52c4121953e0f4c4e340cb97162be438f8b8913ea19c41c882208193299454f4089807e08c40368381031602242928745072e032408a8bb101964cdc06e8c150742206449481208193022439f83970e86149428e81770306062c01f808f008208c403684830d5e037497182dd034208340648819131e1a2411d41a18462068410d40c989061cfc3a18745041a032411d87ad0d1229643c88cd3161610aa064c20d08de1cfc3a187350e8a0e0420c92b108ba151c18b8361076603244e58897166a0b1c0dd842a858f3c2c5778e1484771d0c39a846d062e026416341a18f624f3c3c88a188193150c2c14089807e022404788ff011200fc0c58041046225c49e8865f0bd6012400785d10d8609b438a408982ee0684255806d007e060c0c5808f00820dac16e80c90a3602245d8881904762c2c1d7423ba5c6124461887db095e01ba044c36b01920104971806d007e060c04440c9811e0dac16e804125c605dc0d084ab00da00fc31c818304620f44472823b074203241e543d18f521ec43c8881917ad0f2e80d8f3b219642b4266886486d701b4020818b022208c4357897328ea060c151894d02ee0684255803f103103261c0881901910d8e4e289fd0c2e27ea0d0c06d007e060c0c5804105464cdc0d080898b5e02220d0c08f0316448c16c933700da120c944846f007e0e044ee414b8c8a23aa064cba50241022631c871f0de22e0201fc08f008208c4036807d007e082c108821701ae036406d80dd011214941cc818d007243ac92e86af09060e8416e80c90e721cec4bc829d17262f243c0875917a241b484c83f9203103261d0848321e5028e32c8b98811300fc06e80db01b2035c10b82110416023c03e8041046201b4051818d0192146c1f780390472442c0a580890fbe22d2044c0d901ae01f41088231031a00e4875811105ba0b64411823900da2d844fa83cb03421fcc1468da300e6116404441a1846a2e2436590e721e5052e06e80db01ae082c2d786d50a9a01b42af823506d63f9a064c527007208e4875910b2292032414e92010fe63e72064c2711c36182440840a3807e037406d82170422082c047807d008201b40c183930146044497180c90a360a5c11c82dd05b247bc0d0866d06c616c40a58aa90f22295a1b1c5b914ad06860368139237e06842d88607291e4e9c2c441a180da16e431282d30aba157c34e8b9a819301f404780a3022201041c98183007e0374036852707420b7416c91ef137e197c42a8a0716ba523c1b140a38726060c01f80dd01b6085c108820b011e01f4020823100da0404064851b0b6a16bc5fd8297054608e414489df129a028c0cf84af0b1a18343d5871916f215420cfc2d31701032601f80dd019100fe047806d00fa49a40d08525090600fc31387410e621cec28e92cb017602d40cf9203008208c444189110b82442c1fb83f50f62445c3678271139231bc29887910dfe2f443e68d928343023c03e92cb017601b401f80b5033e480c0208231192a4fc444183f50f520fcc3d8802d049231bc3c8859108b235820cfc297007f023c03e92cb017602d40208231007e0e6414e819f240500fe03e808f259602ec05a8041046243fc01f818d053a067e40b8882807f023c03e9269034216bc96582dd017602d487f82d9008201b414482f7007e4b444f2819f16ee1bd42c88d11109a367a0cfc08f00fa49a40d0847d007e4b2c96882d905120bdc0c185af0b6a0b7402092e304e608c403680eb08aa277c1698797134226f201fc08f00fa4b2c16c828905ee060c93481a10b5e146c16e80bb016a43fc02092e304e600fc00b8a1d139e173c02484b30f2e0b4c2ae819e8343023c03e92cb017602d487f9269008208c403685270906123c96881a1031a0a7440b81268343023c03e92cb017602d487f80410a4e01b49348483091e4b44971809f0462060c1e885830d7606842548c0f02710f460208527011e01b403e926909060a2434292cb017602d487f848f25a20b7411c83d102ce1bdc2e9889f0f2e258421e836287a30104293808f00da01f4934848305121a140c18381259602ec05a90ff091e4b444f282d925120b7411c92e308de03ac283845716922f441e889db0ff5123e03e8041122205ac144924c87a3))) (q (ReplayFast.packedGroup 6 0x1e3a180c30103d5104695a803f090d0fbe46e89e70cc10f6e39b831a876714941d983e70fb615f43cb879509de0f4e02483d18bd6463a1e5c9ff0f1d0ece2908039256a16dc3ed857d07662a0c3d8863b0796050439b43cb8fb615f454192b518fa00fc5718486876752b42be8796875f362c327832686ef1cfc8df436fa7c24c3c6c1436b8b96171c355945286c71e5c6c58a46863f00fc8be430f95b649f20d1c07b00a20924016833700361cdc0d1896a85f70924016892c85771d14922428f99ae120a0e0c30f03822b52138c7a519c5093e350838519d5092e35487dd049d08f60368aea84630054008807f807e01fa110c28d0532017a0f3d0ff03cd07ee0a3814100364c6424c41e7857a0aec92f8662834316bc66b947482d71ebc302411599aa1cac1384113971225f423a8b7e8223004c00b807e81d30134074410f8a0e1c4a082d0fd0f8e14242884103967628ca080c36f181903fe424828504f238aa075d0032026407c782901d0c8623aa06ec8d50825036e5448a9481b30804308820108e5035e2d7899881731ddc4ac9030816740a43ba902a80fb124c3b3832680ef3cb456240718bba175c817404180d2231201fc04100fa4a04020818100fa00fc0208147235a01f401f804100e20fd49ee93d714a601dc05e83071a1901f601f804100fa02cc05e8c7c80fb01f4038802d04920a740c18040816701f403b40a38e760222020c071007e08340519327017a02cc183809f00824b8c6078bb5151502ce01f8071041a028c99380bd042601048848399013e1ec41f987a907ea0a8ca5c8331181e1e445458069155e08840fd40a3814601f49e980a300e2062c03e806d0f520fd43db83f7139a1d1c62540a3807e01dc05c80bd1da201c4109821705f600fa03bcc2b00e300fc020823100ee02e40878071007e01dc05980b9020a23c2038c07100da229203bc03f00da028c03881012756010403b86390462062c0ba818112d61474398888f09562394410807901ae4eb496d84a70c2a2aa42a98138814701f401f8d4f01ae0364976803f00fa353c06b80d9224608f4088884f04962fe2038c03f014604140518181014601f48b780a300fa4f4c01f80a300e208c403b869907ce03ac08980db00fa01b440c823102260374610807d00824a8c2e385c9051e2dfc5c68da317021b7c80a40eb807e028c0818c0a8147040405180eb007e02f41189257169d028e075803f008208c408080b9014603fc087c1410341028e0c18101007e02f4a5c803f020202f48e48177070209cc1cc80a3007e08c40758101008202f4036811501ba043c95a8af71145043e1d08307106d028e0758101008200fc97180bd046201b41e081cf03b6079c2fc88e501464ad43918c9b238e186c2e48da32182435c85f8fcb218640c450090cc81470e840518ab900d22662080c11101d703ac08781010c260c7c01f80bd239200fc0cb80b90166212c02080bd00da0e640b591c70b8e273a075c10f007e03ac05e91c8863f05dc087803f0202184c0cb8cf3143a02f414491c8834b26cc6b1410f821e0692125c03f046201b40e988e528e908ee3d287ad0f2105ae241852702d64c620d2c03f00da353c89188ac8343494c9d687a6821f00fc0a081470fd903fe01f8231021d03ae01f86750072050407587ed02be33ca075c03f0282051c0758c650fd903ae01f80bd0fd9032e1058a251e2d02ee3ed8790816b177c21940979616483436540918c0610b2047c39d15fd022664a93f0807f023c020806d007e02240488097041a1ea410b87bb0f62084c1258bb100e201dc0c08941013e02d460782dd05b247bc09c80bb0a3a149406583a115e220b45fa85ad1a521e541ed8d10819700b41fb8d711a4209d406540bb87ee02ec40c8d0c81770fd452940978122022401f808f0462025c05d80db237604548f785ed05b2274205dc0970a4a1474048806d01d601c403b8175017603fc4b5893103420e8476187f4834303ac04880890342025c292803f00da032a05dc09701d605d42928091011200fc118806d184223941d080bb034327340d240eb812e14940488089007e023c118806d0222045406e83a1017633bc1b140bb8742032a04bc091007e023c020823100da02ec06d8b65082204548f7818108aa18e438f831f012d02ee036803f01220224047823101d602ec0ba80ff047618e49e3875081770684075808f017602d4036803f0c7202440448231022a4cdc28180d910e643ac1bb8169182a25a21b1c0bb016a08c487f836301fe4ea4090845106ee4f1a1b1c0bb016a43fc11888f1266e04848f78c1502560dda11dc37708a247ba075c03f0122022402081a106c605d40c0933506d6167c28d83af047603aa1d7c06d0c72069211dc06d008208c41bb922d04750dae01f8091008208c429381631842239441e436381220442125c04100764cd492642219b3e133464841a598ce04864f589e1203609f47b140eb80da18e408880eb278e2e0440c89ad1fba3fa477e8eab1eb6176c23c8363099a06c42ca824a8123022401f8091024206944e693d31409069603680910a4a120c090810302ea14740d2874f0b0d069603680910a4a04840ba823100824cd408181810a3a022401f874f0ac2160c5e893d305a621947f3902b06b23c22090c0910a4a022401f806d0242) (q (ReplayFast.packedGroup 6 0x144e18384e480f3148c909822b0e761d14292807916fa142601f805f0a07439418a84e59e0a13867f18359203d13765599262895f1f741f98ce70f021b8c374872f1a2d0e8e115819b03d21f741f985230a4a00fc91a80bf0eda43fc961850124210b16162846480e7194c67f83a30eba01f403944aba64623ba254cb0d05060a0473843918f9e0e4418e869688734b1c21c80c6822b4ac49c18114894f45141104499807e05f40b98d12891f0a3429744838bc63342203c639248a017a0e3c17d038d094e3868902816b0f4420382c105ba0b5c8258ebb1fb23ec432280b51cb2007c07894191006202444588df160a2fdc2d28f7105c20c4482440b587a2101c82582d71f62191416e8ebb1fb202d481c89cd2092094c2d28f7111ae319c4458d14880f0c1c7ec43d19fb240fc05a83f920710c4614683d0816b062c72c904b016a0c9482485d7080e41048e68a17007a09cc7ec8f710d2a17dc022831119620b8c4698fb10ffe0b648ff8eba880f412c05a83252092062c72c8023090502d60c58e592096101c81f848f1d76126482482970cce30248e682c11f623f64820808501e202d224ccfd92096175c203903f091e3aec0c58e591e26008407882cf0d2a410432e8a171ee1123e0c58e591e2600848258c5f17fa41242419040880f062c72c904b080e00d424890490bae123c8208a17007a3f647b882d90d2a357c7d84491852e46b2247d04b03163964789802109070b3c7ec440787823c4c0c58e5920963aec16a81b7090641042ef91a310fe202420344839e2640fc75d81b720960a8c272904503e21e5c3bc8a0e880f101c056447d8bce0a5c44d43cf8bbe10c2167c6950bae01a416785bf086102be0428839100a236ca2e80af079e360a23cc6450c863f2223ac9250c4110562f1873b09ce0ed484143b38052009c74941f3864e1b1499781f2810f021c64e930f25f50ab63ab82ac81d703ac20a85e909d60eca20ac41510a60a8a20ad27f01d5093e3cb81d921ea2f62075c3e715ce0a8a062c0eb052e0f9c0628797049e078c07580bf016e43fc20a424f87ce03ac062824f0fae189c3168912849f0f9c12780eb04020a5c20ac2992421093e1f380c50f2e07d48c28ae7049e00dc64a84dd0bce18c42ff88108827177c743429b8282331a062c73b049e3254062829b0e4e2cc2062c24f018a0a6e2bf8088818b093c05b80bf0bc618c464a80eb07ce104c14d822b0e4e487406281ec88270f9c1278413243e0f9c12780eb082602fc4a84413992a1c9a075c24f09c203aa1efd003203a3c1480980291ad507d63d18dfc81d707d41f3823b017a093c20980eb1266179c29782f881d707d41f3879703c6461405e83df049e0b0401b87690c6a1234872918701d5104e16c81f58bce07d2208c38d149907d64e683e723ce0804410824f0456484433193950e8a18cc86881f50bfa29c2207c20d10550f7e90991150bca0f7a1dac7870f0214b463643b3817e1052127c7d907ce093c5d9862b0afe103c110424f87660ed4909824e876b33bc429424f849e27341da424f80da00dc1278485264a0f464af92b6876b0f9c02f8d2315b64fc412783e700da00dc2428335998a3e5a127c3b307ce0ed42bf92130bce08841278ad11041093e1f383b30cfa0ed42bf9213115e093c2f387d912ca18dc6a085ff08da23648c382de849f179c3ec93bd15ba348c56b824f25460cd402f43b58cfa1f644b283e70f2e1e5459885e3231e27b42ff8a7708d90ece1d9927f06c50ece1f38f97155a479a1b1d1e704430a5c11040c58416065c91740378fb600dc06283630e761ba437184d886c700dc2be87db0f1e031417fcadd15c503162be8037018a1f6c3c78ae30afa00dc062879707ce1f6c3c78aad0ccd031601b80c50a3601b417f89810a42304217fc03707661f6c2be83e716621e545718bb30bc62b42062c037256a0ecc2db87db0afa03141f38b31017e49b40f687971766178c3238adb0c02065c95640c5806e19fc3ed83f7018a14b4353852127e108be00980171cc24a0a0e7ca9b03e103162be8797006e0fdc3ed878f15c21d543ac867f256a0ecc2db9145249e08fc0f580130416258c693819e806f45141d9857d256a16dc01b81eb032e06740cc820d0416063c0f883c116624624208847d0fb60bfc28f8519045e12c491b836305a6267c06281cf157d0bfe28d8521076615f495a80371662104423e847500d230420e7c78f05a61d245e08b67160e21044c540dd809217ac53140c585fe374201bd2b508220ecc2db87db0afa027401b896507ce2b7c05f81ed0f2a27b4105931908da10941e840378a4215f4062827108220ecc95a87db0b6e07b498a83b525124ad4208847d1cc20ecc06285710afa1f6c3ca8755096a27b401b83b3256a16dc2be81ed033615c4208847d062a218c11688bd15f903165f2809d882200dc95a847d07661f6c2be87970ede48dc3c783e707ca104c0e787590eaa39844ba89630b3a19cc04e845f03b633fc2e391d0813b11b401a8bd2806f4ad423e87db0afa11e458f92e3006e0f9c3b792370f1e144c4bd80c5258e1ec406e8975013911e61d9857d03e24ee43cb43d38f2e0f4c3ca43018ee20c0223ac93d158e0c8c560445d87862d9a216c02b020e14021e5c78f07961d5c3aa89c888271f6c2be87b117ca) (ReplayFast.packedGroup 6 0x497c8e6812d028624bc1c78880876f208c07184aa873f0b741798b2325020b64019839f128e0be40a0823b0b210e7e0358033073d0bce179818300d600cc0b791cd073e017a179c18305e60e8e035803302de0a741cfc9e309310bce25380332359083e3bf834483c701ac0b741e1877a0bcc3af86fa824701ac96280bb811631e204ec7a30f561ecc0f9406b813e0e8c1db911f0662303c09181e100d60eec01f91df09d234043d883f307ee02ec04e899d129e164436f8d9e813b344469b8d0919c234cc68e85e1073e1dd447e406b83020edc1d181e3013e447c0f08c0f041e0efc04e8d01005a0fcc1fb8d3707a2341403482e3073e01ac05e8a92877f027c88f81e1181e0e8c1e6409d841e0edc09183a3013a027c88f8d01181e00b41fb877706a234246728069133a0b8c05e8aa0841f078c04f911f03c234046078331076e0e8c01683f507ee367c69f8c291a22364c6768069098e0b8c1078d97064a35841b380f9017a2a42091c1e1077613a401f83bb077e078c1d187b10f5208348ef879102450efe0f1803322150eee04f911f181e0edc1d187b10f520fdc0f08793007e0eec4ce83bf079b37d46a983511b250efe1ea8d9f0ee6366a1ddcd371a120d4468841e1813e447c60782dd03c10ede3dd87a90d4e0ebe0168249030231340c1805e874700fc1d194ad17ca1ea4277873b0dea0f4c062943f0ea50e8e0c09281005a09240c1829c80d70fcc1fb894915e5000e46688d311161ffc153800300d50786172820d03c21bb2194c3f303fe082c0cd84f285e70edc99d8339058b174c0fbc2631b31077601c94af09ea17ac2e0803b237d069601384f08347252c2f186c12485067e5e28bbd16ce2d2c1948bba822f3dac7a88e950be23d7a08acfd11e020d4c80640db81260eba03cc3d5171900ee0cd83f30a4a147429180790282051c18d925f0e6e00ec0f281a503ee48b481985810fae4c5c25781fb00aa2d6c2ea403b8a4a00fc03c814103360fcc18d81470e6e3c6c92f85230076060c0b981810a3a08ac06d850b21e20f041f2811524ba0ce4916898119722e4c1f74115822a1f7402f84dd0a55045678d8485062a045c80e40db80f205040cd83f30636051c39b925f0a4600ec0c1818104560f848fd83fb16b6017c08a80db0f5a4d2437d83ba81b70f840cd890f12fe036a08ac7a105b20ef206dc3e107e6243c1938d5d1ef501e6292803f00f212341478eef04560fcc0cd852300f2149401f848d051e1f7433e80db12d6038408a8ef303d61db439886a6822b149403c828f007e123433e819b04560f841d181ec81b7148c03c8525007e12343ee80db00be2c7c909912681b748440af852500f200fc246822b0a462c3c06d857b16be09ba06dc7dd0c461c24931835d156501e6291851d0a4a08ac01f82c501b6077408a8079136616044b7898f270501e601f8525058a036c179938300f21d0c3ee87390a0501e62918525022a08ac16280db05e6067c2c08765007e14740ee90330a624e0c03c819b07e60f341df8b5b072e058458784f70346266a1e6c5cb0d86124c38384630c250efe2918525022a08ac16280db05e6067c2c08765007e14740ee903311324e1c1e0855500f2161423186a7060e4394238419f83360f942bb931703d22dd40cf42f3822a148c28e852503360fcc11582f30b021f5c3ad8cca85e7036c28e819b04560fcc60d85cf25622d6c01f85250a460b140ee8765207a161208ac03f0456149428e8523058a036c0ee819b07e607ac0f68a7d045e4ebc1f282f3022a4ac460d8b5b2861045601f92c7045608bc291851d0a4a4e0c1df91871e8e1734328864d16722c3c08a8508877f4b1c57880350e6d0bce9d782f3077e3b640cf43bf98320f343d6918708c90bce1f99257183507760cd83f3245a26cc0ee822f096212cc3b28c472566173c60d889883bb48b41f9853b0b0214e41df8469033e306c00685cd240a2bc20cfc4650c9e119a06dc2c50a461474292822b007e036c91681dd033e06920eed22d033607ac11792c7096210a43b28c4711324aca0cfc2c501b6067c108851d0a4648b44d98525007e3c6c0cd83f3045614ec1df8a13062e1b14289419f8a3a148c9168525007e3c6c0cd83f3045628fc2b08bcb212e311c2e785cb078222644738555060e11c206dc525007e0b14291819b0456067c239885d02ba036c0f681e903ee40cc2c0854b262d036e78d83e501b616043b29033226a32f42e885cb088e004412340db87ca066c0f58b810da6036a0cfc03f058a148c0cd83f3045608440ee81eb14fa269c01588730e7e067a0eec2c503ba0f9410885250a460fcc2c08765206602549b58447062e17246f4921083bb0844291852503360fcc115803f03da07a40fb81dd087240cc015858110e61d6c98b82f3062d0b16291851d0a4a066c115803f07c2270c91a81ed034a02fc91690ff0cc60b140fb90330b021d6c62480e915ae1cfc43942c5807e08ac1f09235138602fc87f86630a3a148c0cd81ed0a4a06949168519058a16042a5948e858b066c3eb85770eb62dd416245198f4a1eb4231946b1e061e4203cc5230a3a14940cd822b0e821cc403c83e1018a270c91a81ed034a02fc2c0922d21fe523c81991730cc60ac4231918c80f3066c11583f30a3a32a439d87450a4a00fc03c93831e36))))) (q (q (q (ReplayFast.packedGroup 6 0x9441a48d0c84270a7c0e0821300d60b7ca569433060e34b4688825101690a6624c8c8684270a7c0e0821304a234b46cb8ca30532027c607834f1aad084e14f81c104260a6404f8c0f05c632446b0834b1a7d0b8e1fc8c8d069e34ea109c213040a34b44e6818c8533070416f8306838300b412482e303820cac2f38251007e0a6411092a300bd10ee1288ce501f233a214cc251042608141fb8933053206321c1c03f07ee260207cc02d07ea0fdc13a836701f2088451e89268657070464382e307060cac6844383a86a34dc1ac82511a190cae128834b1a19094614b84e6838300b403582e30656315469985e7235609cca198d09064a34341b3930105ae33844e68c1d008a094419885df0c8a0b0404284fd0442009c1e0834d070634dc07781c109b909461288bf68707254c1968914865701ac01f943307ea0fdc2f38325260246ac4e682d7044203e421d84e9070600b469d8ce90656309221dc02d28963162195c32b0d590b8e19882e3004e34b4034802d07e610ec16b8df919fa177c582883b1116201c46b93e127be360a21dc3071a590b8e6968069005a0fcc1fb8c0f18e6355ca0e8cfd05ba0b8c21d8a9289df176c9a044e9805a506c6ad44e787ea30ca26ec645004e50ec25c80a289630f0420786ca895f1e043c3842e85d75064055808305d512ae9e880132985034601f80d086ef139c1bb42cb85960b5475344a984ee215a182c30522721f8a24cc1b71a21124e14b931c803f007ca33448fa28a3c820d8ce1f1cae0d4c74540d9904203620d6c67105d9046e04285df09fa19140d881ad003e4fdc1e791a308661f1443a80ed11162fdc338869f11d207f408d804321a5121604a8737088d11ce01f806488d328ac90844638afe15dc0c94251a226094214dc78d165d085e075803c81b7085c06d41c780d6071a0aec15d053510e60708b26886304cc37740c1806603040ea806b0f31099e1fa826686e31ecc1b84429826626d2204c5ff0e950fee01f8d8887a71f646c243d1859a3d421e6c27f17723d4469e8f5e877f0a3c35443bd80da3c6a1ddc4491052110a1dcd0ed0ba6098c1a143b7971a0ece2ac8b84873f08ac94142f38f9e1f545d342cfa6ae182c9c14209804a138c0db800b027d06167a791451e6208240c28e2105e60b3c77a42f3830a388417982771e1d0bce8a28f311e9e0614710839f1e9a179c02282f30bbe2f7c78780f11d260b648e3439f808a177c17bc27f229d0bce77d82f31dea451479881851c42008c7a785df1e1e01a4093827705c63d3417b839f1e66217c1d98e93010a2fdc078891c876706147878069152e3d3c71091451e623c3c0938f4d052e3c7c16e83f91e510e7e51b87f723450bde77a8efb1e1e0b8c13b820912ce0be452042f3830a38847a791451e620824167cf0f024e3d34132c5e7091d083e2ed826484131a340c28e211e9e3c3c03482091d26007c078820f1e9a1aa42eb8a391e66049c7988c63118e3cd2107cf4f1e1e01a41048e93030a388407891451e62177c107826597be001c219420fa28a08842f38f0f030a388413b82811dea0aec78f420991123d3c1048f4d030a388478781271e6108262f3911504423d3c79881851c421a348ce8efb0c8a177c0118f0f00d210c20c2cf0f060e06140188f30830b3c3c03489cd1e9a176c7a78695030a0ecc16e82d91e523beca2188d71116443c41982a505c2319c77a41859e1e27347a68f4f0d2a176c034802f19561024218887710f216fc31e86450c861fac46d861d1df63cd40bd828304f2026c16b8f1f1dea3ca487f81850ef2319c7a482ef0dc907fe11086a883c31f846bc41bf990e130c692418f8416080c0f5416f8546088205cc7ad16da2b4a059cb2d017202ca0a1c14316de41fa0a1c14320ea13048314143a1de12f483040658306060409181d5039202dc98091c900d62e8c02c806525d902ee7e78fff069a3f6a05bc183017600cc13284ef016d02ee05b80d100d6278c0a4816f053a03140c740b7837e0b740a18fdb1ffe02dc1a68fce816f034411c82d905ba00cc05b81e102560344035803326ca0d1405d877e816f04ac01980b68287034416c82dd00660bcc09581ff016f170405b86b90286083a0ffc2f305ba01ac01982cf0256034401981ff26ca0d142c880b70efd07fe068823905b20b7401981e183c2072405b86b914064bdc1eb41e181a208e416c82dd00d600cc0f081ff0412344a179c1bf05ba02d2167cae709310ab634182ac84cb50fc0a741bf80d602ec06882f316464b1403581c903aa02dc976800d0901063e39d86f4824f008c16740d1830601ac019812702562b442e380d124ca0c6c093803302560b7416c857915a2172c1a1814302c201ac0ff8d1281a3049c019812b05ba0b642bc8ad10b960d0c0a191e703c64a04179809f0fd22d6c4838b2301a207d45854143806602dc9c389e31a8d049e01991ad03c60b7494082f305b2049c4ff852507722b5c3f18b151c8e3f6c7fd82870ec5049e0f182dd25020bcc16c809f024e034405acb2106920d5c05a40d19c8e3f6c7fd8fff050e1c84546893521d21f4c65380d114924a2453d412782e601ac0be859703c60b7494082f305b200cc04f813b164626ec1db839f0952050c18d812705ee44c40c781c90036099411d8a530f9e06fc4494143a502) (ReplayFast.packedGroup 6 0x18e13991cd1cf5012e00282730012018c07f804b010638341288e1e8107001413982791c0a09447094063800a09cc0318279249e3812031c273249e3832025c009000a01a4139804b1c1a00d408093d108ea02c43ba814b1c81012e004800500d209cc2ed8279194a381443c88db016204040548e228013001403482731d360a1413b8035249e3e1c7cd823f27a202c423a8f570eea191406888eb1de10016139804b239a476c00480051d6a493c0588035239240b42158fab27a20b04322823d0eea034447582c6800b002481680630856012c0048f69008a34bc13991cd23b6095401185df05aa475c43a887f10f621e488788151012238446d80af04120b1c8d592810b9608f43ba91b502f60d442df85c30c7e19047eb86e10df61f2c1b28259000a03cc41f4005901202b400282eb015606bc0d988451086020c0fe879f0e02056a031c09f001234bc7b4804b04e647348ed8255205a018c6ac82c702323eac33c8116823309cc1208d59265a002423f89c0822f046c2f84063a3ae21e446d887f101221d444585df008a34bc01182c105ae3eac45f88350c8a2fdc69c8d8321a60e743a682e7049a1f1408c912f104e1adc35883451fad00260258273239a476c12a827f0bb623ec43a887f10f621e4445880911c2236c00482c71ab24a041608f6b047a018c5dc806708560b5c14c8f51022e0f34002881b117e20d45fb8d830d2203bc40f90de80cf1dd48da817b0b86185c370406384e6002412882c68013012c139827f04f608f40048e95249e0a92004c27b047a012c13991cd23b6095447d887f1012200443a85db04fe0d6c2158f6b0012018c1a98f5900ce047c10f882522021a3c7a84067804609cc14c90d305420902004c2731ed6002414c824106a6019c7ac800708fe0f4421942a188fe3d42004c00900cd09ee0258273239a476c12a88fb10fe202443a85db04fe17ac9968ad1177209ec7b2811f053210ac0db8e8685330b0401182d71ea2434c031941884f7012c13d896904fb1b045e742558972012c13d896904fa0b1c26684c3047a095410f427d80960a6413dc28704f63da210fcbc32045012e1398e251ca209f44b491cd1c92012c72a9281058e087c25c84c31c9e0956360865e843f394c7288273009639549e8803517724cb4160801d25020b1c8e68e490bb6475c43a887f10f2222c40488db054210ac16b8e3b0be220d469c8bf72832360c12a821f03721d348ee80cf10150a8613991cd1c92475c43f8809102a4cb41608208809709cc72891cd1c920a8416384cd0096004c01a8bb91ca6475c15888790b861ac435a86b311b6390c7278345073a20d471d882508560b548da42b19ca20a84163804b006a2ee41398e25239a392426685f723ae21d426f8e3b056209041a98e4308fe0a92025c273239a392411f82c11ca6012c70382d905ba38ec47c842a809709cc7128e511ca608fc8e68e49099a17dc8eb88750096137c71d82b185ae0a961ad842a809709cc11f8e53239a39248eb887510f6238443c88db0096393c16085c30d6a46d4721842b22020b5c1ce88351c750a867128e5104fa0a660c1896880970b0472885d91c4a17dc359804b1c760b5c21587750dc2185c0bd425181a2356211ece55159e3db20e0c28906d60912093d31f04c2070200fc67d2706322a000c48f003e38640008103807e0f72000ceff1e4e040c79286951dd609e42ef80011df227cc466888b221e0a92000c1031e4a3bfc77585f71e4e1a5413c85df13e6282c6ca88cd11a23a44000910f11b644ac2d282e10c7a3592081c01f139a386200fcf271dfe007c0938f24803f179c77f823d1e4e177c8d1887f1012040c74880f1003e09440038eeb10ae0a3414082bb1e29040e79385df234621fc40080231dfe08f443c88db02063bac13b8cc882073c9c08182d91df2510c346826484a30114254423d80d23bfa111ccff093d084e1658fcb05923b9a106c07503190816154890483d319f42048de083830ac415783d6817701d403d88c280833f8c1118040816b02d405d41bfa03e0d6478241b5a03617d48074103851a322207cc81901f24cac1f2810314e628cc9278e7f0c964cb48b7866720163dac1498a870cf217dc51740f9948629bc519881907820fac52a8037054229b49c08867232a46f401f892a817b19fc7e1406b847a1232016d14501f20704686802d181e3154684806b03d100b605e802d01f207046868331037e06d460e41bf830203e40e08d0d037e34dca1a8d0903d30d2c64341bf8662009c07c81c11a1a02f42ed802d069a1c4468488d3195e50cc43e81bf081507060c580f9005a02f419885db183a011417b40f9807e0fdc3dd87a9017a183c3538b22817b0cc40e0821303d202f467e8d0118e60fdc1f9940f1bae365c0348df901f21da4363808681f3070410981e9017a0fcc58a8d96817b02f4680832b040a00fc64882511ac203e469f943506b2367a102c3f3065612c205ec38319da0b7c1f9809f181e10ec05e86ca83d3084c0e08331005a0fcc102820d07ea0fdc6968d1119c2503c68e82e305ca0ae415b8d3318aa174400c82d5068e34241d783671a1a0c940f4829913a90ebe16a83f307ea2a8c1e383c9010d0b8e68883af28660b8a1d7cd1107e61b2c20780bd0a96103a195c3f7007e0ebc59142e39a12)) (q (ReplayFast.packedGroup 6 0xbec340848b21ca4074807901b0bae141480d82731c9a00f4a5c8ed52411044e5ad8001072e1c3408c89030dd24974361851d2562099c325407180020e5c08c87d717d10006000925d00e2530c00ec0131da100060898071078a497428e8b5b072e1c3438d8119180a045c0808fdb1ff63ffc72392b10bb20a1c1ac8ff100024824a4d801d14fd01c6038811782062d6a038c117022600ec3378b5b24ba0e5c386871b02323014080851d0a463ff47ed8ffb1ffe391c9588071050e3fc41ac9209000200742e0411982322d6a08bd25d067217ac5b84113822e00ec1f8839716b60464089825282330a34333411782c249741cb811b0f421eb408c8116823705845ad83970e1a00fc1f583e904560f7490892730fae2a0a089d25d0d8600fc089852324ba1474916873b0a4a1b0c4a283c1072e1c3401f803b07e20a6c1ae81a9060e43945e8847082270fac1f4834529361e340894119805a30e44c64117805a4974386803f09ee0ea41f583e90b3a2cdc089c22b045d040601f86d714760c52068c02d0282051c0e683da819700b430a40ab877a0e82037c73d061d018e0378069020203445648069020201b449e822501560e040318acb278a21ac47a80cb154a1b6c1c5406387f6018c61e410d91960a3a041c0110105040601f8a2307f604343f0810105524a2414780630d51040608687d90196040452b4063894e018a086c063094e49b41fd410180c62d7c1fd40ff805a0c5a068c0ab0732018a065c063072602aa057c02d0456256a055c06f00c60fec25380ab05164d5c5af81e1077d02ae03183fb00de2d7c05540ad8a4a0a3a055c069156a02ac03183fb00de129c14e825b0cfe012c0f0828f25120aa452b40ab80c601bc054c4a70d51020e00c82aa80df00fc511406794a24d62031ca59007e0c744be404ba76a00c601687d91a361a9a004c013066e0cea003d2c907550016002818b04e600140178007001200fc0888cdc8013001c9ab803f090e001c0909357007e044a003c00500620014139916f000a0604003800905ba020c002802f04e6019c12285cb085200b401f81870a0100260168005005e001c0418273007e02ac0328067062602a40258aed00fe01340c3896b0012018c0cd88f308cd018e016800504e600bc03f804d007e2bb4088806500ce2324280800908ce286c3e48c310b21002600480630a4205ac03740ab805a001c054812104e60014025802f007e02ac0c3850105be032c08940ab805a001c0418005005e09cc01f80ac815300b41398005000e020c017803f015202ac056c1870302019c4d88500815702a41398005005e00b401f818702ea14040cd8d12815300b41398005007e00bc57680071192020c0258009026e0444243848d21fe1cdc11986cb006e02a416f806514ea035c0598521173d02a6a078a2680c700fc24590e50241012e01f804b00ca001c04180670152018c36682428153001c139804b010630bc002802f007e0194033807f009a2bb49da890706261a34529802d000a09cc01f811100123fa47f68fdd1dfa3fac7d08fdf0c8a447427f86b10d663f9c1a38fe512d6069c2688192810709cc9e98004809709cc0028007009606049e98067801222dc4c94063805a12e4002802f04e600fc088807f009a019c031896a80cf17ac85084d880c712e400482430a7a2662025c00704e6012c8d593b50b96241c37d404b805a0014139802f00fe01349e98007001225ac61793b5120e10c41d388c905be0b0c1c48af4804f00b44d34009800a09cc017803f00fe0134182400783160016139800500d2018c00480270096020c003827900ce040434a8d391c460b5c6ac932d0482384c23a847f06a6389a033c005000e09e403185db0106012c004802700d209cc07f81010d2a475c6a1948d10ea21ec43c8d390b8638bc44e88e111b6388c033817b08ea1de494093d11166384c00984db1c6231c491840078106012c0048063000a02a410a80ff1c6a027c034827323ae21d443f910f101202ac23a928127a2387c91c801309c602b400383090642350c1a785bf1cae09641b290f88157475c43c88db10fe202443a910f004e01a4139835b1b4e46d41a88e1f06420c2c2df8e57235602ac2e580070df60d9412c40a9800a020c71a804b0012018c139810123ae21d44458b051c820b5c6ac932d048211fc0d840838096018c0048027000a01a41398281050a03c413b8969015211d4996808305ae3e6c7ab864923ad020e142827701e2020c778806901fe06dc7cd894323ad02a6002828504ee018c004804b01e20a044b480831de201a4054835b01fd02a60138f9b23ae21fc404941928e23d5c7c882d723f20e941a98f6e810700b4013806904e600e494091ab1ab23e6c23a85c923ae21fc4049419015a51c47ab8f9105ae03fc0de835111663dbc2a0812b090a05c2025c063000a012c140828504ee25a404181831de1020e201813b099a043413e84748097018c002804b1c6a09d44b481831c3e1334261847504fa3a02025c063000a0a0c13c89690096060c709404b899a130c23a827d1c610026031800504e6012c00480a904f2020c70284cd006a4f4423a40a98012018c025800504e6383401a93d108ea11cc2668e1e80130024031c00504e6018c1428277239a3e32031c00504e6018c13c91cd1c59) (q (ReplayFast.packedGroup 6 0x13e1d18b028083034c06c803f009e01040f28093047e0c52049c04f0082079403b80b52602172c2e4809329350106027857f007e034c06f831500ee0a8c01b91f721ca06fc02040df81b21f64027857f007e00dc0b78d80809f013c069807701b200fc06f8797246e1dbc08483e5022a0cfc18a84591325037e027807701b21e5c91b83e50476471c2e592c9068a0594234404f81a601dc01f803701be1e5c1f2804f2602172ca4d831509164394070cfe3203e0d347e9404f8f2e043c02781cb01c2064a087c79703ae072c1f280d900ee48dc06993010b8e172c5d1949b259206a207cd0eb0675038607092ec81bf0364349876f1885034e069822b01f203641f382370e1e019c0cb930c81a703e403b80d90ede034c17c913104ba084406f828b1039034e06c807701f2043c3cb822b04820c04069823a8483072c0a0814724be090a087c22b01f2066c98b83e50566043c0f68c9925d908ee11581eb1652082c1529224821f1d6c3f741098fae0f2a07cc241264a0904087810901f215fc01f80370ed206ac87282a30476021e03190131fea400c80e8eb105aa021a11dc0351cc2152c92f823b2261043e2bb88d925122692084c2d101b201dc11b822b01f215fc2bb8109246a05d4152807519e2006c0738c4900ee031406c8037047607d411c82ad2696240c2938a07137e05742e9825f021d090607c80d9007e47dc11fcae11f2d03e601f8037047e02f412887850f1615dc01b828f25124d5c46585870a1e03e211fc78b03ca01dc01f803722d2439403184e4842f3c140efc3591fc504561288693188501de06c829703be1f6403b83d9145a1a9a03bc11508de077c3ec80d9052e0f643538c3d07820f9c183876f0afe45346118076822b077c10b81ff01b101de2aa821703060e0401b8a6b00ee0d841498d6708c6133408a422f808a501a0efc381007e00dc87281d380c61c72079c147015d036606c824f1ab10366127866701b1036e922871481b30a6c06c83e5049e036c3d187a50fae1e2c034924f047e090400880130b92172c15e83451ace0a4c1ac82910e0a08ac325882f03d5036e14d806901b20f94127803f006e0aac8b7803d047e090400880130b92172c15e83451ace0a4c54380db0aaa15dc2bf84b506c2262c5df8359141203cc44340db849e08fc00980d907ca09042e583450022172415e85c7001e0aac06d829b00d200fc01b8b290ede48dc353837f026e4a248728489196503e617782550f1d036e06d87ad01b21dbc0ef81d3045e001452c40db81b2093c353826f05ee036c17c800501f1036e3d583ad01b60bf217bc24f14cd09be12780d907ca1a9c3c7811b03be074c17b860900b209ba17bc005047e090400885c9057a0be407c42e785fe032a14dc24f15690366115823b01b20aac41091310402093c933829b057a172412042ab849e472206cc24f2392093c01f8923162600dc127803f1246036416186670c960f6400288511469036611580d8849f0f9c06283d9007e0aac17382f71266051c0a0925f07ce08ec127815f26990bde15583e7018a0f6401f803721ca3fd480f818306ae3f8a155c3e7018a0f6407582c1007e00dc3b4879705560b7c46c848d21ca018c1ef42ab85560f9c11d8797018a0f6401f8037017e07440e680b105ee24cc07382f9091243940e0885485ef0f9c1159235230a02fc12285c9089203141ec80eb058200fc01b876905ce0bae87283de85cf00fc1f38797018a0f648fb42ab87ce08ec3cb822b246a00fc08482ab0402270c9ca82df254600bc2e48b1b00e10aae084822b05550b960b080ae85c722f44eb83688597117c08c42a18cfe0de44b6805e84ef1354199410781160236083802b21fe2fac15b82a1051d00ce02d8017006607240ea82768117022c046823c8593163c2c9851b17050b1ea5786c321f617ac94094ad00722e4c19491bf072a049c9d341218bc61a8c090817b0c6d079e7818214821b15cc0864093828e05044d993170f7a024c0f342bb802a07ea15cc52105610ade29085250a3600fc158c063182103ee11280fa855700ac0e881a685531f8435342a580f601d405742a188be014c057425382361d64129422f80b208ba0c2ca8f05423c1c25e818485432a3c25f84cb204901ce230823c805b00b4039409d805a0272027c02d009d0a6e016872c81bb00b406e41f3805a07ca14cc02d07690a0e016842c850300b420a40d9805a0362048c02d01210416016810483f700b40fd407d805a01f213fc02d1a25076601681d884f700b44c64279805a29d213bc02d095909d60168b4084cf00b461a4263805a267a12cc02d08a109560168afa83b700b40ed4253805a27ba128c02d166d09360168370848700b418d423d805a25aa117c02d1275087e0168c1480b300b402c421b805a1fc2006c02d0019085601686c4841300b434d41e1805a18ea0e6c02d0c2506f60168560836700b42ce41b1805a166a0d7c02d0b2d06a6016852a834f00b42804193805a13b20bdc02d093505c60168bfe82d700b422a415b805a114a0a5c02d086d04de016890c824300b41c2411b805a0c9a08cc02d0435045e19184770385044e01687d90eb2126a080cadb210501c6016872d057d00060388101007e2d6c00083970e1a046428e92b10a4a240c374925d0d861c6c0898263058a) (ReplayFast.packedGroup 6 0xd341ab81231fa63fd45f79018804b054480f802506b63fd2012d019203e3ac4012803d203e40647589003081a21e446d887b116204ec6598861203a34c43b989f51f4e15ac2b6800d104a14a427c8494807b473401e829702460b0416b901b1f4e40742eb836e82a33ac4012873f04fa405c08f8151203212fc58f815da03217ac7589003203a473c2f889f510ea3e9c006865b0de6404c35f8ed882a317ac1bb94451fa60d3c7fa414f89860a8c80141399d6204ec05e81b7203251147fa4135a02e407c0ef901f023e273472690030052301c2f3829708fa2b448078eb1227e011c43a90d31f4e0d6c16b8ff481d7179c2ff80ea8267459c807412f86963f4a092c29502760a2c017812509ca3f8c2f5812f092e00741aa8ff4824b0a5409d8125026a1b0c2f5828b16b60d0c00c8133007e107411e87810082085209ac29509c104be80c813b0d863b441aa8ff517ca0b5c75880bd203a3e9c012833d073a0d141a0812f22a5049627285eb1e9502b626880ac82471dcc80e4121807e0482020c6870081048629290e482370b5ca5640bd817a3ac208acf0506b20d2c80f93f91fa5043e2e685c901d501f603e87650365042e1868b16821305ec07540c18e821cc40604107819603aa082c135252103ee01f898481d718dc253863081d3148c28e84b280d301a4142820e8107020c6dd40e38b8e17340fb40df8906129c32340dd80c63bf206cc4a7024103566e5844f111a2212069ce7f080d03361358004818b0e3c50640ada45a05b48b64091a0360a1c726408d895e2aca02dc039172600340a74055a4fa178c085405393c60152016c06d0fba00b4253805280af018c58a822c805b00b41af40538a4a3602016c745005a02b2019c06d0e8a092a016c02d0d42320c88a86291a1e1f7406587310eba0304465846d0416080c141827500bd00b603687dd005a447c0f1803300a607540e4821b0f5a300c02f92b11c3614341654053805a01b409140338e1202440198b56805b148c03692e3005a006400b943f011a26ac9de87dd002e024408d80132632343c00686a719fe18a43a293e30eba017c09c807d123500b602992e30fba26ac048811b020e015c25386230c5248043a2911719fe017c082802d1235015e3ee805313561a9a029c06d0fba016c02b805300ba2d5c0ed827916b61494908803b25c61cfc28e81cd070201ac3cb8267033a0b4c0cf40918f561c2c04840c182361d7413140b792322d544c8405582e605f40d781c701820154976407786c6028a020c89f01d1007601f86c3016e0f8c1a28013025e00643c68dc9295e0b04062801d128a1e243c1876901aa010412c823d046617ac12280cd058a034c1ba804f04c61a04031807681a7454c0d8829c80831e0c3c486c3128a007405b83e301aa0d14097820301b2034c16b804081b302dc1f194af0d86251400e80d510e6080c1a28013034e007405b83e30d860d1409787830f120354a57887301b21e346e480c5001a0f042f580cd03e614848728063182d03663d98a2b133503561c984aa81a70dd417a40cd8442136205bc0c5016e007436180630bd6091c9968013298608641ce80cd00020e4c37b84b9233d033600e800104690076361889106860f8c00e40c58d8603141a2801318b5031636180cd00260f8c2f4800d018a26bc97840cd87c61b0c1a180010d8617a4062c4eb0ded02f60dc8f04816f003405b83e3018d02de361800d168901066f6837c806f10bc136400d806e003499680408127487c90e8a770549021e164877c80cf0b240fe404f8f121e0c08d40499e0a06d4726900f27d2186424e403780820034a5c8049045600340208037295a2b9411d81eb0f3a0f94144820b03324b840a84049801a010401b878d0092155411594ad264e0804410926703320a9493a838105122fcc18382c301aa2b12024c0412972003603180eb07ce010401f80370ed206ac115804f00ce003418c872903e20b7c10092671db21e1c99780dd00e219fc05e90e5010d00361f38067009e03140758041007e00dc0d582d9262e0034024819703a209c462180930972530c26a848d21ca405c80e90031e0a3f4c092841281270f9c0278067001a012487b932f00810126115804103da15dc2bf932f230d003602083e70456019c027800d012607b42bf804881270f9c01f8067018a03ac16080370ed207441388c43091a0baa006c0b7137201041f382d90bd64c5c03380eb0dce174c360800d03a20b8c22e822c801b02fc03383e700820b642f5803f016e174c122822b246a1b04361815d003643fc106839307021af437389b9262e027c02780eb058200dc3b481ed023200342aa80cd012614440ff846f14d62a9c29a87cf01f502de02083e705b217ac01f822b00ce48d405f90ff01d60b0401b87690b9a17443ab82ad0606195c138889f03a209e4104809381ca01de24482ea80cf013c020803f02924cbc05b8147028205241f3804105be4a0416389b300ee4bb487f82bf01c60764138806680ef0aec16f404f80821cfc02086e3018a1f5c37484d9063e010437180c50fae00fc37484d907ce462c01d86eb006e43947f18ff5009e40641a483551fa60774782404f878611745b4855716d5010603180d9008201dc1f380c507b203ac01f80370ed206ac3cb804f05be2364872848d010d)))) (q (q (ReplayFast.packedGroup 6 0x2dea056ccc50949028665f92b100bd025e0ce867d084612845c8854d0f561e8421f903716f610843ae9095228a37da048c59f08de155405590e5016e02344cb8563131619f40488b83012e24ac54e817f1329025e0ce8273255e493c90b4091998a2e42046c3b7170a156c01140898a424cd2043c0f7083d01de29989f480cf018c29981f113e9016e1f5800d07d1012635080d8808b122c872800680871234003403d8f562f1c13d837a807319fc33d867d0b764daa012c46f21ca378478d4023801a27d2010c063000d0076361801d0df1001e0108007007213440c18043012201148018007007200840c18fe3004a019c726900f00460a347b18b25015a3f4a011d00f000e00e426880210086407c02290030bc2019c726802303063f8c01282732222406a010c00700721344782802500ce00f47f1812f245a141c80784fb1c9a008413980870ff201243f3828d22d63d8a01ecf05004a001c033829704fa406c80f80452006133401e4039800e134c01c802504e6019c7269003161200f4046901a8073406401c805a808704b4021405b800e135c09682a3200603b4263805a807300942538c4d000e135c80c85e704ca01dc01c901e80b7407c021c6c100b500e67b18325189a400c01284a70c1e09cc0338e4d098e010a012c00701124aa400380250972022405080bd203e400c2668f050072025c28e80252006001c25c8089014202f480f84c72032019c726802315b618e461d868d2026407432183cf0582469205ec73b01be040458c81130c7102860038097004a12e40448017002604b40b38f050142043c4ec90031612133480f81a30501025e0338007004a12e40448097002604c409680a10a4e08cc248818c8143022439d80a0812f009425c8007245a022403384b30d922b6c0fc80cb0e8a4aa415040178bfe141c9f18427002e12cc2e586c915b605e40654089804a12e400380970a0e48b40448f05014209f40978fe2812f022480d800700ce3934050827d012e0a1c7f140a19e0a009480f804512b9025e0448067000e17ac02484fb279609da044c18325023f8c044809181c2001a044d281203e406c03385d90072001c01284b91c9a403c5f184fb0ffa483a012c007004a134c0764025804a479c7824025800e009426a86c10bd6473437b873b01d900960038067008a00f480d85e70112019c7268021203e011404888750fce00f480d85e7000e403c1a98fd3004a48b427d851d22d649147b1402580ce04ec022803d2036179c00384d1004a148c203402599de0092048d1b1200502268f9847d00be2912022c4d3000f019c00384b9008a407c27585eb007a406c39d8089080e019c7268007008a407c25c84eb007a406c8018273011b0a340b74089800e12e40338045203e13ac01e901b052e03ba022c6d1000e12e40339145007a406c09a8f0500ce00f480d83250072179c8018e4d048a187c13984a71ec6010e0218044804b406478280bd0049001e003901f202e019c72680891e0a00e40469003098200f480d85e7048a187c139816e811b022488f8f048113001c04482a302690226003901f202e13140484007a02e001c0508089029e3c12044d27f00ce4a04044829d0bd6027416394ad0072400c25d9019011a03e402e8e1b19fe04dc42f82f101ce0b5c09481d9012e3fd207cd01b2006019c72682c71fa63f8c0da80f906923fd207cd28104e62d1c38d876a81134a0439d84a701110286003901703063c1426190030bd2105c05040ef83063c142f58ad1014304e40a8400781423c1493f80ed0e76060c7f187270d7a1b0c00340ed80ce00f480d40a1a02e019c7268021023e024439d921327e21b0c7e9834b069e3f8c7fa8be5172e04e40ae409180ce406c151803c810f04cc726406783163f8c0c08f05025e06047828067203e04949e940678302085a022c04520360c947f1802300ce407c87d8fd306ce021ca028830810f4dd42f7848280cf0114011819480873d8c8018e4d00460d948d88875221e095c9ba900f0bde088a01ece4d2006183c47d88751116021c782803900863f4c09580671fc602445a88f63007a407ca5692810bd61b0c87d94af0582049c1268b4304c203e41ce83b91f4e020431e82a6807b23ec43b87eb10f6238401e40678072400c47d860f004607047b18005045d010e0438f050086060c7f14043810e3c14726860f0122400c47d8b5110ea222c011834d0692407c7fa94ad02362f94160901d1f4e3ac410785f1080a20d45fb80a101de03b40d6832d03221f94422804300cd021e09d81151fa6021c1a58fe2822b04ec8018e4d11f621fc400811d1fc62d443dc8f63201e4ac41ac8355203e3fd4361801d022a14545c9411da00623ec43c88db0bb6047447d8875113a1f9c3078023203e059480781b5008e4fa44678123202e0e1c359811f089a227420d911d010210d422590128247183c8b687c106ca3d8c0028152823b17ac1bb8122810f32b480f8f051fa604748018e4d11f621e446d88750bb63a1c1a78ff517ca3ac405e901d02fa4cb416082d71f4e101441a832f1b061a4426f866b0be6021a0bec273051205be9d88f6282cb23ec43f88010046183c42c8f63000a3322091c1231fea2f9409c8024824740640dd815129721efc80e82c11f4e1de46c140e19142038201ec7211212) (q (ReplayFast.packedGroup 6 0x33c170809102c232ec58b809f10de219c407919501fa0bb417480610cd20a7c02b8c4305be08e41f6800906720ee400d830308820a3a057c4a724d9028e1c78b00814301b437e40978a360ae2040c46f015101e6000879c80ab018c5c380790385007638d802906b20154817801d06963f5a03ec28f004101de08880e880cb110c22285c9122d012601f8048807700241dc4025807e00ec01280650a42028a032c73b00c9009639d8025091a01960098064804b02dc012806581be180403240718a360ac2037c03f16ad01a601f80c280cb273458f805e80bb150469581cc80b31a8417340578002484202ac5f709dd014e000822b012e49d403d8698806f082c97f401d830e148c1458b5b00ea00fc01785eb1da222444d4801d1a3e02ec10291fd0762079c5a640138026043c25385e701b5004e2538adb180e12440078cef0926004c3f0817b11ee0d12007c745094e33bc01b83110bce0c944e6800f180e01b40878adb0de6014c38a8429264e2c2c07a898900c621a44c34053892617f408784910022129c67783110bce301c35182df02120afc1d88704806f003c60384a70cfe1d1401b86a3021e12442f3849319de004c5db81090bfa0b7c03e87148093000496240378e8a00dc1678492806f02ac010402580a6003e6038d23094e2b6c012810f0fb20034007872505b61e5c248847d19de00440868df2801f4514031800e804b015419a400f801e00943ec8795262a1cf4036875b094e2b6c2f18bb7001a0e6ca1f868a804b1f642f1873d0f020422007c0530fb2178c39e800f0f060422007c363001e1a8401287ab00910096006814b004a01da007c491001e1f6425385e30e7a247c662932500aa052c01b86c30e29014e253806e804748a401181c280a307040078a4a808f04f406e4045800208ac0f6403b8e76037c54085fd0bf6013a001d14500bd000601d8003000205040a3822b007e091403285c9008e05cc0224047800600340a38001048a172c2e4803f00ca473401d81410292011c02881cb0332067408282df057e4d649ab80b900ad014601f8065045607bc0a48141000247348f39281028e09142e58183000600ec2bc804724820b5c4a380510782001400682b7045600fc0c081e100be1cdc4998207165630b2028c03f14a6104461780e912660fba023c003030600340a38001048a172c2e485c7250200fc03291e7239a00ec0a08149045616f49328119015e072c0cc810500a20b7c15f80a1008e050c3178655050e324a023c4110ad2416472d8ebd1fb601a4826404583ca076416f925f00e100ee0c1803b00060f840cd8141028e08ac92f8157120221743af85848077000c1f0803f00a6052401d800d0dea000c0cd800102820adc115803f055e4bb40ad8059008e23b40228933239a017a023d1e7000901167f684b714a5000e6ac80018306000c023800301960adc01f800104960adc01f8141028e08ac0a481e10e6e034a000c081000600fc0658141028e0adc0008ccd277a01741fd804509160344059404594360112040c0030196003401d8081199a4ef458a82b7007e26245d4811717590206001803b295e49740a480cb001a2acc0c0822b0002072c0d4829c8003000c01d822b02e6052401f800d167201c4000805380ca0b7a000c003001a00ec00083eb26ca52b418380b4808f05cc28e898f01b1000e15b800d008e01740b980d901c6014c0018181029200fc37a8c9b07f602044c48ba9071e07146818e688103342c3bd8982808f01740b980d9001a052415b83fb173a2e9c5d783d524f1000e006800300ba052437a817301b2326c0704003801a000c1c78bae800700fc071845904c24bb40a382e5012a050439b8081030207ec029825b00ba052400686f5019604ec0d58003008e1f541c780e5052603541148a6107aa2c1c4d18be71aed039636f87750ee647c47bb89a281ab24e4a1c4047856e211a001c2b7108e052437a80cb04e604ec01f87d50006011c11480e4808f0e3c4d140038dea04ec11380e5160e000c3ba87730b522304438810a800711e476d8ee51c223a9c76e85d700061de406a8ca68007011c7538ee1115207946b48ed3042615a41ce800281cb1b7c2b18edb1dca384426780470bae453a02ec18101960172071c18101960a7202ec29d2562058c0a0814700ba386c39b80f281c30fec7f640d989021662069c3fb0089032e25382b7017b00fc24680b7a1ca0082056c5e7180e034a034c0f100d1014e01f80528143003c599401f894e007a04bc15f0419002600c800881230e4c071408d80c6169a039c2cd06dd00962f18298804700fc046859f0156155423790e5004a01cc5c08565004501ce3ac867d26a2458c21e86e702261aa2012c59f0156439404685a10b4615542378091171a159c2b189f51702025c5c18073004a10641c080630b3e100443588a7259e2cfc1cb8c6a804b11bc05590e5012e2e0c0ce8025087a128c354860f094e3a0c52c8b8b0e020e42039c46f0156439404b819d0cfa451405b8073014211ac10180ad03d600d450d407388de02ac8728097228a02dc0ce867d00e611ac01284390406084407281eb015a3d1c40e40738b8e025c8a2819d2562109402f80bd00e6297205ec19d094602f401592ae817b2fc455b40b78cfa05140a6873714363eec0508425087e) (ReplayFast.packedGroup 6 0x29c223402d80360024032803126d6111c3b080ff0736043c0164031803602640e6401ba26a00248a2800700be00e400d861f11c62484030402d80c21f84352846f004100ae01c801b8d4e1f840304019a70647cc29b92250a2e153a00bc009002e00ac1188069002e000401b40178036005c0c48177006a006200dc001002f002400b8473244a006c8a2805f007e002400b8473228a017c912801b0d5211bc037802104d1006e00480570456087c00140178cfe2e54024800910e602c4945401387de2e02006c00701590016031802900030adc030867d00260014000800d0aee15d437a800900c6006c3548b812426005c49f84648037004c02a400d8026015415b80610026001400685810a2e1aa4087805d03d1004e15b8032800b000415b804d000a07c40228a77007a065c004801b072e004c02580bf00c21c0c021867d032e351450d8fbb136e225487b401b80361d143ee8001000a07c401682b700a5006e004839a800b1a3400d800100a200c40c7800505ae4a2a002c04f07820e0415b8041008e0db4354846f000a2fb2023c2b700c201041cb80010062063c027867d008e11ac02ac46f005d011e1cb800100622ca44db8046808300c4027839b07fa1cfc28e822b0002063c03c81bd00c606140208a5a80a3013402d404f894e00c4619800104562ca4253839715b6073c0aa404d80020132025c04b00020fac026c22b033600c40f5404b800207c4354804388de00b401740419a1e46a4066403f80de4ada01dc4a723cd00c6031803b00521aa4237835f005f1a34010801b073500a615b8054802f12e400b8360803b00fc0254019807e09fa005c03f26c1001e00c800b007e505c00c803f00c6001c0218121012d0066026818b0061002e031804d0012002c8148181009a002c78481031ece2734813818b1fce01b40178075228a01ac1cf805104e6006425c82e30f6a007422c40198bb63acc7848ca510f2236c00c8ed11b6e0b047d48835011e360a00ccf0906aa3fe2005c06d00d601444e681810206006403384c9005e36dc0208fab1d3e06e4014800b00e101060178ed1058213242f580411d6a3a5475b85db194a17dc322887510f2209c46d86b10cca1da45c985230de5010626481b9010a17c4038902c803301b401f802f030e013403a914500d606043cd839f00a217ac4e681031d1e3c2c7868ee90bb617dc0398ed11b6e0b0477b87d10d6201dc25c82e3013a1be437b80e902d6013c00c804080ef19148e7883510f20e7446d8c7680e70604035806680e3176c03d81a480db00bc0268075228a01ac0c0839f00a2401c0c08f011d5e06e44e690090f3600bc0368db71f4a402c613833d011e01ca036c1811e02062c7ee83551fdd01ae028804d03160604017803f17ca022c04980c2805300a409f881310f632948e7902c80a306048a2899900d62e02026c9cd0206001401782450b964f4c03f804d02ea061c0c58103007e01440b69153120e2aac0fa87c280a3018c01782450b964f4c01f8111031606041a18993005e09142e591cd27a6060401f8a530a4601dc1b08410808f0e6c9da837e8037002400d403d807a129c677403d8d520f4c01e8b59034100f601e879704e20094621403d80da00340284021807a00841cb851b00e100f603e8b86804300f438d807d00422e1c23d851b011100f602b808d00fa00840048b8b0a4a297c1c6852513f2148c01e8047173100f628e92c90a4648b42928b990fba0584004803d25021d1a01ec7dd0c52188c3508059004a45140838a1f007a2202046c07d0042023423d8b8680af058402b408d8e1a1c5c044c07100c101f603181c500fa00240318021070205a400680590e1a0d7436581c280fb01f40b080890702015e01b80568113018c0e2407d80fa018c0048169038901f62cf800900c603241c68021005a2e342cf8063110e155403e8079011901f603183b3110d01c6290806d0561012e03180888013012c28d807100fa002403680630a4202265c08b8d171625f436c8b8280e3012c25382a9146201f403680708097129c02586a8810300240e9407d894e0d7a00dc0bd0a4a03ec5d5806300fa006c5c0407d80c601ae2908055807e010e872804280a30b740634031894e4ed4054846f006e0144036806b0062023201bc037094e1aa401b8051009701b4035846f094e012c02a403780a2018433e806d045600bc57681a7006e1724951407b858237c2030c0ab00f9014e0109175015501462928053228a01b402884a715b604440c0851b0a42009406e84b311722e02028c0510d51014e292800880a30604290808900c62e0406b85af011214840c0851b1702018c028833305c501463f0847b0b5e16dc04485210302146c5c0806300da0444057893702e20b8a01dc0350921009e14480508037146c36e8ba0801311641c081690012028c253934f24d9002605082b705e611640b0816900da0e0403180cf00120b0400d8225014a00ec030807b2306203445d886d07fe0f04040822b004e014a040d2ef13f100ee05082b705e6002400d80cf070211640b080a500ae031200dc08102d100260b4808101420b8415b82f308b205840b484a70702018c55e93b5001228ac25393b52592241c508816100ae2c2c3658239029600ea004c4a7276a241c12492c914222b8c11b80a9044a))) (q (ReplayFast.packedGroup 3 0x1c94593252536331400c8ed880230024002800b001a007c8a2845b0c02001c33e80132516026c0084013801a00148a286010016001c33e8009256e0054008c5e70182101a006c0050cfa1a9c35487dd000a2d6423780808017001433e800b150a002c0ac802e80170024012800b0d4645143a2800d09261244192817b002208746fb806319f61514009400b800a255c005800915b6043c000849301d6179c1dd806302262c2c0118b868017043c3f092d500ba14fc0bd8492800b002400d8065226a002c0138c47007227dc00b82df0056001447183ed06e61f64129402b801200ac005c00913ee020c01680950016) (q (ReplayFast.packedGroup 2 0xad41f6400780060e04003851b0a420072003c0030002325c0318c9b0dea162c043902a800b1f6433e913d188611bc02c802e80070adc0038003001611bc002800900c200843e3400b800a002400588ab001b0adc030400b800e000a002c0070016000c002801108ae00244db800d007643f495884610016) (ReplayFast.packedGroup 1 0x3180290002000c002800c8003000c00080070fba343c29280611b0a19f42f3800f0e66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37414 : (runProg 6 (evenMask 217) (s37414,get4 s37414 0) p37414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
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
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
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
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h76 h82 h88 h90 h96 h100 h102 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u26 := (R (R (R (R (R Z5542 u36 36) u38 38) u90 90) u100 100) u102 102)
  have u32 := (R (R (R (R (R Z5708 u36 36) u38 38) u96 96) u100 100) u102 102)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R Z7522 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R (R Z5157 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5863,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2624 113),(R Z6710 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z194,Z3642,(R Z7685 u118 118),Z194⟩,⟨Z987,Z5295,Z987,Z987⟩,⟨Z2076,Z6108,Z2076,Z2076⟩,⟨(R u127 Z2846 127),Z6871,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z383,Z3874,Z383,Z383⟩,⟨(R u32 Z1184 32),(R (R Z5471 u36 36) u100 100),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2210 u44 44),(R Z6342 u118 118),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3024 63),(R Z7085 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4861 u36 36) u100 100),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1394,(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102),Z1394,Z1394⟩,⟨(R Z2395 u102 102),(R Z6488 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3209,Z7343,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R Z7553 u88 88),(R u1 Z37 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z5182,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1808,Z5978,Z1808,Z1808⟩,⟨(R Z2673 u36 36),Z6747,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z249,Z3703,Z7722,Z249⟩,⟨Z1025,Z5326,Z1025,Z1025⟩,⟨Z2110,Z6156,Z2110,Z2110⟩,⟨Z2891,Z6934,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z421 1),Z4767,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1201,Z5495,Z1201,Z1201⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6374 u88 88),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3086,Z7118,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z657 79),Z4886,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1470 u31 31),(R (R Z5776 u36 36) u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2468,Z6532,Z2468,Z2468⟩,⟨(R u127 Z3248 127),(R Z7399 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3538,Z7596,(R u1 Z89 1)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z5212 u36 36) u100 100),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z1913,(R Z6022 u118 118),Z1913,Z1913⟩,⟨(R u49 Z2705 49),Z6790,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z294,Z3764,(R Z7796 u118 118),Z294⟩,⟨Z1076,(R (R Z5384 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2144,Z6252,Z2144,Z2144⟩,⟨(R u113 Z2946 113),Z6974,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4796,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5610 u36 36) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2330,Z6407,Z2330,Z2330⟩,⟨(R u108 Z3114 108),Z7159,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z694,Z5060,Z694,Z694⟩,⟨Z1500,(R (R Z5799 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6576,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z7440,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3593,Z7646,Z141⟩,⟨Z951,(R (R Z5274 u36 36) u100 100),Z951,Z951⟩,⟨Z2016,Z6060,Z2016,Z2016⟩,⟨(R Z2776 u38 38),Z6822,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1129,Z5437,Z1129,Z1129⟩,⟨Z2171,(R Z6294 u88 88),Z2171,Z2171⟩,⟨Z2986,Z7033,Z2986,Z2986⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4830,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 (R Z1312 u18 18) 26),(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),(R u26 (R Z1312 u18 18) 26),(R u26 (R Z1312 u18 18) 26)⟩,⟨Z2358,Z6450,Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R Z7311 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z714,Z5100,Z714,Z714⟩,⟨Z1534,(R (R Z5815 u38 38) u102 102),Z1534,Z1534⟩,⟨(R u49 Z2549 49),Z6640,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3298 127),(R Z7504 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R Z7528 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R (R Z5161 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z5871,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2635 113),Z6719,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3661,Z7693,(R u1 Z213 1)⟩,⟨(R u82 Z998 82),Z5308,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2080 u102 102),(R Z6116 u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6881 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z394,Z3882,Z394,Z394⟩,⟨Z1188,(R (R Z5475 u38 38) u102 102),Z1188,Z1188⟩,⟨(R u108 Z2218 108),(R Z6350 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3049 127),(R Z7091 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4867 u36 36) u100 100),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R u32 Z1399 32),(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2399 u102 102),Z6496,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3216,(R Z7351 u118 118),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R (R Z7562 u88 88) u118 118),(R u1 Z44 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z5191,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5986,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2684,Z6767,Z2684,Z2684⟩⟩,⟨⟨(R Z269 u38 38),Z3722,Z7731,(R Z269 u38 38)⟩,⟨Z1051,Z5349,Z1051,Z1051⟩,⟨Z2122,(R Z6164 u118 118),Z2122,Z2122⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6946 u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4774 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1236 26),Z5500,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2295,(R Z6386 u88 88),Z2295,Z2295⟩,⟨(R Z3096 u44 44),Z7127,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z669,Z4892,Z669,Z669⟩,⟨Z1480,(R (R Z5785 u36 36) u100 100),Z1480,Z1480⟩,⟨(R Z2477 u44 44),Z6540,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),(R Z7407 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3547,Z7631,(R u1 Z103 1)⟩,⟨Z917,Z5220,Z917,Z917⟩,⟨(R (R Z1922 u97 97) u102 102),Z6030,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u49 Z2717 49),(R Z6796 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3773,Z7829,(R Z298 u102 102)⟩,⟨Z1084,(R (R Z5388 u38 38) u102 102),Z1084,Z1084⟩,⟨Z2154,Z6262,Z2154,Z2154⟩,⟨(R u113 Z2955 113),Z6982,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4801,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u26 Z1289 26),(R (R Z5617 u38 38) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2341,Z6414,Z2341,Z2341⟩,⟨Z3124,Z7169,Z3124,Z3124⟩⟩,⟨⟨Z702,Z5065,Z702,Z702⟩,⟨(R u32 Z1504 32),(R (R Z5803 u38 38) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2526 113),Z6592,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7467,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3615,Z7651,(R Z164 u36 36)⟩,⟨(R Z964 u81 81),(R (R Z5278 u38 38) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2027,Z6068,Z2027,Z2027⟩,⟨Z2806,Z6828,Z2806,Z2806⟩⟩,⟨⟨Z349,Z3831,Z349,Z349⟩,⟨(R Z1150 u31 31),Z5442,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R u108 Z2175 108),Z6302,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3002,(R Z7054 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),Z4836,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1364 u31 31),(R (R Z5675 u38 38) u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2367,Z6458,Z2367,Z2367⟩,⟨Z3177,(R Z7317 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z718,Z5123,Z718,Z718⟩,⟨(R (R Z1547 u90 90) u96 96),Z5824,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2575 113),Z6664,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,(R Z7509 u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R Z7538 u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z5166,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z5956,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨Z2652,Z6730,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z227 65),Z3668,Z7698,(R u65 Z227 65)⟩,⟨Z1005,Z5314,Z1005,Z1005⟩,⟨Z2084,Z6126,Z2084,Z2084⟩,⟨Z2870,Z6890,Z2870,Z2870⟩⟩,⟨⟨(R Z402 u88 88),Z3886,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1192,(R (R Z5479 u38 38) u102 102),Z1192,Z1192⟩,⟨Z2241,(R Z6358 u88 88),Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z7100,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4872 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1412 32),(R (R Z5762 u36 36) u100 100),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6512,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3225 u118 118),Z7374,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R (R Z7566 u88 88) u118 118),(R u65 Z65 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5198 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨(R Z2694 u100 100),Z6773,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z273 u38 38),Z3746,Z7755,(R Z273 u38 38)⟩,⟨Z1058,Z5356,Z1058,Z1058⟩,⟨(R Z2131 u97 97),Z6236,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2912,(R Z6952 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),Z4780,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1248,Z5505,Z1248,Z1248⟩,⟨Z2303,(R Z6392 u88 88),Z2303,Z2303⟩,⟨(R u108 Z3105 108),Z7136,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z682,Z4896,Z682,Z682⟩,⟨Z1491,(R (R Z5789 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u108 Z2492 108),Z6556,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3256 127),Z7422,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3570,Z7635,(R u65 Z117 65)⟩,⟨(R Z938 u17 17),Z5244,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2001,Z6042,Z2001,Z2001⟩,⟨(R u113 Z2743 113),(R Z6803 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3795,Z7839,(R u15 Z309 15)⟩,⟨Z1091,Z5402,Z1091,Z1091⟩,⟨(R u108 Z2163 108),Z6278,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2965,(R Z6990 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z512,Z4807,Z512,Z512⟩,⟨(R u26 Z1295 26),(R (R Z5622 u38 38) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨(R u63 Z3139 63),(R Z7293 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z706,Z5072,Z706,Z706⟩,⟨(R u32 (R u26 Z1511 26) 32),(R (R Z5807 u38 38) u102 102),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2534 113),Z6604,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z7491 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3619,(R Z7671 u118 118),(R u76 Z172 76)⟩,⟨(R Z969 u81 81),(R (R Z5283 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2038,Z6088,Z2038,Z2038⟩,⟨(R u63 Z2815 63),Z6836,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z365,Z3858,Z365,Z365⟩,⟨Z1168,Z5450,Z1168,Z1168⟩,⟨Z2179,Z6310,Z2179,Z2179⟩,⟨Z3012,Z7065,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z594 76),Z4841,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1371,(R (R Z5679 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2378,Z6466,Z2378,Z2378⟩,⟨Z3191,Z7331,Z3191,Z3191⟩⟩,⟨⟨Z722,Z5135,Z722,Z722⟩,⟨(R (R Z1552 u90 90) u96 96),Z5843,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2595 49),Z6692,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,(R Z7513 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R Z7548 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),Z5174,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,Z5968,Z1765,Z1765⟩,⟨(R Z2668 u36 36),Z6737,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3688,Z7714,(R u65 Z238 65)⟩,⟨(R u82 Z1012 82),Z5320,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2096,Z6136,Z2096,Z2096⟩,⟨Z2875,Z6921,Z2875,Z2875⟩⟩,⟨⟨Z406,(R (R Z4759 u38 38) u102 102),Z406,Z406⟩,⟨(R u32 Z1197 32),Z5490,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u108 Z2274 108),(R Z6366 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3068,Z7111,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z646 79),Z4877,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u76 Z1440 76),(R (R Z5770 u36 36) u100 100),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6524,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3229 u118 118),Z7392,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3521,Z7577,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z903 82),Z5206,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6008,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2698 u100 100),Z6778,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z284,Z3760,Z7765,Z284⟩,⟨(R Z1071 u81 81),(R (R Z5378 u36 36) u100 100),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2136,Z6244,Z2136,Z2136⟩,⟨(R u49 Z2929 49),(R Z6958 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z455,Z4786,Z455,Z455⟩,⟨Z1274,(R (R Z5589 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2326,(R Z6400 u88 88),Z2326,Z2326⟩,⟨(R u108 Z3109 108),Z7154,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z689,Z4900,Z689,Z689⟩,⟨Z1495,(R (R Z5795 u38 38) u102 102),Z1495,Z1495⟩,⟨Z2504,(R Z6564 u118 118),Z2504,Z2504⟩,⟨(R u127 Z3260 127),Z7431,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,Z7640,(R u65 Z128 65)⟩,⟨(R Z943 u17 17),(R (R (R (R Z5268 u36 36) u38 38) u100 100) u102 102),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2006,Z6050,Z2006,Z2006⟩,⟨Z2762,Z6817,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z331 79),Z3811,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u82 Z1108 82),Z5417,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2167,(R Z6286 u118 118),Z2167,Z2167⟩,⟨Z2977,Z7000,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z531 15),Z4811,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1304 26),Z5645,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2351,Z6440,Z2351,Z2351⟩,⟨(R u127 Z3153 127),(R Z7307 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z710,Z5089,Z710,Z710⟩,⟨(R u32 Z1515 32),(R (R Z5811 u38 38) u102 102),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2543 49),Z6620,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),(R Z7500 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z179,Z3635,Z7677,Z179⟩,⟨Z977,Z5289,Z977,Z977⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6096 u118 118),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6844,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z375,Z3864,Z375,Z375⟩,⟨(R Z1177 u88 88),(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2187,Z6328,Z2187,Z2187⟩,⟨(R Z3016 u90 90),Z7071,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u76 Z602 76),Z4847,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1389,Z5703,Z1389,Z1389⟩,⟨Z2386,Z6480,Z2386,Z2386⟩,⟨Z3197,Z7339,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5153 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1617 32),Z5848,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2610 49),(R Z6702 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3351,(R Z7518 u88 88),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R Z7524 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R (R Z5158 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,Z5865,Z1712,Z1712⟩,⟨(R u113 Z2632 113),(R Z6712 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3644,Z7686,(R u1 Z195 1)⟩,⟨Z988,Z5296,Z988,Z988⟩,⟨(R (R Z2077 u100 100) u102 102),Z6110,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2847 127),Z6873,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z386,Z3875,Z386,Z386⟩,⟨Z1185,(R (R Z5472 u36 36) u100 100),Z1185,Z1185⟩,⟨(R Z2212 u44 44),(R Z6344 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3025 63),(R Z7087 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4864 u36 36) u100 100),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R Z2396 u102 102),Z6490,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3210,Z7346,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R Z7554 u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z5183,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,Z5980,Z1809,Z1809⟩,⟨Z2678,Z6764,Z2678,Z2678⟩⟩,⟨⟨Z258,Z3708,Z7727,Z258⟩,⟨(R Z1045 u17 17),Z5340,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2115,Z6158,Z2115,Z2115⟩,⟨Z2902,Z6935,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z424 1),Z4768,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1202 32),Z5496,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6376 u88 88),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R Z3092 u44 44),Z7121,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),Z4887,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1471 u31 31),(R (R Z5780 u36 36) u100 100),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2469,Z6534,Z2469,Z2469⟩,⟨(R u127 Z3249 127),(R Z7400 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3540,Z7617,(R u1 Z90 1)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R Z5213 u38 38) u102 102),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6024 u118 118),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2706 49),(R Z6793 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3765,(R Z7817 u118 118),(R Z295 u102 102)⟩,⟨Z1078,(R (R Z5385 u38 38) u102 102),Z1078,Z1078⟩,⟨Z2145,Z6254,Z2145,Z2145⟩,⟨(R u113 Z2947 113),Z6975,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4797,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5613 u36 36) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2331,Z6408,Z2331,Z2331⟩,⟨(R u108 Z3116 108),Z7160,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z695,Z5061,Z695,Z695⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R Z5800 u38 38) u102 102),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2518 49),Z6580,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z7441,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z147,Z3596,Z7648,Z147⟩,⟨Z952,(R (R Z5275 u36 36) u100 100),Z952,Z952⟩,⟨Z2019,Z6062,Z2019,Z2019⟩,⟨(R Z2777 u38 38),Z6825,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3826,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1130,Z5439,Z1130,Z1130⟩,⟨Z2172,(R Z6296 u88 88),Z2172,Z2172⟩,⟨Z2992,(R Z7034 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4832,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R Z5669 u36 36) u100 100),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨Z2360,Z6452,Z2360,Z2360⟩,⟨(R u127 Z3165 127),(R Z7313 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z715,Z5101,Z715,Z715⟩,⟨Z1535,(R (R Z5816 u38 38) u102 102),Z1535,Z1535⟩,⟨(R u113 Z2569 113),Z6644,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R Z3316 u96 96),(R Z7505 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3393,(R (R Z7529 u88 88) u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R (R Z5162 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1736 u33 33) u36 36),Z5872,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2636 113),Z6720,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3663,Z7694,(R u65 Z221 65)⟩,⟨(R u82 Z999 82),Z5309,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2081 u100 100),Z6120,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2855,Z6882,Z2855,Z2855⟩⟩,⟨⟨Z397,Z3883,Z397,Z397⟩,⟨Z1189,(R (R Z5476 u38 38) u102 102),Z1189,Z1189⟩,⟨(R u108 Z2223 108),(R Z6352 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3050 127),(R Z7092 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4869 u38 38) u102 102),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u32 Z1401 32),(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2400 u102 102),Z6498,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3219,Z7356,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R Z7563 u88 88),(R u65 Z62 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z5192,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5988,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2686,Z6768,Z2686,Z2686⟩⟩,⟨⟨(R Z270 u38 38),Z3733,(R Z7732 u118 118),(R Z270 u38 38)⟩,⟨Z1052,Z5350,Z1052,Z1052⟩,⟨Z2125,Z6166,Z2125,Z2125⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6947 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4775 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1238 26),Z5502,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2300,(R Z6388 u88 88),Z2300,Z2300⟩,⟨(R Z3097 u44 44),Z7131,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z671,Z4893,Z671,Z671⟩,⟨Z1481,(R (R Z5786 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2478,Z6544,Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R Z7408 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,(R Z7632 u118 118),(R u1 Z104 1)⟩,⟨Z922,(R (R Z5237 u36 36) u100 100),Z922,Z922⟩,⟨(R Z1923 u97 97),Z6032,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2719 49),(R Z6797 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3774,Z7831,(R Z299 u102 102)⟩,⟨Z1085,(R (R Z5389 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2155,Z6264,Z2155,Z2155⟩,⟨(R u113 Z2956 113),Z6983,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4803 u36 36) u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u26 Z1291 26),(R (R Z5618 u38 38) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2342,Z6416,Z2342,Z2342⟩,⟨(R u63 Z3127 63),(R Z7170 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z703,Z5066,Z703,Z703⟩,⟨(R u26 Z1506 26),(R (R Z5804 u38 38) u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2527 113),(R Z6594 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R Z7488 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3616,Z7664,(R (R Z165 u12 12) u36 36)⟩,⟨(R Z965 u81 81),(R (R Z5280 u38 38) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2028,Z6072,Z2028,Z2028⟩,⟨(R u63 Z2808 63),Z6829,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z353,Z3832,Z353,Z353⟩,⟨(R Z1153 u31 31),(R (R Z5445 u38 38) u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2176 108),Z6304,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3003,Z7057,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z556 79),Z4837,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1366 u31 31),(R (R Z5676 u38 38) u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2373 u38 38),Z6460,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3183,(R (R Z7318 u88 88) u118 118),Z3183,Z3183⟩⟩,⟨⟨Z719,Z5126,Z719,Z719⟩,⟨(R (R Z1548 u90 90) u96 96),Z5828,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6668 u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3320,(R (R Z7510 u88 88) u118 118),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R Z7539 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z5171,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z5958,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2654,Z6732,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z232 65),Z3680,(R Z7703 u118 118),(R u65 Z232 65)⟩,⟨Z1006,Z5315,Z1006,Z1006⟩,⟨Z2086,Z6128,Z2086,Z2086⟩,⟨Z2871,Z6900,Z2871,Z2871⟩⟩,⟨⟨(R Z403 u88 88),Z4751,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u32 Z1193 32),(R (R Z5480 u38 38) u102 102),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u108 Z2269 108),(R Z6360 u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3061 127),Z7106,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4873 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u76 Z1428 76),(R (R Z5764 u36 36) u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6518,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3226,Z7380,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z7567,(R u65 Z66 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z5199 u38 38) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1885,Z5996,Z1885,Z1885⟩,⟨Z2695,Z6775,Z2695,Z2695⟩⟩,⟨⟨Z275,Z3756,Z7756,Z275⟩,⟨Z1063,Z5360,Z1063,Z1063⟩,⟨(R Z2133 u97 97),(R Z6238 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2920 49),(R Z6955 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4781,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1251,Z5506,Z1251,Z1251⟩,⟨Z2312,(R (R Z6394 u88 88) u118 118),Z2312,Z2312⟩,⟨Z3106,Z7144,Z3106,Z3106⟩⟩,⟨⟨Z685,Z4897,Z685,Z685⟩,⟨Z1492,(R (R Z5791 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u108 Z2493 108),Z6558,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3257 127),Z7423,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,Z7636,(R u65 Z118 65)⟩,⟨(R Z939 u17 17),Z5245,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2002,Z6044,Z2002,Z2002⟩,⟨(R u113 Z2744 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3799,Z7841,(R u15 Z315 15)⟩,⟨Z1092,Z5411,Z1092,Z1092⟩,⟨(R u108 Z2164 108),Z6280,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2966,Z6991,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z524 15),Z4808,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1298 26),(R (R Z5623 u38 38) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2347,Z6434,Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z7295,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z707,(R (R Z5078 u36 36) u100 100),Z707,Z707⟩,⟨(R u32 (R u26 Z1512 26) 32),(R (R Z5808 u38 38) u102 102),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6608,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7494 u88 88),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨Z173,Z3620,Z7672,Z173⟩,⟨Z970,(R (R Z5284 u38 38) u102 102),Z970,Z970⟩,⟨Z2039,Z6090,Z2039,Z2039⟩,⟨(R u63 Z2820 63),(R Z6837 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z366,Z3859,Z366,Z366⟩,⟨Z1171,Z5451,Z1171,Z1171⟩,⟨Z2180,Z6312,Z2180,Z2180⟩,⟨(R Z3013 u90 90),(R Z7066 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4843,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1376,Z5693,Z1376,Z1376⟩,⟨Z2380,Z6468,Z2380,Z2380⟩,⟨Z3194,Z7332,Z3194,Z3194⟩⟩,⟨⟨Z723,Z5137,Z723,Z723⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5844,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6696 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,(R Z7514 u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3452,(R Z7549 u88 88),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z757 79),Z5177,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1783,Z5972,Z1783,Z1783⟩,⟨Z2669,Z6738,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z239 65),Z3691,Z7715,(R u65 Z239 65)⟩,⟨Z1016,Z5323,Z1016,Z1016⟩,⟨(R Z2104 u33 33),Z6140,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2877,Z6929,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z408 1),Z4762,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1198,Z5491,Z1198,Z1198⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6368 u88 88),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3071,Z7112,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),Z4879,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5771 u36 36) u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6526 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7395 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3524,Z7581,(R u65 Z70 65)⟩,⟨(R u82 Z906 82),Z5207,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6016,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R Z2699 u100 100),(R Z6779 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z285,Z3761,(R Z7766 u118 118),Z285⟩,⟨(R Z1072 u81 81),(R (R Z5379 u36 36) u100 100),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2141,Z6246,Z2141,Z2141⟩,⟨(R u49 Z2932 49),Z6970,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,(R (R Z4789 u36 36) u100 100),Z459,Z459⟩,⟨Z1277,Z5592,Z1277,Z1277⟩,⟨Z2327,Z6402,Z2327,Z2327⟩,⟨(R u108 Z3111 108),Z7155,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z690,Z4901,Z690,Z690⟩,⟨Z1496,(R (R Z5796 u38 38) u102 102),Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6566,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z7432 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3579,(R Z7641 u118 118),(R u65 Z129 65)⟩,⟨Z948,(R (R Z5270 u36 36) u100 100),Z948,Z948⟩,⟨Z2007,Z6052,Z2007,Z2007⟩,⟨Z2768,Z6818,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z334 79),Z3813,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1110,Z5431,Z1110,Z1110⟩,⟨Z2168,(R Z6288 u118 118),Z2168,Z2168⟩,⟨(R u26 Z2978 26),Z7008,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z536 u12 12),Z4812,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u26 Z1307 26),Z5647,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2352,(R Z6442 u118 118),Z2352,Z2352⟩,⟨(R u127 Z3154 127),(R Z7308 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z711,Z5090,Z711,Z711⟩,⟨(R u32 Z1516 32),(R (R Z5812 u38 38) u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2544 49),(R Z6624 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),(R Z7501 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3637,Z7682,(R u76 Z181 76)⟩,⟨Z978,Z5290,Z978,Z978⟩,⟨Z2064,Z6098,Z2064,Z2064⟩,⟨(R u127 Z2837 127),Z6845,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z377,Z3866,Z377,Z377⟩,⟨(R Z1179 u88 88),(R (R Z5466 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,Z6336,Z2189,Z2189⟩,⟨(R Z3017 u90 90),Z7081,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u76 Z603 76),Z4848,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1390,Z5704,Z1390,Z1390⟩,⟨Z2387,Z6482,Z2387,Z2387⟩,⟨Z3199,Z7340,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5154 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5849,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u113 Z2621 113),(R Z6704 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R Z7519 u88 88),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R Z7525 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R (R Z5159 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z5867,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2633 113),Z6715,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3645,(R Z7687 u118 118),(R u1 Z200 1)⟩,⟨Z989,Z5297,Z989,Z989⟩,⟨(R (R Z2078 u100 100) u102 102),Z6112,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u127 Z2849 127),Z6878,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z390,Z3880,Z390,Z390⟩,⟨Z1186,(R (R Z5473 u38 38) u102 102),Z1186,Z1186⟩,⟨(R Z2214 u44 44),Z6346,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3037 63),(R Z7088 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4865 u36 36) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u26 Z1396 26),(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2397,Z6492,Z2397,Z2397⟩,⟨Z3213,Z7349,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R Z7556 u88 88),(R u1 Z40 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z5188,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1810,Z5982,Z1810,Z1810⟩,⟨Z2680,(R Z6765 u88 88),Z2680,Z2680⟩⟩,⟨⟨Z261,Z3718,Z7729,Z261⟩,⟨(R Z1046 u17 17),(R (R Z5343 u38 38) u102 102),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2116,Z6160,Z2116,Z2116⟩,⟨(R Z2906 u118 118),(R Z6944 u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z4769,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1205,Z5497,Z1205,Z1205⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6378 u88 88),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R Z3094 u44 44),Z7125,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4888,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1478,(R (R Z5783 u36 36) u100 100),Z1478,Z1478⟩,⟨(R Z2475 u44 44),Z6536,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3250 127),(R Z7401 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,Z7629,(R u1 Z91 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5215,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6026,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u49 Z2707 49),(R Z6794 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3767,Z7819,(R Z296 u102 102)⟩,⟨Z1079,(R (R Z5386 u38 38) u102 102),Z1079,Z1079⟩,⟨Z2146,Z6256,Z2146,Z2146⟩,⟨(R u113 Z2952 113),(R Z6980 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z492,Z4798,Z492,Z492⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5614 u36 36) u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2338,Z6410,Z2338,Z2338⟩,⟨(R u108 Z3117 108),Z7162,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z696,(R (R Z5063 u36 36) u100 100),Z696,Z696⟩,⟨(R u32 Z1502 32),(R (R Z5801 u38 38) u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6588,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3266 63),(R Z7442 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3613,Z7649,(R Z162 u12 12)⟩,⟨Z960,(R (R Z5276 u36 36) u100 100),Z960,Z960⟩,⟨Z2024,Z6064,Z2024,Z2024⟩,⟨(R Z2778 u38 38),Z6826,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1132,Z5440,Z1132,Z1132⟩,⟨(R u108 Z2173 108),Z6298,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2994,Z7035,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z550 79),Z4834,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1341,(R (R Z5671 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2361,Z6454,Z2361,Z2361⟩,⟨(R u127 Z3166 127),(R Z7314 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z716,Z5115,Z716,Z716⟩,⟨Z1536,Z5818,Z1536,Z1536⟩,⟨(R u113 Z2570 113),(R Z6648 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,(R Z7506 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3395,(R Z7530 u88 88),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 Z749 79),(R (R Z5163 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1737 u33 33) u38 38),Z5891,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2645,Z6728,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z225 65),Z3665,(R Z7695 u118 118),(R u65 Z225 65)⟩,⟨(R u82 Z1000 82),Z5310,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6122,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2859,(R Z6883 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R Z400 u88 88),Z3884,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u32 Z1190 32),(R (R Z5477 u38 38) u102 102),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u108 Z2224 108),(R Z6354 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3051 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4870 u38 38) u102 102),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2401,Z6500,Z2401,Z2401⟩,⟨Z3222,Z7359,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R (R Z7564 u88 88) u118 118),(R u65 Z63 65)⟩,⟨(R u79 Z786 79),Z5193,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5990,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2688,Z6769,Z2688,Z2688⟩⟩,⟨⟨(R Z271 u38 38),Z3735,Z7751,(R Z271 u38 38)⟩,⟨Z1053,(R (R Z5353 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2128,Z6168,Z2128,Z2128⟩,⟨(R Z2910 u88 88),(R Z6948 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),Z4776,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1241 26),Z5503,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2301,(R Z6390 u88 88),Z2301,Z2301⟩,⟨Z3099,Z7133,Z3099,Z3099⟩⟩,⟨⟨Z676,Z4894,Z676,Z676⟩,⟨Z1482,(R (R Z5787 u36 36) u100 100),Z1482,Z1482⟩,⟨(R Z2479 u44 44),Z6546,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z7409 u88 88) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,Z7633,(R u65 Z115 65)⟩,⟨Z924,Z5240,Z924,Z924⟩,⟨Z1977,Z6038,Z1977,Z1977⟩,⟨(R u113 Z2738 113),(R Z6799 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z300,Z3793,(R Z7832 u118 118),Z300⟩,⟨Z1086,Z5400,Z1086,Z1086⟩,⟨Z2156,Z6268,Z2156,Z2156⟩,⟨(R u113 Z2958 113),Z6985,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z503,(R (R Z4804 u38 38) u102 102),Z503,Z503⟩,⟨(R u26 Z1292 26),(R (R Z5620 u38 38) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2343,Z6420,Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z7171,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z704,Z5069,Z704,Z704⟩,⟨(R u26 Z1507 26),(R (R Z5805 u38 38) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2530 113),(R Z6596 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z7489 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3617,Z7669,(R (R Z166 u12 12) u36 36)⟩,⟨(R Z966 u81 81),(R (R Z5281 u38 38) u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2029,Z6076,Z2029,Z2029⟩,⟨(R u63 Z2811 63),Z6832,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z354,Z3847,Z354,Z354⟩,⟨(R Z1154 u31 31),Z5448,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 Z2177 108),Z6306,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3005,Z7058,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4839 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1369,(R (R Z5677 u38 38) u102 102),Z1369,Z1369⟩,⟨(R Z2374 u38 38),Z6462,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3185,(R Z7319 u88 88),Z3185,Z3185⟩⟩,⟨⟨Z720,(R (R Z5128 u36 36) u100 100),Z720,Z720⟩,⟨(R (R Z1549 u90 90) u96 96),Z5840,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6670,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3321,(R Z7511 u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R Z7545 u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z5172,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1762 u97 97) u100 100),Z5960,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2656,(R Z6734 u88 88),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z233 65),Z3684,Z7709,(R u65 Z233 65)⟩,⟨(R u82 Z1010 82),(R (R Z5317 u36 36) u100 100),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2089,Z6130,Z2089,Z2089⟩,⟨Z2872,(R Z6918 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R Z404 u88 88),Z4753,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1195,Z5484,Z1195,Z1195⟩,⟨(R u108 Z2271 108),(R Z6362 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3062 127),Z7107,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4874 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1429,(R (R Z5765 u36 36) u100 100),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6520,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3227 u118 118),Z7385,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3517,Z7571,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z793 79),Z5204,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1886,Z6000,Z1886,Z1886⟩,⟨(R Z2696 u100 100),Z6776,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z276,Z3758,Z7758,Z276⟩,⟨Z1064,(R (R (R (R Z5373 u36 36) u38 38) u100 100) u102 102),Z1064,Z1064⟩,⟨(R Z2134 u97 97),(R Z6240 u88 88),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u49 Z2921 49),(R Z6956 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4782,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1254,Z5507,Z1254,Z1254⟩,⟨Z2318,(R (R Z6396 u88 88) u118 118),Z2318,Z2318⟩,⟨(R u108 Z3107 108),Z7151,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z686,Z4898,Z686,Z686⟩,⟨Z1493,(R (R Z5792 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u108 Z2497 108),Z6560,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3258 127),Z7424,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,Z7637,(R u65 Z126 65)⟩,⟨(R Z940 u17 17),(R (R Z5249 u38 38) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2003,(R Z6046 u88 88),Z2003,Z2003⟩,⟨(R u113 Z2745 113),(R Z6805 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3800,Z7850,(R u15 Z320 15)⟩,⟨Z1096,Z5415,Z1096,Z1096⟩,⟨(R u108 Z2165 108),Z6282,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u26 Z2969 26),Z6994,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u15 Z525 15),Z4809,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u26 Z1300 26),Z5636,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2348,Z6436,Z2348,Z2348⟩,⟨(R u127 Z3151 127),Z7296,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z708,(R (R Z5079 u38 38) u102 102),Z708,Z708⟩,⟨(R u32 (R u26 Z1513 26) 32),(R (R Z5809 u38 38) u102 102),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2541,Z6616,Z2541,Z2541⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7497 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3632,Z7674,(R u76 Z175 76)⟩,⟨Z975,Z5285,Z975,Z975⟩,⟨Z2040,Z6092,Z2040,Z2040⟩,⟨(R u63 Z2821 63),Z6838,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z369,Z3860,Z369,Z369⟩,⟨Z1174,Z5452,Z1174,Z1174⟩,⟨Z2181,Z6316,Z2181,Z2181⟩,⟨(R Z3014 u90 90),Z7067,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4845,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1382,Z5701,Z1382,Z1382⟩,⟨Z2381,Z6470,Z2381,Z2381⟩,⟨Z3195,Z7333,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5845,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6698,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R Z7515 u88 88),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3454,(R (R Z7550 u88 88) u118 118),Z35⟩,⟨Z758,Z5179,Z758,Z758⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z5974 u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R Z2670 u36 36),Z6742,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z244,Z3697,(R Z7716 u118 118),Z244⟩,⟨(R Z1021 u88 88),Z5324,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2107 u33 33),Z6144,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2878,(R Z6930 u118 118),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z414 1),Z4764,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1199 32),Z5492,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6370 u88 88),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3073,Z7115,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z648 79),Z4881,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1447,(R (R Z5772 u36 36) u100 100),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6528 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z7396,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3525,(R Z7586 u118 118),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z909 82),Z5209,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1911,Z6018,Z1911,Z1911⟩,⟨Z2700,Z6781,Z2700,Z2700⟩⟩,⟨⟨Z287,Z3762,Z7767,Z287⟩,⟨(R Z1074 u81 81),(R (R Z5380 u36 36) u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2142,Z6248,Z2142,Z2142⟩,⟨(R u113 Z2940 113),Z6971,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4790 u38 38) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1280,Z5596,Z1280,Z1280⟩,⟨Z2328,Z6404,Z2328,Z2328⟩,⟨Z3112,(R Z7156 u118 118),Z3112,Z3112⟩⟩,⟨⟨Z691,Z4902,Z691,Z691⟩,⟨Z1497,(R (R Z5797 u38 38) u102 102),Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6568,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),Z7433,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z7642,(R u65 Z130 65)⟩,⟨Z949,(R (R Z5271 u36 36) u100 100),Z949,Z949⟩,⟨Z2009,Z6054,Z2009,Z2009⟩,⟨(R Z2774 u38 38),Z6819,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3816,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u82 Z1119 82),(R (R Z5434 u38 38) u102 102),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2169,Z6290,Z2169,Z2169⟩,⟨(R u26 Z2981 26),Z7015,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4828 u36 36) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5648,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2354,(R Z6444 u118 118),Z2354,Z2354⟩,⟨(R u127 Z3162 127),(R Z7309 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z712,(R (R Z5092 u36 36) u100 100),Z712,Z712⟩,⟨(R u26 Z1517 26),(R (R Z5813 u38 38) u102 102),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2546 49),Z6628,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),(R Z7502 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3639,(R Z7683 u118 118),(R u76 Z184 76)⟩,⟨Z979,Z5292,Z979,Z979⟩,⟨Z2065,Z6100,Z2065,Z2065⟩,⟨(R u127 Z2840 127),Z6847,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z378,Z3868,Z378,Z378⟩,⟨(R Z1180 u88 88),(R (R Z5469 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2203,Z6338,Z2203,Z2203⟩,⟨Z3018,(R Z7083 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨Z1392,Z5706,Z1392,Z1392⟩,⟨Z2390,Z6484,Z2390,Z2390⟩,⟨Z3200,(R Z7341 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5155 u36 36) u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5851,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2622 113),Z6706,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3353,(R (R Z7520 u88 88) u118 118),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R Z7527 u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z746 79),(R (R Z5160 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z5869,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2634 113),(R Z6717 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3651,Z7690,(R u1 Z201 1)⟩,⟨Z990,Z5307,Z990,Z990⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6114 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z2850 127),Z6880,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z392,Z3881,Z392,Z392⟩,⟨(R u32 Z1187 32),(R (R Z5474 u38 38) u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2217 108),Z6348,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3045 127),(R Z7089 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4866 u36 36) u100 100),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u26 Z1398 26),(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2398 u102 102),Z6494,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3215,Z7350,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R Z7561 u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z767 15),Z5189,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1812 u97 97) u100 100),Z5984,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2682,Z6766,Z2682,Z2682⟩⟩,⟨⟨Z268,Z3719,(R Z7730 u118 118),Z268⟩,⟨(R Z1048 u17 17),Z5345,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2119,(R Z6162 u118 118),Z2119,Z2119⟩,⟨(R (R Z2907 u88 88) u118 118),Z6945,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z4771,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1235,Z5499,Z1235,Z1235⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6380 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3095 u44 44),(R Z7126 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4891,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1479,(R (R Z5784 u36 36) u100 100),Z1479,Z1479⟩,⟨(R Z2476 u44 44),Z6538,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3251 127),(R Z7404 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,(R Z7630 u118 118),(R u1 Z92 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z5219,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6028,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2712 49),(R Z6795 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3769,Z7822,(R Z297 u102 102)⟩,⟨Z1080,(R (R Z5387 u38 38) u102 102),Z1080,Z1080⟩,⟨Z2153,Z6260,Z2153,Z2153⟩,⟨(R u113 Z2953 113),Z6981,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4800,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1287 u81 81),(R (R Z5615 u36 36) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2340,Z6412,Z2340,Z2340⟩,⟨Z3119,Z7167,Z3119,Z3119⟩⟩,⟨⟨Z697,(R (R Z5064 u38 38) u102 102),Z697,Z697⟩,⟨(R u32 Z1503 32),(R (R Z5802 u38 38) u102 102),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2525 113),Z6590,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z7443,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3614,(R Z7650 u118 118),(R (R Z163 u12 12) u36 36)⟩,⟨Z961,(R (R Z5277 u38 38) u102 102),Z961,Z961⟩,⟨Z2025,Z6066,Z2025,Z2025⟩,⟨(R Z2779 u38 38),(R Z6827 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1142,Z5441,Z1142,Z1142⟩,⟨(R u108 Z2174 108),Z6300,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2997,(R Z7036 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z551 79),Z4835,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1343,(R (R Z5673 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2364,Z6456,Z2364,Z2364⟩,⟨Z3175,(R Z7316 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z717,Z5120,Z717,Z717⟩,⟨Z1546,Z5821,Z1546,Z1546⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6660,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3318,(R Z7508 u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R Z7532 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R (R Z5164 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z5954,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨Z2647,(R Z6729 u118 118),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z226 65),Z3666,Z7696,(R u65 Z226 65)⟩,⟨Z1004,Z5312,Z1004,Z1004⟩,⟨Z2083,Z6124,Z2083,Z2083⟩,⟨Z2860,(R Z6887 u88 88),Z2860,Z2860⟩⟩,⟨⟨Z401,Z3885,Z401,Z401⟩,⟨(R u32 Z1191 32),(R (R Z5478 u38 38) u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2235,(R Z6356 u88 88),Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R Z7094 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,(R (R Z4871 u38 38) u102 102),Z618,Z618⟩,⟨(R u32 (R u26 Z1407 26) 32),(R (R Z5761 u36 36) u100 100),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6504,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3224 u118 118),Z7361,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3501,(R Z7565 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z788 79),Z5195,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1817 u97 97),Z5992,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2691,Z6771,Z2691,Z2691⟩⟩,⟨⟨(R Z272 u38 38),Z3745,(R Z7752 u118 118),(R Z272 u38 38)⟩,⟨Z1057,(R (R Z5354 u38 38) u102 102),Z1057,Z1057⟩,⟨(R Z2130 u97 97),Z6234,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6949 u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4777,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1242 26),Z5504,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2302,(R Z6391 u88 88),Z2302,Z2302⟩,⟨(R u108 Z3100 108),Z7134,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z679,Z4895,Z679,Z679⟩,⟨Z1490,(R (R Z5788 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u108 Z2491 108),Z6548,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3255 127),(R Z7410 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,Z7634,(R u65 Z116 65)⟩,⟨Z935,Z5243,Z935,Z935⟩,⟨Z1978,Z6040,Z1978,Z1978⟩,⟨(R u113 Z2739 113),(R Z6800 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3794,Z7837,(R u15 Z308 15)⟩,⟨Z1090,Z5401,Z1090,Z1090⟩,⟨(R Z2162 u44 44),Z6272,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2961,Z6989,Z2961,Z2961⟩⟩,⟨⟨(R Z510 u90 90),Z4806,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1294 26),(R (R Z5621 u38 38) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2344,Z6424,Z2344,Z2344⟩,⟨(R u63 Z3138 63),(R Z7172 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z705,Z5071,Z705,Z705⟩,⟨Z1510,(R (R Z5806 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z6600,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7490 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3618,Z7670,(R (R Z167 u12 12) u36 36)⟩,⟨(R Z967 u81 81),(R (R Z5282 u38 38) u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2030,Z6080,Z2030,Z2030⟩,⟨(R u63 Z2814 63),Z6835,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z364,Z3854,Z364,Z364⟩,⟨Z1167,Z5449,Z1167,Z1167⟩,⟨(R u108 Z2178 108),Z6308,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3008,Z7062,Z3008,Z3008⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4840 u38 38) u102 102),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1370,(R (R Z5678 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2377,Z6464,Z2377,Z2377⟩,⟨Z3189,Z7329,Z3189,Z3189⟩⟩,⟨⟨Z721,Z5134,Z721,Z721⟩,⟨(R Z1550 u96 96),Z5841,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2594,Z6672,Z2594,Z2594⟩,⟨Z3324,(R Z7512 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3430,(R Z7546 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z754 79),Z5173,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1763 u97 97) u102 102),Z5966,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2665,Z6736,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z237 65),Z3686,Z7711,(R u65 Z237 65)⟩,⟨(R u82 Z1011 82),(R (R Z5318 u38 38) u102 102),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2095,Z6132,Z2095,Z2095⟩,⟨Z2874,Z6920,Z2874,Z2874⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4758 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u32 Z1196 32),Z5486,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6364 u88 88),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u127 Z3063 127),Z7108,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4875 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u76 Z1430 76),(R (R Z5769 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6522,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3228 u118 118),Z7387,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,Z7575,(R u65 Z68 65)⟩,⟨(R u82 Z902 82),Z5205,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6004,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R Z2697 u100 100),(R Z6777 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z281,Z3759,Z7763,Z281⟩,⟨(R Z1070 u81 81),(R (R Z5374 u36 36) u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2135 u97 97),Z6242,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u49 Z2927 49),(R (R Z6957 u88 88) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4784,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1273,Z5508,Z1273,Z1273⟩,⟨Z2319,(R Z6398 u88 88),Z2319,Z2319⟩,⟨Z3108,Z7152,Z3108,Z3108⟩⟩,⟨⟨Z688,Z4899,Z688,Z688⟩,⟨Z1494,(R (R Z5794 u38 38) u102 102),Z1494,Z1494⟩,⟨(R u108 Z2498 108),(R Z6562 u118 118),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3259 127),Z7430,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z7639,(R u65 Z127 65)⟩,⟨(R Z941 u17 17),Z5254,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2004,(R Z6048 u88 88),Z2004,Z2004⟩,⟨(R Z2750 u118 118),Z6815,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3810,(R Z7852 u118 118),(R u79 Z328 79)⟩,⟨(R u82 Z1107 82),Z5416,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u108 Z2166 108),Z6284,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u26 Z2972 26),(R Z6999 u118 118),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z530 15),Z4810,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u26 Z1301 26),Z5641,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2349,Z6438,Z2349,Z2349⟩,⟨(R u127 Z3152 127),Z7304,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z709,Z5087,Z709,Z709⟩,⟨(R u32 Z1514 32),(R (R Z5810 u38 38) u102 102),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2542 49),Z6618,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),(R Z7498 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3633,Z7675,(R u76 Z178 76)⟩,⟨Z976,Z5288,Z976,Z976⟩,⟨Z2050,(R Z6094 u118 118),Z2050,Z2050⟩,⟨(R u63 Z2826 63),Z6842,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z372,Z3861,Z372,Z372⟩,⟨(R Z1176 u88 88),Z5453,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2182,Z6320,Z2182,Z2182⟩,⟨(R Z3015 u90 90),(R Z7068 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4846,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1388,Z5702,Z1388,Z1388⟩,⟨Z2384,Z6472,Z2384,Z2384⟩,⟨Z3196,Z7336,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5150 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5846,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6700,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3328,(R Z7516 u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3455,(R Z7551 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z760 15),Z5180,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z5976 u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R Z2671 u36 36),Z6745,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z247,Z3701,Z7717,Z247⟩,⟨Z1023,Z5325,Z1023,Z1023⟩,⟨(R Z2108 u33 33),Z6148,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2884,(R Z6932 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z415 1),Z4765,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1200 32),Z5493,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u108 Z2280 108),(R Z6372 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3082,Z7117,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z656 79),Z4882,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1452,(R (R Z5773 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2454,Z6530,Z2454,Z2454⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7397 u118 118),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z7587,Z88⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z5210,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1912,Z6020,Z1912,Z1912⟩,⟨(R u49 Z2701 49),Z6782,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z290,Z3763,(R Z7768 u118 118),Z290⟩,⟨(R Z1075 u81 81),(R (R Z5383 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2143,Z6250,Z2143,Z2143⟩,⟨(R u113 Z2943 113),Z6972,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4792,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2329,Z6406,Z2329,Z2329⟩,⟨(R u108 Z3113 108),Z7157,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z692,Z4903,Z692,Z692⟩,⟨Z1499,(R (R Z5798 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6572,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z7434,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z139,Z3591,Z7645,Z139⟩,⟨Z950,(R (R Z5273 u36 36) u100 100),Z950,Z950⟩,⟨Z2010,Z6056,Z2010,Z2010⟩,⟨Z2775,Z6821,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z340 79),Z3817,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5436,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2170,Z6292,Z2170,Z2170⟩,⟨(R u26 Z2984 26),Z7026,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4829 u38 38) u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1311 26),Z5650,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2355,Z6448,Z2355,Z2355⟩,⟨(R u127 Z3163 127),(R Z7310 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z713,Z5098,Z713,Z713⟩,⟨(R u26 Z1519 26),(R (R Z5814 u38 38) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2547 49),Z6632,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),(R Z7503 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3641,Z7684,(R Z190 u100 100)⟩,⟨Z980,Z5294,Z980,Z980⟩,⟨Z2066,Z6106,Z2066,Z2066⟩,⟨(R u127 Z2841 127),Z6870,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z380,Z3873,Z380,Z380⟩,⟨Z1181,(R (R Z5470 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2204,Z6340,Z2204,Z2204⟩,⟨(R u63 Z3019 63),(R Z7084 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4860 u36 36) u100 100),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1393,(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),Z1393,Z1393⟩,⟨Z2393,(R Z6486 u118 118),Z2393,Z2393⟩,⟨Z3201,Z7342,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5156 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5858,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u113 Z2623 113),Z6708,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3357,(R Z7521 u88 88),Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37414 ok37414)
