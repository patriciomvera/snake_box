import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s29118 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 909828286778523704) (lf 57349)) (node (lf 8117288054694580748428) (lf 136351119769646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15772246155) (lf 860285396368900132) (lf 15772246155) (lf 15772246155)) (node (lf 7584211023) (lf 6936723444023752441864) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731907717) (lf 3490135) (lf 9731907717) (lf 9731907717)) (node (lf 15503581351) (lf 102266795671606) (lf 15503581351) (lf 15503581351)) (node (lf 50033618214931) (lf 1004411579963850794) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114405) (lf 738671709728833556) (lf 16712114405) (lf 16712114405))) (node (node (lf 44531361882121) (lf 3506557) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 9298240000213807661152) (lf 1499191) (lf 1499191)) (node (lf 1567320846489067548) (lf 1004417078461595704) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 70926889492573) (lf 846766895805202468) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1253401) (lf 7895990173451506008088) (lf 1253401) (lf 1253401)) (node (lf 138551150198940) (lf 860288693293219852) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443613413) (lf 111057050468426) (lf 16443613413) (lf 16443613413)) (node (lf 17249050817) (lf 846770195413827626) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 909830483788464188) (lf 1409359877)) (node (lf 1269903) (lf 131953610063926) (lf 1269903) (lf 1269903)) (node (lf 129756332376204) (lf 936838888822538276) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129856913489) (lf 8707709954294892953608) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 1342130966160039946) (lf 119861129461846) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16443482261) (lf 122607894986800) (lf 16443482261) (lf 16443482261)) (node (lf 16577781975) (lf 1098959680723877908) (lf 16577781975) (lf 16577781975))) (node (node (lf 936836693155217544) (lf 9297861653864642740240) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9076653868811560468630) (lf 738665112055087112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 1004423675799896124) (lf 1810589) (lf 1810589)) (node (lf 141304224719085) (lf 936838888352776228) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715631349909) (lf 9150449835259330035736) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115557171361) (lf 122604942458892) (lf 106115557171361) (lf 106115557171361)) (node (lf 1108016365720617126) (lf 122609505992784) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3350935) (lf 936849882931986480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3178821) (lf 9003074060844199149628) (lf 1105927)) (node (lf 6509830169) (lf 123159664394326) (lf 6509830169) (lf 6509830169)) (node (lf 131405532717255) (lf 1099000915631702052) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541484) (lf 738667307924226060) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1206980094170578948) (lf 3309929) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 91277957943850287122169870) (lf 8043708263219759530048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798001593970114710) (lf 12818645040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445145505848) (lf 1098959680724336660) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161436819) (lf 131951059927056) (lf 14161436819) (lf 14161436819)) (node (lf 1116998273120780440) (lf 891787499385962504) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 106390194929471084095471648) (lf 122609640030276) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974943) (lf 936839987327270950) (lf 974943) (lf 974943))) (node (node (lf 10537361555) (lf 123155772080156) (lf 10537361555) (lf 10537361555)) (node (lf 1468229559387799623) (lf 1004396185324437524) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 8255266859) (lf 12818645080) (lf 8255266859) (lf 8255266859)) (node (lf 3195157) (lf 129749620391984) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 129749620686916) (lf 13355901063)) (node (lf 19596091396) (lf 131953073193006) (lf 19596091396) (lf 19596091396)) (node (lf 1712335) (lf 1004423674323501094) (lf 1712335) (lf 1712335)) (node (lf 16577880275) (lf 846753700323491852) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 3195253) (lf 9731956875) (lf 9731956875)) (node (lf 1369155862660497424) (lf 9150566958536455831630) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 104576584825608357357895706) (lf 936846585403932722) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255135803) (lf 936838887815643172) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910035) (lf 85772107743256) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150619963546) (lf 1098953083654496264) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 909835982755938374) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 1062940778772856870) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 8043708243428550230044) (lf 51129237020685) (lf 51129237020685)) (node (lf 13960265864) (lf 945837291984273428) (lf 13960265864) (lf 13960265864)) (node (lf 13429788193594314408036) (lf 1099008064269221996) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473695) (lf 828760193877082162) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 8707800052675719594040) (lf 155655)) (node (lf 8117414157133615890572) (lf 1572928) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14832771275) (lf 1004403882979688484) (lf 14832771275) (lf 14832771275)) (node (lf 16175194347) (lf 74771354484744) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268844169) (lf 3227993) (lf 10268844169) (lf 10268844169)) (node (lf 1035927981531652230) (lf 136351656640566) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1522279352254488594) (lf 105014769680426) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 8121147507) (lf 6789149498030877360148) (lf 8121147507) (lf 8121147507))) (node (node (lf 82209907429036952849072140) (lf 3408255) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855638) (lf 12818571332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 990896933730746424) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329235005) (lf 990882084149559332) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 18143619751945) (lf 105563317338136) (lf 18143619751945) (lf 18143619751945)) (node (lf 516155) (lf 105012756250636) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1062960569982378058) (lf 1892455) (lf 1892455)) (node (lf 17248952545) (lf 1062942977796112426) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 103361072889916) (lf 2483134469)) (node (lf 1564823) (lf 113262583201856) (lf 1564823) (lf 1564823)) (node (lf 44535523139655) (lf 105014367027236) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695729) (lf 8707773004689676255240) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 129205167055019) (lf 131956025983066) (lf 129205167055019) (lf 129205167055019)) (node (lf 134155184259220) (lf 14965833776) (lf 134155184259220) (lf 134155184259220)) (node (lf 2039929) (lf 7453313349478921994260) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 105562780467216) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 105012487651336) (lf 66524279136281) (lf 66524279136281)) (node (lf 794719) (lf 1099000917242314812) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 9002947946860493013028) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 720660063086346376) (lf 9150512885654113337368) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9445602264933595545760) (lf 76972794044428) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196226605860044900) (lf 1099000918584492112) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260681) (lf 1062950674377408560) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 1062960569982206020) (lf 2617368583)) (node (lf 10805813401) (lf 131956025983066) (lf 10805813401) (lf 10805813401)) (node (lf 8191291231262545068174) (lf 122606686961702) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 738667311682322444) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720901) (lf 3244397) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384938639) (lf 8855401031261475225664) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769369) (lf 129755190755376) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315284664) (lf 8117315080136474017828) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182728842672787832836) (lf 9150449830861283524624) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 32439015923739) (lf 1004418174752014344) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214564941984) (lf 120959097602116) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105591) (lf 1098969576328527910) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 95667980976156) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504854511622) (lf 1004400583371014164) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906726091) (lf 129749620613208) (lf 15906726091) (lf 15906726091)) (node (lf 3375385) (lf 114356189265968) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271623) (lf 3490127) (lf 1098992666073038928) (lf 13745036271623)) (node (lf 160535408844804) (lf 8264961095818015064110) (lf 160535408844804) (lf 160535408844804)) (node (lf 15101206735) (lf 1062954526560845862) (lf 15101206735) (lf 15101206735)) (node (lf 9224480056519836713138) (lf 1062926485121695756) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 3252619) (lf 11745222795) (lf 11745222795)) (node (lf 63225878437907) (lf 9150666037728258162766) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029675210) (lf 1004423675128807474) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 1062939679261065252) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175955) (lf 9297861658262689251352) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311931) (lf 1004384090159480844) (lf 68723839311931) (lf 68723839311931)) (node (lf 133056612319460) (lf 1004418178912763974) (lf 133056612319460) (lf 133056612319460)) (node (lf 8658067569) (lf 8707854085975643488294) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280076) (lf 8265105201110486532124) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033081278475) (lf 1004423673115541524) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639378441600868452) (lf 630578720528236552) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3195173) (lf 9002920932959310135346) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 101162049798200) (lf 1138821)) (node (lf 778255) (lf 1835104) (lf 778255) (lf 778255)) (node (lf 14832722061) (lf 90166329376804) (lf 14832722061) (lf 14832722061)) (node (lf 16040943823) (lf 1098953083654111240) (lf 16040943823) (lf 16040943823))) (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 12416491657) (lf 131954281152576) (lf 12416491657) (lf 12416491657)) (node (lf 14430134419) (lf 105014769811498) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 9002776801278559600660) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520417976457) (lf 83572547584016) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802102669491) (lf 14966128703) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853149) (lf 122607895380024) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658288700) (lf 8117459195324550135844) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48932092846101) (lf 123155503644696) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564859) (lf 1004411577950584844) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 945870277333106768) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 909824986230177840) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3277117) (lf 936852083566051388) (lf 4630814725)) (node (lf 8191210140627507527822) (lf 131954281152576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929465414) (lf 105014367158308) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454063665) (lf 1062924286098604040) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128654538793098) (lf 8855301946572114755638) (lf 128654538793098) (lf 128654538793098)) (node (lf 103367511432038939215151126) (lf 122609505796144) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122665) (lf 8707691946493453205524) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10134659219) (lf 131951059927056) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 860288693024784392) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843423) (lf 111063492804676) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345131196) (lf 90166933520420) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 828750302635262088) (lf 9150566928849641881624) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 21743837188) (lf 1098983321835044876) (lf 21743837188) (lf 21743837188)) (node (lf 1621361844068098148) (lf 115455701016658) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3195149) (lf 103361072824368) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3227975) (lf 1062963868517138500) (lf 4765048839)) (node (lf 10805780625) (lf 136354475212896) (lf 10805780625) (lf 10805780625)) (node (lf 62128917192783) (lf 860290894061338662) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896979) (lf 8707610877302113878028) (lf 7986896979) (lf 7986896979))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 9150666030031676768320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 134153237332016) (lf 1794139) (lf 1794139)) (node (lf 140754200461496) (lf 8117333094534983532580) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10268876947) (lf 8855364976076177129488) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550600218) (lf 990896930509520904) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 6980100164) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 846767993974652966) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 113260167282716) (lf 14698373275) (lf 14698373275)) (node (lf 15503909063) (lf 105013293121556) (lf 15503909063) (lf 15503909063)) (node (lf 16846250187) (lf 120959097700444) (lf 16846250187) (lf 16846250187)) (node (lf 3375389) (lf 6980042800) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1188963496369373188) (lf 3244369) (lf 1098999263142936668) (lf 1188963496369373188)) (node (lf 30239724199943) (lf 8265006131814288850990) (lf 30239724199943) (lf 30239724199943)) (node (lf 1712273) (lf 105014769352746) (lf 1712273) (lf 1712273)) (node (lf 13724936103172250681444) (lf 8707800028486463782924) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892968591) (lf 3473785) (lf 13892968591) (lf 13892968591)) (node (lf 133603213631667) (lf 9298140915524447191126) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 1099000916571226162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 9002812838871671652388) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 105563317338136) (lf 12282175639) (lf 12282175639)) (node (lf 106115557187741) (lf 860278797688422412) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258181) (lf 108858631249990) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 801734195516145706) (lf 8658034785) (lf 8658034785))) (node (node (lf 88521223348365) (lf 9150593952646429409308) (lf 88521223348365) (lf 88521223348365)) (node (lf 1486246156383641610) (lf 1098959680724262932) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 139104396091621) (lf 9002677715489687502856) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326245) (lf 846777891995222072) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3195187) (lf 8707854095871248138296) (lf 1204363)) (node (lf 1319055) (lf 105565330604086) (lf 1319055) (lf 1319055)) (node (lf 15906513037) (lf 1004411579561197604) (lf 15906513037) (lf 15906513037)) (node (lf 16040714415) (lf 7453331357280361742344) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885804043) (lf 3244381) (lf 2885804043) (lf 2885804043)) (node (lf 12349390984) (lf 119860592590926) (lf 12349390984) (lf 12349390984)) (node (lf 1089990970954113170) (lf 1099000916034355242) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130775) (lf 81369766428692) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674566190327676371080) (lf 85771570872336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7010591510958326464662) (lf 1004379691844468744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 122608163520572) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245805) (lf 8117477209723059650596) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84122774184073) (lf 8855256894083166552088) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222010417) (lf 945832893937762316) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911015) (lf 990906280049344592) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 1062947375842476080) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 1098981670956761148) (lf 10000375941)) (node (lf 4362346525) (lf 119860592590926) (lf 4362346525) (lf 4362346525)) (node (lf 131405666967755) (lf 1062939679261450276) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225898279995991730552880) (lf 1098953083654569992) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9887580933094851559428) (lf 3178857) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189349415) (lf 9150566947541339553850) (lf 26941189349415) (lf 26941189349415)) (node (lf 1108007568553951430) (lf 14965997616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926621024345) (lf 1098959680724041748) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12013723795) (lf 8264925050528321617936) (lf 12013723795) (lf 12013723795)) (node (lf 12953526425) (lf 105012487815176) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 114355585286212) (lf 1843297) (lf 1843297)) (node (lf 9445872510601273245884) (lf 1062939679261524004) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 3959660571) (lf 9298167903037351002136) (lf 3959660571) (lf 3959660571)) (node (lf 1630279) (lf 1004392886789505044) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1099000918718709842) (lf 7315742795) (lf 7315742795)) (node (lf 3457297) (lf 114354578554928) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 129749620555844) (lf 13355786375)) (node (lf 15100813457) (lf 138555109113976) (lf 15100813457) (lf 15100813457)) (node (lf 1513271053890756686) (lf 1004413778718703654) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577896691) (lf 1062926485121531916) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 3482023) (lf 5301739535) (lf 5301739535)) (node (lf 62125695688721) (lf 9150548944137946316878) (lf 62125695688721) (lf 62125695688721)) (node (lf 67626072694859) (lf 105015306387506) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 828752495148138532) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268876933) (lf 8855401004873196158992) (lf 10268876933) (lf 10268876933)) (node (lf 103916399583387) (lf 122604674154504) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 129757338239044) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 846767996390572070) (lf 2023663) (lf 2023663))) (node (node (lf 33537051025421) (lf 131951865233436) (lf 33537051025421) (lf 33537051025421)) (node (lf 1704134) (lf 1004411578487455764) (lf 1704134) (lf 1704134)) (node (lf 1941613) (lf 129749620686943) (lf 1941613) (lf 1941613)) (node (lf 3522845) (lf 1098999263142838320) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9731907719) (lf 3227987) (lf 9731907719) (lf 9731907719)) (node (lf 1324114368627269638) (lf 9150548926545760272430) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 16175079633) (lf 105014769516586) (lf 16175079633) (lf 16175079633)) (node (lf 16712114419) (lf 1098955282677825548) (lf 16712114419) (lf 16712114419))) (node (node (lf 26939175854093) (lf 3219847) (lf 26939175854093) (lf 26939175854093)) (node (lf 133053390700723) (lf 9298239994716249522262) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725718605853) (lf 891813887665029176) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 846766894463025188) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159239) (lf 123155503644696) (lf 12282159239) (lf 12282159239)) (node (lf 105565801365660) (lf 105012756086796) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315693605) (lf 1098987168514957382) (lf 7315693605) (lf 7315693605)) (node (lf 8657838145) (lf 9002812842170206535722) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506572181645) (lf 102266258800686) (lf 121506572181645) (lf 121506572181645)) (node (lf 15772278987) (lf 860280998322323492) (lf 15772278987) (lf 15772278987)) (node (lf 1135039063399416036) (lf 738665111585325064) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260711) (lf 101162049634360) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 8707773031077955321912) (lf 90117)) (node (lf 8117414157133615939732) (lf 138550143057966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129207314800843) (lf 801730900001177636) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 8707610875103090622472) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268778629) (lf 3539287) (lf 10268778629) (lf 10268778629)) (node (lf 12282290311) (lf 105565330604086) (lf 12282290311) (lf 12282290311)) (node (lf 1522279352254513235) (lf 1004413778987139114) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 16980549861) (lf 8707601874500905631764) (lf 16980549861) (lf 16980549861))) (node (node (lf 44533509398541) (lf 3539325) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339772796967) (lf 9298276029010826690656) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305051) (lf 1004418177973239864) (lf 15101305051) (lf 15101305051)) (node (lf 70926889492541) (lf 846766896878944292) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 13745439023113) (lf 8264925054926368129048) (lf 13745439023113) (lf 13745439023113)) (node (lf 138551351550108) (lf 828739303625916428) (lf 138551351550108) (lf 138551351550108)) (node (lf 15906676901) (lf 122609103208522) (lf 15906676901) (lf 15906676901)) (node (lf 17249018097) (lf 9002857878166480322602) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 936852081955340348) (lf 2483101701)) (node (lf 1564827) (lf 136351656640566) (lf 1564827) (lf 1564827)) (node (lf 129757137682572) (lf 1004417077119418404) (lf 129757137682572) (lf 129757137682572)) (node (lf 62129856913457) (lf 9002857859474782650376) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403029131) (lf 3440993) (lf 10403029131) (lf 10403029131)) (node (lf 1342130966965346314) (lf 123159664394326) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 16376365266) (lf 105015977410608) (lf 16376365266) (lf 16376365266)) (node (lf 16577781943) (lf 9002812830075578630164) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 95667175669776) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1004392885984198664) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 105015977771068) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719037) (lf 8117504231320823922724) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 101715094446217) (lf 7896134288639582126104) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197728417) (lf 990868890211549196) (lf 141300197728417) (lf 141300197728417)) (node (lf 66528037642343) (lf 1062963868517138495) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178761) (lf 101160975794224) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 108858631045188) (lf 1006706695)) (node (lf 4362346513) (lf 131955757547606) (lf 4362346513) (lf 4362346513)) (node (lf 113813078204559) (lf 860280998456541222) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507124990160) (lf 6936714439023520940044) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1206980094371930116) (lf 3342697) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 91277957943850287122137102) (lf 8265069192104676802624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 66526963769431) (lf 6980100144) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775554745) (lf 9003074038853966594068) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7748434236364146507923) (lf 9297996761853464100880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1004411577682149384) (lf 1531963) (lf 1531963)) (node (lf 106390194929471083827036192) (lf 12818513988) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 909407) (lf 91265371078694) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 131951865233436) (lf 10537361547) (lf 10537361547)) (node (lf 1468220762757849094) (lf 105013292957716) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7181262891) (lf 6980100184) (lf 7181262891) (lf 7181262891)) (node (lf 3277077) (lf 134148203774000) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 134148204068932) (lf 13356032135)) (node (lf 19596607525) (lf 138550143057966) (lf 19596607525) (lf 19596607525)) (node (lf 15101206735) (lf 105014501376038) (lf 15101206735) (lf 15101206735)) (node (lf 16846315731) (lf 7453331359479384997900) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 3277173) (lf 9731956871) (lf 9731956871)) (node (lf 1369155863667154960) (lf 9298140911126400680014) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 121510733439179) (lf 1004417078058942514) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599027) (lf 90165859450916) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677910023) (lf 85772107743256) (lf 1677910023) (lf 1677910023)) (node (lf 9224227823600260169882) (lf 1099000913752653832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1004413780866187334) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 8707773021182350671910) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569877) (lf 8265069172313467502620) (lf 51131384569877) (lf 51131384569877)) (node (lf 1704072) (lf 1004418175557320724) (lf 1704072) (lf 1704072)) (node (lf 1639371844329750628) (lf 1099008066416705644) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3490079) (lf 9002839868166017318962) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 9002947957855609290808) (lf 155659)) (node (lf 778273) (lf 1687630) (lf 778273) (lf 778273)) (node (lf 15906513099) (lf 860290893927120932) (lf 15906513099) (lf 15906513099)) (node (lf 16175194343) (lf 74772696662024) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268844169) (lf 3277145) (lf 10268844169) (lf 10268844169)) (node (lf 12416508069) (lf 105565599039546) (lf 12416508069) (lf 12416508069)) (node (lf 12470512453668972421138) (lf 122606955724842) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 8121147479) (lf 9002758786880050085908) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907429036952849072136) (lf 3473791) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 14965997631) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810651) (lf 1004423675531460664) (lf 1810651) (lf 1810651)) (node (lf 68726792364093) (lf 90166933356580) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48930482233365) (lf 113259898847256) (lf 48930482233365) (lf 48930482233365)) (node (lf 516151) (lf 76972189843468) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1062972121162809418) (lf 7449944167) (lf 7449944167)) (node (lf 17248952513) (lf 8707800044979138199594) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 1062952873400762428) (lf 4630618117)) (node (lf 1826967) (lf 117660629778496) (lf 1826967) (lf 1826967)) (node (lf 61028331806795) (lf 90166329540644) (lf 61028331806795) (lf 61028331806795)) (node (lf 70926084186161) (lf 936823496263729160) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13624270987) (lf 3539297) (lf 13624270987) (lf 13624270987)) (node (lf 129204361715851) (lf 131956428636256) (lf 129204361715851) (lf 129204361715851)) (node (lf 16376365204) (lf 122608834625584) (lf 16376365204) (lf 16376365204)) (node (lf 66528440393833) (lf 7674674278363839266836) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422773267) (lf 113259361976336) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023577) (lf 122604673695752) (lf 66524816023577) (lf 66524816023577)) (node (lf 778331) (lf 108864469516356) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 945846088681275428) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 828750302635278484) (lf 8043744270026546003992) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1153027620231151776) (lf 122604942589964) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1621357445551800420) (lf 115461539430482) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293449) (lf 1098979471933243440) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 945870276460675140) (lf 4764852231)) (node (lf 10805813393) (lf 136354072559706) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092566125297806) (lf 860285396503117862) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255348851) (lf 8707601870102859120652) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537279629) (lf 3309933) (lf 10537279629) (lf 10537279629)) (node (lf 855780147877691534) (lf 9150548936441364922432) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1549304248956297302) (lf 129749620613168) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153058410315284664) (lf 747687705076613156) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1243006692703223812) (lf 7896134284241535614992) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 67623924949035) (lf 105012487979016) (lf 67623924949035) (lf 67623924949035)) (node (lf 9445746397716005126304) (lf 120952655151172) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105583) (lf 9002812839971183280166) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 100066027552796) (lf 14698111123) (lf 14698111123)) (node (lf 14430101703) (lf 828743701672427540) (lf 14430101703) (lf 14430101703)) (node (lf 15906726059) (lf 129757338239064) (lf 15906726059) (lf 15906726059)) (node (lf 3424537) (lf 1062963868517138480) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271621) (lf 3539279) (lf 1062963868517335120) (lf 13745036271621)) (node (lf 15369281669) (lf 9297978763947629002798) (lf 15369281669) (lf 15369281669)) (node (lf 14027448465) (lf 1062972118746890278) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 891789699013197836) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 3375481) (lf 13892706443) (lf 13892706443)) (node (lf 1378164161762451474) (lf 8265123247394833252438) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 8191345281055680184474) (lf 97863514972210) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 1098968476816900132) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 95667712540696) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 860277698176778252) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 108858027212870) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 9003001991155533185062) (lf 8658067553) (lf 8658067553))) (node (node (lf 86322065875085) (lf 9298122869240100470812) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979607051) (lf 81370840555540) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104396091627) (lf 8707493781512778776584) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227941) (lf 1098976173398753330) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1062950674377670712) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 1966192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906463885) (lf 122606552907812) (lf 15906463885) (lf 15906463885)) (node (lf 16040943791) (lf 9002812823478508863496) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812045835) (lf 3440987) (lf 1812045835) (lf 1812045835)) (node (lf 101166211170440) (lf 136352327729216) (lf 101166211170440) (lf 101166211170440)) (node (lf 16309248211) (lf 122606955855914) (lf 16309248211) (lf 16309248211)) (node (lf 7986667575) (lf 828743699055116308) (lf 7986667575) (lf 7986667575))) (node (node (lf 114908697043081) (lf 83572547584016) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107859607) (lf 134155384815679) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 1062972119954849848) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 891802893152731172) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48932092846089) (lf 131951596797976) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 909804096918732812) (lf 1564855) (lf 1564855)) (node (lf 7449927719) (lf 1004418179583852624) (lf 7449927719) (lf 7449927719)) (node (lf 3219847) (lf 936846584397054000) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 8707800054874742849596) (lf 9463472261)) (node (lf 1318945) (lf 136352327729216) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929465358) (lf 90166933577764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991999184976) (lf 8707854069482969071624) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1155085) (lf 3260771) (lf 1155085) (lf 1155085)) (node (lf 128655344099466) (lf 8265105215404137693238) (lf 128655344099466) (lf 128655344099466)) (node (lf 103367511432038939215052822) (lf 122609640030256) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 9002839851673342902292) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10403094675) (lf 136349106503696) (lf 10403094675) (lf 10403094675)) (node (lf 12416639129) (lf 1004403881100640264) (lf 12416639129) (lf 12416639129)) (node (lf 1827035) (lf 111057050353732) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 1062939679261392932) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269787) (lf 9298140881439586730008) (lf 1269787) (lf 1269787)) (node (lf 178127595151364) (lf 1098955282677751820) (lf 178127595151364) (lf 178127595151364)) (node (lf 1925227) (lf 122609640210514) (lf 1925227) (lf 1925227)) (node (lf 3244301) (lf 1062952873400696880) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3260743) (lf 1098992666072973380) (lf 9597689991)) (node (lf 12953329817) (lf 138553498501216) (lf 12953329817) (lf 12953329817)) (node (lf 53331750412305) (lf 105014501081126) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332435) (lf 765688909446594572) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140973579) (lf 3375473) (lf 1140973579) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 8043744299713359953998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398278219) (lf 134148203995184) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 765702103586127908) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 9150512881256066826256) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648939) (lf 1004423672310235144) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 14966128708) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 7453331373773036159014) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 14430036103) (lf 81370236354580) (lf 14430036103) (lf 14430036103)) (node (lf 16846250155) (lf 122610311299164) (lf 16846250155) (lf 16846250155)) (node (lf 3391773) (lf 129749620555824) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188963496839159814) (lf 3293521) (lf 1099008059235991656) (lf 1188963496839159814)) (node (lf 56628003266567) (lf 9150449847353957941294) (lf 56628003266567) (lf 56628003266567)) (node (lf 16175079633) (lf 122606955397162) (lf 16175079633) (lf 16175079633)) (node (lf 1675405039932162148) (lf 990868890010189836) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133602945163411) (lf 8855446079352376918102) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810525) (lf 860290895269298232) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 828752497295687716) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429659287) (lf 113259898847256) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472891) (lf 1004393985764278284) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258149) (lf 122608834904134) (lf 7047258149) (lf 7047258149)) (node (lf 8658034753) (lf 828755793683021866) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914654638229) (lf 9150666010240467468316) (lf 103914654638229) (lf 103914654638229)) (node (lf 1486246157188947978) (lf 1099000914557960212) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16175177957) (lf 738665108900970504) (lf 16175177957) (lf 16175177957)) (node (lf 3162407) (lf 8707709980683172020280) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 80273610948740) (lf 3277107) (lf 1062950674377801784) (lf 80273610948740)) (node (lf 1564833) (lf 113261912113206) (lf 1564833) (lf 1564833)) (node (lf 15906611341) (lf 909832139095752740) (lf 15906611341) (lf 15906611341)) (node (lf 8855513644349823500462) (lf 7674692286165279014920) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885902347) (lf 3277149) (lf 2885902347) (lf 2885902347)) (node (lf 12349374600) (lf 123159127523406) (lf 12349374600) (lf 12349374600)) (node (lf 16443482323) (lf 105015306240048) (lf 16443482323) (lf 16443482323)) (node (lf 16712130743) (lf 990873288056373268) (lf 16712130743) (lf 16712130743))) (node (node (lf 936828446616682632) (lf 8043483056850111528976) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925158) (lf 666607518017028104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 936852082962071612) (lf 15101304989) (lf 15101304989)) (node (lf 139105067245757) (lf 909817291662245924) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101715094462613) (lf 7896071238244798824472) (lf 101715094462613) (lf 101715094462613)) (node (lf 96718788228421268288241696) (lf 1004418175020449804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 990906273606893648) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 1098976173398310960) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 990895279094595644) (lf 11074117765)) (node (lf 6509830173) (lf 123159127523406) (lf 6509830173) (lf 6509830173)) (node (lf 114912858300559) (lf 1062972118612672548) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107217) (lf 9003074032256896827400) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9887580933094851559428) (lf 3211625) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941189316623) (lf 9298167921729048674362) (lf 26941189316623) (lf 26941189316623)) (node (lf 999917328870719638) (lf 120959097602096) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66527500640313) (lf 9002920916466635718676) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161207443) (lf 9150368766067990708240) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 74773166587912) (lf 16711688377) (lf 16711688377)) (node (lf 53332555800657) (lf 122609505796164) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056891) (lf 1098968476817358884) (lf 1056891) (lf 1056891))) (node (node (lf 6107144219) (lf 9150666008041444212760) (lf 6107144219) (lf 6107144219)) (node (lf 56630687948871) (lf 860278798225293332) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742763) (lf 120959097602136) (lf 7315742763) (lf 7315742763)) (node (lf 3490065) (lf 5906137136) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3195211) (lf 120953259130948) (lf 11208351879)) (node (lf 15101075617) (lf 100067235512366) (lf 15101075617) (lf 15101075617)) (node (lf 1513262256791076880) (lf 1004417077253636134) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846332147) (lf 9002812825677532119052) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723147) (lf 3506545) (lf 5301723147) (lf 5301723147)) (node (lf 62126769446929) (lf 9298122896727891165262) (lf 62126769446929) (lf 62126769446929)) (node (lf 50033349713947) (lf 97862910771250) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 846766893926055972) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 8855446040869469945872) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393259) (lf 1062924286098399240) (lf 138001394393259) (lf 138001394393259)) (node (lf 1594336947366314084) (lf 134153237332036) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 2023647) (lf 8707709970787567370278) (lf 2023647) (lf 2023647))) (node (node (lf 18143888187405) (lf 138548935098396) (lf 18143888187405) (lf 18143888187405)) (node (lf 13960265864) (lf 1004413777510744084) (lf 13960265864) (lf 13960265864)) (node (lf 68727060930667) (lf 129757338239080) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359007) (lf 129749620686896) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10268778631) (lf 3277139) (lf 10268778631) (lf 10268778631)) (node (lf 1324114369164140550) (lf 8855446057362144362542) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 16174948497) (lf 93464864260138) (lf 16174948497) (lf 16174948497)) (node (lf 16980549875) (lf 9003074034455920082956) (lf 16980549875) (lf 16980549875))) (node (node (lf 26939175854089) (lf 3375485) (lf 26939175854089) (lf 26939175854089)) (node (lf 133053122240658) (lf 9150593986731289870426) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725987057693) (lf 1004411580903374904) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084797) (lf 7305757420083579682852) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14429642887) (lf 131951596797976) (lf 14429642887) (lf 14429642887)) (node (lf 138551351550138) (lf 122604942131212) (lf 138551351550138) (lf 138551351550138)) (node (lf 7852564549) (lf 1099000917913403462) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 828755795830571050) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730837) (lf 105564793733166) (lf 121508719730837) (lf 121508719730837)) (node (lf 13893197963) (lf 1004396186398179364) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 8117306057544056471560) (lf 1957999) (lf 1957999)) (node (lf 3309863) (lf 1062950674377506872) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 936849883469054008) (lf 155653)) (node (lf 8117414157133615939724) (lf 1490998) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 120410416439435) (lf 1004400584444756004) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 801715503818473480) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268778629) (lf 3178841) (lf 10268778629) (lf 10268778629)) (node (lf 15503646887) (lf 117659958689846) (lf 15503646887) (lf 15503646887)) (node (lf 1522266157846519826) (lf 1004417077522071594) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1135043461982863588) (lf 9002749779680795328532) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 26940249612297) (lf 3359103) (lf 26940249612297) (lf 26940249612297)) (node (lf 30239992635415) (lf 122605479125012) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 105015709204536) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 8707709969688055742500) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48929945346069) (lf 9150368770466037219352) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 1004403881369075724) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 1004423676739420234) (lf 16443547813) (lf 16443547813)) (node (lf 17249018081) (lf 909820588183814186) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 103359999148092) (lf 4630585349)) (node (lf 1826971) (lf 131953878499386) (lf 1826971) (lf 1826971)) (node (lf 129757137731724) (lf 945846088077295652) (lf 129757137731724) (lf 129757137731724)) (node (lf 70926084186217) (lf 74773770567688) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380318601226) (lf 138552827412566) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14765670548) (lf 12818350128) (lf 14765670548) (lf 14765670548)) (node (lf 16577650871) (lf 828743699860488212) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 1179664) (lf 1812111379) (lf 1812111379)) (node (lf 35737953558553) (lf 1004393985495842824) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 122608163815484) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653501) (lf 936838889426518052) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 101715631349897) (lf 8043708241229526974488) (lf 101715631349897) (lf 101715631349897)) (node (lf 869299194305118368) (lf 1004423672578670604) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642341) (lf 1062963868517261392) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211529) (lf 990893079265738800) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 1062958370958917700) (lf 2617319431)) (node (lf 6509830161) (lf 136353804124246) (lf 6509830161) (lf 6509830161)) (node (lf 131405532717199) (lf 1004396186532397094) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541456) (lf 7674584201973245181964) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 86321394720907) (lf 3178861) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 8043744292016778559552) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332287348761) (lf 14966128688) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303956283577) (lf 6936723459416915230756) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 7896071233846752313360) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 936823495659749384) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564942032) (lf 6376063044) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138689183988937637950) (lf 990883183661023270) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 136349911810076) (lf 12550643867) (lf 12550643867)) (node (lf 1468229558850871302) (lf 122605479002132) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040960235) (lf 14966128728) (lf 16040960235) (lf 16040960235)) (node (lf 3293461) (lf 1062958370958917680) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 1099008059235991620) (lf 7305658333200028598407)) (node (lf 160535408844804) (lf 6863008546213539004462) (lf 160535408844804) (lf 160535408844804)) (node (lf 16174948559) (lf 91266445205542) (lf 16174948559) (lf 16174948559)) (node (lf 16846315699) (lf 846753702739410956) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 3309941) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 8855446074954330406990) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 105015306551346) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599019) (lf 990882084149395492) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 8043483061248158040088) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 860268902083624972) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 936857580520210502) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 8707800042780114944038) (lf 2105473) (lf 2105473))) (node (node (lf 51131384569869) (lf 9150512887853136592924) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663051) (lf 105013293285396) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868458) (lf 6936606350433440595976) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3522847) (lf 936846584397201458) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1161938600137375748) (lf 3178801) (lf 945857082723811384) (lf 1161938600137375748)) (node (lf 778267) (lf 1753174) (lf 778267) (lf 778267)) (node (lf 14027415693) (lf 1004406082002976804) (lf 14027415693) (lf 14027415693)) (node (lf 16175194319) (lf 74773770403848) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187977) (lf 3342681) (lf 1187977) (lf 1187977)) (node (lf 11208532105) (lf 138550948364346) (lf 11208532105) (lf 11208532105)) (node (lf 14698602707) (lf 990896932791222314) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 765693303735009300) (lf 8121147447) (lf 8121147447))) (node (node (lf 79724190736521) (lf 3506559) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 12818571352) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 105015709335608) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 1062939679261229092) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31337759285257) (lf 117657945423896) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 122604942295052) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 1098989367538212938) (lf 7986815079) (lf 7986815079)) (node (lf 17248821441) (lf 828760191729549360) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 8707755018878469062716) (lf 2483200005)) (node (lf 1564815) (lf 119859653066816) (lf 1564815) (lf 1564815)) (node (lf 61028197556295) (lf 122606553071652) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722499121) (lf 8707800026287440527368) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476885643) (lf 3162467) (lf 11476885643) (lf 11476885643)) (node (lf 102266259726474) (lf 138553498501216) (lf 102266259726474) (lf 102266259726474)) (node (lf 1761367) (lf 111063492804656) (lf 1761367) (lf 1761367)) (node (lf 66528440295513) (lf 828743701202665492) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570256915) (lf 117657408552976) (lf 5570256915) (lf 5570256915)) (node (lf 12953526455) (lf 801715506838388744) (lf 12953526455) (lf 12953526455)) (node (lf 778327) (lf 108858027065412) (lf 778327) (lf 778327)) (node (lf 139104127525053) (lf 8707809048879858073636) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 828746454143238280) (lf 8855401009271242670104) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1153027620231119008) (lf 1062954524816015372) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1621361843598311524) (lf 122609640079442) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326217) (lf 103358656905264) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 114355115524164) (lf 2617434119)) (node (lf 12953329821) (lf 138553095848026) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092566125265038) (lf 1004400584578973734) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679251) (lf 6936723446222775697420) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246853) (lf 3342701) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260774) (lf 8855446067257749012544) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1549291054346977304) (lf 129757338239024) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 136905708437688) (lf 8707610890496253411364) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1243008891726479364) (lf 8043708236831480463376) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 67623924949019) (lf 74773166751752) (lf 67623924949019) (lf 67623924949019)) (node (lf 1153045214564843680) (lf 122610311200836) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105567) (lf 828753596807315494) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 102265050841116) (lf 12550627467) (lf 12550627467)) (node (lf 15503843527) (lf 1004403881905946644) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 134153237332056) (lf 16040943819) (lf 16040943819)) (node (lf 3473689) (lf 1098992666072973360) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9739988966106397196292) (lf 3178833) (lf 1098992666073170000) (lf 9739988966106397196292)) (node (lf 15302172804) (lf 9297996778346138517550) (lf 15302172804) (lf 15302172804)) (node (lf 1843409) (lf 1098983323579875366) (lf 1843409) (lf 1843409)) (node (lf 68727597867123) (lf 8707754992490189996044) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 3424633) (lf 11745222791) (lf 11745222791)) (node (lf 1378164162030886930) (lf 8855419057754612645974) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 9224371956933029675162) (lf 122607492726834) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 7674647265562168016932) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893331) (lf 1245208) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311901) (lf 738667311078342668) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 122608834773062) (lf 7315726437) (lf 7315726437)) (node (lf 8658067521) (lf 1062940778773151782) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386186389) (lf 8265123215508996046876) (lf 103914386186389) (lf 103914386186389)) (node (lf 1486246157188972619) (lf 122605479460884) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16175177963) (lf 666607514862911496) (lf 16175177963) (lf 16175177963)) (node (lf 3260709) (lf 9003074055346641010738) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 1098979471933505592) (lf 1138823)) (node (lf 1319067) (lf 2031736) (lf 1319067) (lf 1319067)) (node (lf 15906611409) (lf 891817740586237988) (lf 15906611409) (lf 15906611409)) (node (lf 16040911055) (lf 828737104132898824) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 3490139) (lf 2885787659) (lf 2885787659)) (node (lf 12349391012) (lf 138551351017536) (lf 12349391012) (lf 12349391012)) (node (lf 14698569875) (lf 1062954526829281322) (lf 14698569875) (lf 14698569875)) (node (lf 16712130803) (lf 81368424251412) (lf 16712130803) (lf 16712130803))) (node (node (lf 114909770817677) (lf 7084234350616960499728) (lf 114909770817677) (lf 114909770817677)) (node (lf 100617327796375) (lf 860264503768612872) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843421) (lf 1099000916973879352) (lf 1843421) (lf 1843421)) (node (lf 114852565098911132447113276) (lf 8707755005684329529380) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 84628054252200188107210772) (lf 136349643374616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564847) (lf 1004413776973873164) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 114355585351760) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 990889780730806320) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 990895278289256508) (lf 10000343173)) (node (lf 2214830105) (lf 138551351017536) (lf 2214830105) (lf 2214830105)) (node (lf 100949364644900102929432590) (lf 122606553202724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184944) (lf 9003001974662858768392) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 15944059559947) (lf 3309923) (lf 15944059559947) (lf 15944059559947)) (node (lf 1053944579064422538) (lf 9150566945342316298294) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 135804116164807) (lf 12818513968) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 846758100785922068) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 138548129792016) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 860290892048072712) (lf 16711622839) (lf 16711622839)) (node (lf 1827031) (lf 122609103093828) (lf 1827031) (lf 1827031)) (node (lf 9445872513899808129212) (lf 990882084955062308) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1946378259) (lf 8855446045267516456984) (lf 1946378259) (lf 1946378259)) (node (lf 178127595151364) (lf 1099000914021089292) (lf 178127595151364) (lf 178127595151364)) (node (lf 7449976939) (lf 1062972121699680338) (lf 7449976939) (lf 7449976939)) (node (lf 3293453) (lf 1098981670956531760) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 120952453791812) (lf 10134560903)) (node (lf 15100813465) (lf 136355548954736) (lf 15100813465) (lf 15100813465)) (node (lf 62127843434513) (lf 122606687125542) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255332403) (lf 828739301008605196) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973575) (lf 3441009) (lf 1140973575) (lf 1140973575)) (node (lf 35737416622097) (lf 8265105228598277226574) (lf 35737416622097) (lf 35737416622097)) (node (lf 67626206978131) (lf 134155384815664) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615731) (lf 8707628904894762926116) (lf 8389615731) (lf 8389615731))) (node (node (lf 86321931657349) (lf 8043744265628499492880) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399648923) (lf 105012488110088) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 129755190755396) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 7674692302657953431590) (lf 2056415) (lf 2056415))) (node (node (lf 15944730714125) (lf 119857237147676) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575865442438) (lf 122605479165972) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15772246187) (lf 1062972122370768988) (lf 15772246187) (lf 15772246187)) (node (lf 3473693) (lf 134148203937840) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1188963496839159812) (lf 3162451) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 56628540137479) (lf 8265105211006091182126) (lf 56628540137479) (lf 56628540137479)) (node (lf 15101206673) (lf 1004400584847409194) (lf 15101206673) (lf 15101206673)) (node (lf 1675407238955417700) (lf 1062926485121859596) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 133603213598867) (lf 9298167937122211463254) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 105015709040696) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 828752498369429540) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 117657945423896) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021021) (lf 860280996711710732) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 1062958370959122502) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 93463052156970) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914654638221) (lf 9298275991627431346204) (lf 103914654638221) (lf 103914654638221)) (node (lf 12175328519692063694858) (lf 860278799299035172) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16980517101) (lf 6936714436824497684488) (lf 16980517101) (lf 16980517101)) (node (lf 3211559) (lf 9002857885863061717048) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1089541) (lf 3326259) (lf 1098979471933636664) (lf 1089541)) (node (lf 1826977) (lf 117659958689846) (lf 1826977) (lf 1826977)) (node (lf 129757137731786) (lf 1004413778584485924) (lf 129757137731786) (lf 129757137731786)) (node (lf 1974385) (lf 8117414143935113560072) (lf 1974385) (lf 1974385))) (node (node (lf 5033385995) (lf 3318163) (lf 5033385995) (lf 5033385995)) (node (lf 1400875) (lf 131955220676686) (lf 1400875) (lf 1400875)) (node (lf 14832787605) (lf 122607492284464) (lf 14832787605) (lf 14832787605)) (node (lf 16577880279) (lf 81370840170516) (lf 16577880279) (lf 16577880279))) (node (node (lf 936836693155233932) (lf 8264843985735028801552) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651925142) (lf 1004384089891045384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 105015977639996) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 8707773020082839044132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 101715094462601) (lf 8265006119719660945432) (lf 101715094462601) (lf 101715094462601)) (node (lf 96718788228421268288176160) (lf 105012756414476) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16577781927) (lf 1004423677142073424) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 101159633616944) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 1062952873401057340) (lf 11074183301)) (node (lf 2214797329) (lf 131955220676686) (lf 2214797329) (lf 2214797329)) (node (lf 131405666967751) (lf 1098983323445657636) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419347153) (lf 6789068428839538032652) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1206973497100812292) (lf 3228009) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 61026184060967) (lf 9298239979323086733370) (lf 61026184060967) (lf 61026184060967)) (node (lf 1108007568553951382) (lf 120952655151152) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 9002947938064399990804) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013756563) (lf 100065222246416) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184537) (lf 122604673859592) (lf 136902151184537) (lf 136902151184537)) (node (lf 106389051217826615441096736) (lf 115461539381316) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1056863) (lf 828753594659766310) (lf 1056863) (lf 1056863))) (node (node (lf 3959644179) (lf 1277980) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 747678908379611156) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449960523) (lf 120952655151192) (lf 7449960523) (lf 7449960523)) (node (lf 3522833) (lf 120952453627952) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 1062970465587003460) (lf 13355835527)) (node (lf 8265006124671490523280) (lf 102266258800686) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1513271052884099088) (lf 1004418176765280294) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662547) (lf 828739303156154380) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723143) (lf 3539313) (lf 5301723143) (lf 5301723143)) (node (lf 1369129474381430800) (lf 8265123242996786741326) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 67626072629275) (lf 122607492431922) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255332443) (lf 90164517273636) (lf 8255332443) (lf 8255332443))) (node (node (lf 702645114753925252) (lf 9150593946049359642640) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227824150620029098) (lf 1062924286098661384) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892581) (lf 134148203995204) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 9002857875967457067046) (lf 2023615) (lf 2023615))) (node (node (lf 33537319477261) (lf 9150449837458353291292) (lf 33537319477261) (lf 33537319477261)) (node (lf 13960265864) (lf 936830092729516052) (lf 13960265864) (lf 13960265864)) (node (lf 68727060930661) (lf 134148204068959) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408159) (lf 134148204068912) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10268778631) (lf 3359063) (lf 10268778631) (lf 10268778631)) (node (lf 12282355879) (lf 9150593962542034059310) (lf 12282355879) (lf 12282355879)) (node (lf 1728595) (lf 122606955561002) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 738671705970737172) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 18143082815497) (lf 3391869) (lf 18143082815497) (lf 18143082815497)) (node (lf 133053390676114) (lf 9298276025712291807322) (lf 133053390676114) (lf 133053390676114)) (node (lf 1567305453124927516) (lf 1004413779926663224) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727732019293) (lf 7453331372673524531236) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429905047) (lf 136349643374616) (lf 14429905047) (lf 14429905047)) (node (lf 1135012671898730652) (lf 801717705861644300) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852564517) (lf 936859779543466058) (lf 7852564517) (lf 7852564517)) (node (lf 17249050865) (lf 8707691958588081111082) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730829) (lf 123156980039726) (lf 121508719730829) (lf 121508719730829)) (node (lf 15772377291) (lf 105014366699556) (lf 15772377291) (lf 15772377291)) (node (lf 7584211051) (lf 738665112659066888) (lf 7584211051) (lf 7584211051)) (node (lf 3326247) (lf 891813887195267128) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90119) (lf 3326251) (lf 936849884542795832) (lf 90119)) (node (lf 8117414155484147122316) (lf 1523770) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1053962173398212746) (lf 860288694903832612) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 110620845065368920025317422) (lf 828737101985349640) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1122437) (lf 3211609) (lf 1122437) (lf 1122437)) (node (lf 100617059360903) (lf 131953610063926) (lf 100617059360903) (lf 100617059360903)) (node (lf 1522279351986053138) (lf 1004418177033715754) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 2023543) (lf 747678905225494548) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398537) (lf 3383707) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633258023) (lf 122606687084582) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 122607895248952) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366077) (lf 936838887815807012) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48929945346057) (lf 100065759117336) (lf 48929945346057) (lf 48929945346057)) (node (lf 532543) (lf 860290892316508172) (lf 532543) (lf 532543)) (node (lf 134156258156708) (lf 122609103339594) (lf 134156258156708) (lf 134156258156708)) (node (lf 17249018049) (lf 93465468239914) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 990895278289092668) (lf 1409392645)) (node (lf 1237135) (lf 136351925076026) (lf 1237135) (lf 1237135)) (node (lf 1695823) (lf 1004418176631062564) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 1062924286098440200) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 102816082649227) (lf 123159932829786) (lf 102816082649227) (lf 102816082649227)) (node (lf 16376283284) (lf 6375899184) (lf 16376283284) (lf 16376283284)) (node (lf 9150697582724241866934) (lf 7305739396888977145876) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 100065222246416) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 860280996443275272) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 1062972120223285308) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 8707800041680603316260) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6789122479188201341064) (lf 8265069170114444247064) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1153027620231151800) (lf 105012756545548) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282196226605860044900) (lf 1098992666073096272) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227913) (lf 101162049536048) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 111057654333508) (lf 4764803079)) (node (lf 6510092321) (lf 138552827412566) (lf 6510092321) (lf 6510092321)) (node (lf 8781650092566125297862) (lf 105014500917286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663525072) (lf 738667310608580620) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 10537246859) (lf 3195245) (lf 10537246859) (lf 10537246859)) (node (lf 131403384971407) (lf 8265105220901695832128) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426882073) (lf 129749620351024) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754200477940) (lf 7674593222366639472676) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 15944596496403) (lf 8265006115321614434320) (lf 15944596496403) (lf 15944596496403)) (node (lf 67624059232307) (lf 945830694914506760) (lf 67624059232307) (lf 67624059232307)) (node (lf 1013431976714698912) (lf 14965997636) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2105595) (lf 1062940778772693030) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 138548935098396) (lf 14698127515) (lf 14698127515)) (node (lf 1468229559387742214) (lf 801722103908155412) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16846266603) (lf 129755190755416) (lf 16846266603) (lf 16846266603)) (node (lf 3326229) (lf 114355115524144) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3457359) (lf 114356189331536) (lf 1122313)) (node (lf 160535408844804) (lf 7084369475098456277038) (lf 160535408844804) (lf 160535408844804)) (node (lf 14027448465) (lf 122606687420454) (lf 14027448465) (lf 14027448465)) (node (lf 16309182643) (lf 76972793823244) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 3342709) (lf 13892722831) (lf 13892722831)) (node (lf 63225878470707) (lf 9150593980134220103758) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410684874907) (lf 122607492595762) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 90166933192740) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 8264843990133075312664) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 666609717040283660) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 1004417079401119814) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 9002947947960004640806) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280084) (lf 8043744272225569259548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 58829979639883) (lf 122605479329812) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441399517284) (lf 630578719186059272) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178789) (lf 1098976173398458418) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 990893079266000952) (lf 1106053)) (node (lf 188431) (lf 1785946) (lf 188431) (lf 188431)) (node (lf 15906611403) (lf 105014366863396) (lf 15906611403) (lf 15906611403)) (node (lf 16175194287) (lf 1062924286098276360) (lf 16175194287) (lf 16175194287))) (node (node (lf 1253513) (lf 3359067) (lf 1253513) (lf 1253513)) (node (lf 12416508041) (lf 117660629778496) (lf 12416508041) (lf 12416508041)) (node (lf 16309215443) (lf 1004423674591936554) (lf 16309215443) (lf 16309215443)) (node (lf 7986896951) (lf 6789167512429386874900) (lf 7986896951) (lf 7986896951))) (node (node (lf 114908697059469) (lf 3539327) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957911) (lf 122610311200831) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353243) (lf 101162049855544) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419772) (lf 1098968476817063972) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48929945329673) (lf 119856968712216) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 891789698409218060) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 1099000918181838922) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 97861098684464) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 909830485801779260) (lf 4630683653)) (node (lf 1826959) (lf 123158187999296) (lf 1826959) (lf 1826959)) (node (lf 43435743043599) (lf 1004423674189283364) (lf 43435743043599) (lf 43435743043599)) (node (lf 70926084153393) (lf 9002947931467330224136) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 13624500363) (lf 3195235) (lf 13624500363) (lf 13624500363)) (node (lf 128655344124075) (lf 138554572243056) (lf 128655344124075) (lf 128655344124075)) (node (lf 48934106587207) (lf 122609103093808) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440295481) (lf 828743702276407316) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570453523) (lf 123154966773776) (lf 5570453523) (lf 5570453523)) (node (lf 106115288719513) (lf 1004400582565707784) (lf 106115288719513) (lf 106115288719513)) (node (lf 778319) (lf 122608834625604) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 990882084149723172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 828750302635278472) (lf 8265123213309972791320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 21744091205) (lf 1062972117002059788) (lf 21744091205) (lf 21744091205)) (node (lf 1621361844068098150) (lf 1004423677276291154) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3178765) (lf 990895278289027120) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3211591) (lf 114356189265988) (lf 4764917767)) (node (lf 15100813469) (lf 131956428636256) (lf 15100813469) (lf 15100813469)) (node (lf 1712209) (lf 1004403883113906214) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 747674510937079820) (lf 7852679219) (lf 7852679219))) (node (node (lf 702640716170477700) (lf 3211631) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 9150593972437638709312) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549304248486510616) (lf 134148203733040) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 140754200477880) (lf 9002758795676143108132) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 86321931657363) (lf 8265069165716397735952) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 122604674023432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 12818645060) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 8707691956389057855526) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 105563585773596) (lf 14698111115) (lf 14698111115)) (node (lf 13893165191) (lf 1004406080929234964) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 134155384815704) (lf 16040943787) (lf 16040943787)) (node (lf 3490073) (lf 1062964968028782640) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188959098322862084) (lf 3211601) (lf 1099008059235991640) (lf 1188959098322862084)) (node (lf 1368103) (lf 7896071250339426730030) (lf 1368103) (lf 1368103)) (node (lf 1974481) (lf 1099000915765919782) (lf 1974481) (lf 1974481)) (node (lf 68727597867109) (lf 936825695286984716) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892706439) (lf 3449251) (lf 13892706439) (lf 13892706439)) (node (lf 102816619585683) (lf 9150566962934502342742) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 1098976173398679602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 801730900605157412) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893319) (lf 100065759117336) (lf 10268893319) (lf 10268893319)) (node (lf 1423205656064114716) (lf 1004392886252634124) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7852597349) (lf 1004423676470984774) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 9003074048749571244070) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186381) (lf 9150566931048665137180) (lf 103914386186381) (lf 103914386186381)) (node (lf 1486237360290619402) (lf 1062972117538930708) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16980484331) (lf 6789068426640514777096) (lf 16980484331) (lf 16980484331)) (node (lf 3309861) (lf 846777890921480248) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 990893080071340088) (lf 1204359)) (node (lf 1319063) (lf 2064508) (lf 1319063) (lf 1319063)) (node (lf 14832771213) (lf 891802892548751396) (lf 14832771213) (lf 14832771213)) (node (lf 16040911023) (lf 846751501300236296) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 3539291) (lf 5033271307) (lf 5033271307)) (node (lf 11141415048) (lf 117661569302606) (lf 11141415048) (lf 11141415048)) (node (lf 120410953375891) (lf 1062972119015325738) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 936830091722620948) (lf 16712130791) (lf 16712130791))) (node (node (lf 720655664502898824) (lf 8264825971336519286800) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 630578720997998600) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980386013) (lf 105015977476156) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792886373586534460) (lf 7674755351953225105444) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252200188107210760) (lf 138548666662936) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1581121) (lf 936825694683004940) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 122609505861712) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 97863514603568) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 103361073053756) (lf 11074084997)) (node (lf 2214830097) (lf 117661569302606) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300615) (lf 1062954526426628132) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279995991998988336) (lf 1062924286098735112) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 15944059559941) (lf 3342691) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 9150666024534118629430) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 6376063024) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528305946681) (lf 1062930883168206868) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161191059) (lf 7895990169053459496976) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297241) (lf 1004406080123928584) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827023) (lf 114362027737156) (lf 1827023) (lf 1827023)) (node (lf 9335178535360133824700) (lf 8707854084876131860516) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1946378251) (lf 9150593950447406153752) (lf 1946378251) (lf 1946378251)) (node (lf 178127595151364) (lf 860277698713649172) (lf 178127595151364) (lf 178127595151364)) (node (lf 8255283307) (lf 1098993765584724050) (lf 8255283307) (lf 8255283307)) (node (lf 3326221) (lf 111055641018416) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 6980042820) (lf 11208302727)) (node (lf 12953329809) (lf 138554572243056) (lf 12953329809) (lf 12953329809)) (node (lf 62128917192721) (lf 1004411579695415334) (lf 62128917192721) (lf 62128917192721)) (node (lf 7718199347) (lf 76970377740300) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 3457393) (lf 3154255887) (lf 3154255887)) (node (lf 62126769446959) (lf 8855401038958056620110) (lf 62126769446959) (lf 62126769446959)) (node (lf 67626206978075) (lf 1004403883919212594) (lf 67626206978075) (lf 67626206978075)) (node (lf 8389615723) (lf 801730896981262372) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537345173) (lf 8265105194513416765456) (lf 10537345173) (lf 10537345173)) (node (lf 138001394393267) (lf 74773770788872) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 129749620613188) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 8117414160427787976742) (lf 2056383) (lf 2056383))) (node (node (lf 33537051025429) (lf 123155772080156) (lf 33537051025429) (lf 33537051025429)) (node (lf 14027382921) (lf 891794096455729172) (lf 14027382921) (lf 14027382921)) (node (lf 9224444023324234301610) (lf 1099000919389798492) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490077) (lf 120953259130928) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9731907719) (lf 3195219) (lf 9731907719) (lf 9731907719)) (node (lf 1324114369164197927) (lf 8855401021365870575662) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 16174948497) (lf 860290894329774122) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028083) (lf 1062926485121990668) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (node (lf 102266796662930) (lf 9150666042126304673878) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332555816989) (lf 122607895085112) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 8707691955289546227748) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 119856968712216) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472861) (lf 1004396184787566604) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 1062972120894373958) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 1062942977795948586) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914386137229) (lf 1425454) (lf 103914386137229) (lf 103914386137229)) (node (lf 14698537163) (lf 1004393987374891044) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 7674584199774221926408) (lf 16980484325) (lf 16980484325)) (node (lf 3227943) (lf 101160975892536) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 872488965) (lf 3359031) (lf 9003074058645175894072) (lf 872488965)) (node (lf 1269911) (lf 123157516910646) (lf 1269911) (lf 1269911)) (node (lf 120960239353996) (lf 936853736860024868) (lf 120960239353996) (lf 120960239353996)) (node (lf 62129856946281) (lf 846751503716155400) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 3375457) (lf 5033517067) (lf 5033517067)) (node (lf 1342130966965370923) (lf 138552290541646) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16443400341) (lf 105015708942384) (lf 16443400341) (lf 16443400341)) (node (lf 16577880247) (lf 1062930883168043028) (lf 16577880247) (lf 16577880247))) (node (node (lf 936836693155233928) (lf 9150287701274697891856) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653869361651826838) (lf 860277697908342792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2072797) (lf 122608163684412) (lf 2072797) (lf 2072797)) (node (lf 139105067180221) (lf 7748569349845961801764) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88520954912905) (lf 8855301930079440338968) (lf 88520954912905) (lf 88520954912905)) (node (lf 96718788228421268019740704) (lf 76972190007308) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15503777959) (lf 114356189388880) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 909828284765110320) (lf 3326211) (lf 3326211)))) (node (node (node (lf 738671712145571973) (lf 3547567) (lf 1098981670956892220) (lf 738671712145571973)) (node (lf 4362346521) (lf 136353267253326) (lf 4362346521) (lf 4362346521)) (node (lf 131405666967695) (lf 1098968476817285156) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011731837136) (lf 9002677717688710758412) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1206980094371930122) (lf 3260777) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 61026049777679) (lf 7896134310629814681664) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553853078) (lf 122610311200816) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950812216) (lf 1062930883168501780) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161240211) (lf 123154966773776) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 891817738707189768) (lf 16711622809) (lf 16711622809)) (node (lf 106390194929471084095537184) (lf 115455096930372) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007711) (lf 91264028901414) (lf 1007711) (lf 1007711))) (node (node (lf 6107389979) (lf 113260167282716) (lf 6107389979) (lf 6107389979)) (node (lf 56630687883271) (lf 1004393986301149204) (lf 56630687883271) (lf 56630687883271)) (node (lf 8255266891) (lf 122610311200856) (lf 8255266891) (lf 8255266891)) (node (lf 3178773) (lf 6979878960) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3260747) (lf 1098999263142838340) (lf 11208417415)) (node (lf 1351717) (lf 105564793733166) (lf 1351717) (lf 1351717)) (node (lf 12396716473473078771728) (lf 122606687289382) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16443662515) (lf 8707691942095406694412) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 3178869) (lf 5301985295) (lf 5301985295)) (node (lf 1369155863667154990) (lf 8855419053356566134862) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 104576584825608357357961242) (lf 1004411580500721714) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 891802890870849572) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237015) (lf 9150666003643397701648) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 1098983321566609416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 134155384815684) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 91266444984358) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 7896134290838605381660) (lf 33537050976269) (lf 33537050976269)) (node (lf 1622152) (lf 1004417076045676564) (lf 1622152) (lf 1622152)) (node (lf 13429788193594314408036) (lf 134155384815720) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440927) (lf 1099008059235991600) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122439) (lf 3424599) (lf 1122439) (lf 1122439)) (node (lf 11745419399) (lf 9150666020136072118318) (lf 11745419399) (lf 11745419399)) (node (lf 63228026216531) (lf 891806191083634730) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980582645) (lf 6789140490831622602772) (lf 16980582645) (lf 16980582645))) (node (node (lf 26939175837705) (lf 3416479) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089973376620322962) (lf 9150666047623862812768) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1567320846287716380) (lf 936849883938816056) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 70926889558125) (lf 7674692301558441803812) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 7896026202252887867526) (lf 138548666662936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1135012671898730652) (lf 1004400582834143244) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6778560549) (lf 111063492919370) (lf 6778560549) (lf 6778560549)) (node (lf 17249050849) (lf 8117414162626811232298) (lf 17249050849) (lf 17249050849))) (node (node (lf 6936696433977169445004) (lf 131953073193006) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14698504331) (lf 122606552743972) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 8707601867903835865096) (lf 7584211047) (lf 7584211047)) (node (lf 3162411) (lf 909828285704781880) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p29118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x443c7d146d1882e0f8a366c6d10e921b323c8c0251fed17863be872e89a313447fb44ffa2021faa268c7ff00ee385487e90150ad6157c87f88411086211442487910f261e543ce884d117623243f78f7b201e134420390f9200a13fc2c190130e0a189c2f044ff8ad64452268cf7b21fa01dc87f88450f2a22647fe8ead21461344807901520261c1427f81e11cba10341f14ffd89a23dec80790fd202a1ffc87f88450f2a226442187930f4a21043c888752146161c7fe8123221a04dc244900ca14701dc20583e29ffb01dc70a90fd202a160c01e901300361c1402084ff00e2074c0c0815c9fc321f448387c89ef743fc421879310de142c3ff80771c2a157c203840f081210442139013200a3974080862708b91ffe2b58ff7075e01dc70a80a71cba007c2b588490f3a1fbc3ff90130b0644523ffc8450f2a1ecc4208791115a1ffc03b8e15014e397400f80af1ef6024400c90fd202a16ec85190eb1fc1043638285e680ef3fdc03b856b075e21043c887ff1ffa3974052810d1ef5445e85f8840a22b0994779410da1fa4054086864f1fc2156403b80910032428e2b091149ffb43f480a810d0c9e3f842ac855700ee024400c856b0ac23ff41d7858710821e443ff90a31ef6445615190e986860bf2851c02b21d1043608690131ffb15ac7fb83af10921e743f785831de6428c132410d80ee15ac7fb83af108221143c88795115a04344648fff015e3dec2dd855b0bc6163c3138ffd07ae4012086c10d0b7215ac45683d71ffa163c2ad410da00a15ac31391151de63fdc08683aea22b176487e825f0b0d444e2ad9111918a23dc456510f8c52178a03bc0771fed4436326864f201a05047f0510b8e0a19d2881c02904d143962dc85e280ef01dc77980310ad6431e1db87f390921e74088c7ef04cd01de03b8e5d02221fca7a6c5bb0bc51fce7fb802b0ad60edc086c10d108504462c190e5202501de2c1901300ee3fbc8728583202643f480a87070bca15ac08688c680f318a42d540779a0e341401b8077003601e47568ff70b06404c87e90150ad643847d188430c5204363c988bb051a16ac2c88f4c80f304440fb8131021a033a03bc00f002e01e485190130fe63fbc7fb802b005e397475681f700ee033a851c58322051fce2b590fd202a010402b8f4d00b23ff42c7801700f2431c7bd85bb0e0e1fcc3c890a28fe716ec00185610fe61ffc40b827b0546429c180834305fe3f82863c079218e440e77980311fed431e03c805500a6003c87e90150abe341468385831fee404c015802f1cba3ab415882b7218e033c0f581f10461431e07a90c71f4501e603c8f7b00ae3d347fb80591ffa163c020856b076621043c887f30abe0ac415b8278a1d315ac1d988410f2222b42c190130ab6442432787071fc243a47f750fba136231203cd1031fee43ec7798583202616ec87e90150ad601e47f7870722130ecc2f39107908a440647488c880f3440c02b8f4d1fee43ec7798583202616ec2b580791cba02541d988410f221ffc88082a080f30154029800f1a0a341c088823103de01e4067411183ea0444067510583de08c2881d0f31fed440615c8fa2a1ff15ac1da50fd8ad616147798ff7006243c42c28ef31fee00c487dc56b04c943e621384371ffa43de2c7804707891e663cc88e30ce943d615187ff0f2221041db50f38ad643c63f790ef8f3a21241db50eb8bb215ac335864f0b0e156c2c890eb1e9943b6352817d063943ae1468e151f4603fc05e50e98ac20d4c17e485990b223dc42050e79c2a03fc7d150e58c523e8a871c02b0afe09920cfc19f033208c2870c57b21bf00bc1db46658cca1bcc17e50dd8252053286dc57d04d14366352817d0979435e11d82130a7e1f6c483889ea1ab05343f687c391a21f0a3eec213112223fc3ee50d382ce1a2c0cb86c10f9e22a447950d18432085c1688759063d433e1c581650d1a0c2c360881f120e23aa866c0a5019d17a6298854c8bcb17a42a885e4a197191c0d0815c8c8f04c4118819b02b9190e321874b0c8d43262dc85e69eb73fcc1458f5aa18f18a42b6870705c2203c40887930f2a231c45e85e18bc215542d54133800a430a098c133026208c239cc81711ee237a225c61908950b3e1ca82ce8e6f1cdc3a38738a18b000c85250c38c9e0baa3fec53708951e863d087fc90ab227442a50a1a1421ffa469c90711a5430647b8858a17f1e4442650bd800242ee2c88278a14f001485350b9909a23dc45c50b791ee1ffa85ac84f10b542ce00190b18b760a82857c7070bcd3e162dd85b91f0921ee3cc887aa15b0004855c58f078942a63c988ba8ce316b42ab8670a14f0d1432782ec90371e6440d484f8f26213a852c5b907e11fd63fa88f91031428e46285e6a14323dc462509f91f21fd284ec58320c10b2e1ca82ca90c31e74430509b91ee1fca84cc8e91005425e2c885aca12b2294849c8d90f71032612580c9040142460bb817b003505e60bc81750035423e0b7816d00350eae1c783aaa11b14cc23283f70895422e413890711f50e761c3839c810304d417d407780ee020400d508988c20f52843c6310c5a406a842c1352107197c17d5081842e087c102507f84320884102507d8aca0bc4144507b8e9e1d3483cc05b00be08c249dc2d705b624ea83bc33302e206b283ac2470735) (ReplayFast.packedGroup 6 0x205a474c52b2019236610d90d0915300bc3ce489d8d2e1b1a426c77b10990e7e1c3839e85830e3416045418a521502185c38b06150b0e1c682c2912b0e1c83a439b870e0e6a41fc02f0761138629584e0886714bc21947df907e1f7a41ec83f107920be41f882e904b20fc412480b907e202a3dec83f0f79084e45482128faf22a43eb4869915221a2419c8a911291eee45487ba8f9f22a43e7400d9066003240ac83310291fc641987f08f6f20cc3db47ad90661eb240ec83310391e6e44e879a90e7227443947b5913a1ed246bc8d911ad219e46c886690ff23bc43f48e391fe23f2448c8ff112120a647f88289167241c459479f920e1e7a447c907111d21f6483887c90cb241c4324827920e209a40fc907103d234646888e29137234444d488b91a2222a418c8d110612266474889890e323a4438485d91d22172408c8e910211ece47487b28c0f23e4303488791f2221a437c8f910dd203e47c880e915b23dc456478f91ee1e3a43ac8f710e91d164858744919f243c3a248b792121d1245ac90d0e8922ce48287448c0f233c303455b9166156a457c8af0ab522b6456855a8fcb22dc2ad47e3916a156a109c7e304251f863f082128fbf1f9410947db8fbe084a3cfc7db042500363cf800c8f371e6c00647978f2e00323c7c78f00190d3e1c4834e86a30e241a844df8a56137a258c52d096112ce29684b2886314bc21844358a5e10d229fc5290a7d14f6294853ca2fb091c8be5175872245d22a6c5310a99457e1c7915e875b096c1d651378a6a44da8b0c39122c1448612291209d5b1de475651338b8644ca88cc667223146962bc910291930e244644fff8a663ffa166c39505990b4e1ca82d289d314cc27444498a6e1122223c537088d113629b844c86370e4c18d431f87260c7a190c39306410d8e1c8836286bb0e441ae44c18a6a130225fc535097d12f629a84bc86330e4c18c431d87260c7225cc535097112ee29a84ba874f0e3c1d343a9871e0ea21d2c38f074915262988548a11b183484644f18a6613c2276c53309d913ae29984ea89df14cc27745478a62151a2a2c5310a89152e298854aa24b093489250d98a6a4362876c39321d9459e298851522cd468e3078644a34306548cfc8a30f9723bc3e5519d82ae06a28cdc47102350ed61da814ca33304a48b5519791be19ca440c8a9110120864778820a32b016c11851938c1e19028c8c251023d463e33983b7231b2124472518b824e45aa8c4c24d0755461e3e288e4a30b17ac2f885688f27015c3c951838ec60b24118518180c6167c1ea517f81da03a400d517d8a521de429f517b8a2e15228bcc17322d145de0dc81e68fb320fc3ec51758dd20d722a1c5290a8545ce30586090ad145c60e0801aa2df228c476c8ef11d945b63a487510e5d45ae017814b076b1ee41da4a27944e27128b4c5350d420f4425f4a2794660d9c513435f87220d7a8b3c2550a91201e4198806a2cb069c124821f0405458e2ce85990ec5069e12481a694e70b6453951618dd20d7a3d2c5bb0f4922ee3be88baa2bf1e041d4515d8b1e011c2d6807122b723043d5c89d0f55234e12881ae9013234c404515981ae0b0a1b0c39106c1455e1c886e906c145560e28204a2a7175405782b285a30e541685151871e09341d2514f8b0a09b28a6c5710b59452e16691498c2e184c2b45147895e133a8a2c0950545153623c87890a99450e1f183df087a0f528a0c3e321120f7a1d6c78d075944fe2b883b495270a2c18e8288951342dc3d749959d26381c0c78fa2930f261c4c4c98915060cac5444989864a0ca45494987932a261c1938988a27b00f40ae513b8ea21d1c36751398ed21c4289bc173097944d601583b2a267027c15151318cba129287ac5770b76025401590f490932274424512f842a087c0d7512d8b0a1a123e2c89d0f8944ae01d826c916316043948684900707843e3d0e10f3a1ee642586d390661f1a347c7810e6905a622b82450eea14a4301838d01ae0d0c44f88a5120e23643ed8809120a1ee446b91270586042408586370c720a742c88045012a007c2dd856d05462014401889d11d21e6c45887f7001a156c13d81690d1e084c3a281b30da60d82894c78d04b60eaa893c603071a0b6406b82c0a24b0ddc3c083aaa2471db41cd51218a521dd422b8540876715dc1d950af8aea42ba88fc5370a6a0f5288dc78d223544760c7814a902f027c150412191ee205a08dc1210432046a88dc53104b615320d8c0e7023106b60d68217036144660a0849886130e2c184406d804a0ecc036911589a2210a756c3871d59444601283b2a21b241c40450ff91421f4e47f87d2a1fb094c87cc173035d43ce26490ce8dc71b943718568a1d7095c072811ea147173430d5015871e1e1c19883aca01f0e3c1d6500d83761382225c53701e2112a7ffc6eb092613b27fec529048e3ab42a08f7b9076229e45488a69d5b091c1cf432f82e2094c19781ae91931b840df834e917718243b1484d8cfe1cca3ffc66702820bea104c0e504ae045a103c207042a08223d2c55b2222179a3cec1270299099e2b982668f2b165402883c68f231fa4268c8f90f4901de80880771c2a134477987910ad6099c03b8e151fee1e44879479380c60f7a268c0771c2a3fdc3c884d11ffe15ac2c19013076621143ca88c90b72)) (q (ReplayFast.packedGroup 6 0x1b6c459530f8f16481a986c7830c814c2e36d8712a61300b413053078cf61a0c8a4530584321ff2981c0df24854c0643d855aa5ff05cc0d452fd8e921d6432052af848a03649578542a5f7094c1d252f9804615f497bc0710f2209a297ac045004a01c488a83b0a5e7074437984eca5e31dec33f86caa36b1dac8da40e181c2038c00d434f83721b6c1a7529d84b64a72977c6a306414bb63b584f50a8141ee3a5907b05a14bae349816b06154b9619d92e4a5d30dac51252e782ce1a2c25852e58f0e403a8fec36b23f920962a192e1104a22aa971c08d25a543fe11d81bb09ee43fc29f413f865204fa970c32902ca1a3418552dfa5be406c35b9072a5bf1acc35d901ea33f09048cf496989ea25a28dbc6d9236d4b761208196a5b71a2c35f52d982ca059c50e413f82ca4b5209dc13f027608c296bc20522aa070c15952d58ee20904264919ea5a711c487552d18722071411852cf838a0d82926c3fd09dd46763a3864495d309240b6919c92bb41f4926495392a62bfc4af845315d1254e4a9845708aa2b9a4a9c95d08a2254a8f0c1c301d64782953c16b254d4b3606383fb083d4b2e0f98130a59302949625271a4e20eda963c08d023d4b162e582b0a2af0dd48ab51d5848e4752961c1c522c147fe95281d123fe0d82960c0d9046e114c91992bfa12a042295ec15102b2006a3f0c7e102114aee01980cea573123425e51a78a5213140b391a70a854ade2c08684a56b011413d40f18c3203c2959c5d305654ac616c86368ccb1d44332831c863305d418c52af88664ab643388a4838307040a98200a55704d417b52a982fa12fa8dac53f236a1c428dbc76b236d442e13f82d089d745fc168416f89d612343a884ec81e303c4168416d8a42087c0b7816d23c6485c88552a78d260c22275c48d09d612f41ff9090a54311b495052a587fe073c27751a9a35206bc0d68159211d46a603d8083211e46a400d52a3802e0572950c5150a8d4a6e1fb929aa53f1f5c0f3529d8f1a152a94dc7470e9613bc94cc2210ff92ae636d86d915711f5608587d503cd4a5e196900f0e921d2c9424903920607a294ac60304de23da8fec1b90db647f40f4529385b22802948c50b09dd4a3e1f280b308414a3601c80cea51708842775289a29a4a1e85488aea50709f416682cb0eb24a0a942c27d05a24a0e113831ea50306f41a751c181e2470293fc3b724fb02f493dc7b7109549e68e583b6a4ef212c1db527585460114939c79b100949c62d6926fa152210a936c8f724d7019c92741b1819606c2934c03500aa006a933c7cb10720e7a932c47d094d498e1fb85470a8a08543a384eea3ff0ac415685d523fd498601b925f8b0609b292ec87f1145496e1ce81e924b31f5c41d52578efa191292ac87d113e150a929c28705de006a3cbc16302c20bac40d8796a45f06e491752518382070c00d524f84de0a62917c36b245d493618a82fa8fc3424c3f05157838a455a925c1c102a6080a924c7490ea21cd2923c7b71199491634e8762a48718142195241849a455291fc03d229d48f601e826ca47716b485487e8a47320ec91bc8a70a851ef606b86030f7948d61b6876d073948ce27d876b0a8105a616c8168a46306e4917c6db06a148b62e582aea3f7032c8fd522b8f161912914c8e3106d489e0aa814f0035423684683f701de03ac27584950035489643488b48a3b1dfc236851ca4471e342a452218a36487e1278546a43b11c48fd51c7a38e18da90dc48d226d477e23091dea33f150c8cf8196a43345fc1675217819a056c100521580ce09bc14b45198efe14642a251e58a321dfc8f252138afe484601890c6a41f05e418f520d81be10d2905c77f0a3211b42a252098de613c2903c2530672403a902c08d21d5480e0448251022d473e22b82db239d48060b8831c8d23048445682eb0d2217fc45951cd8c024732376c46d22350bd637681c905ea0d8a8ffc1d109dd47f638989038fb2240a8fdc08d023547e629084a2a3ef0bbc18c51f5844e06a28f9c171063d47c61588362a36f46dc2a0451d849e14742a551ef838e13ba8f6c5d9084947ae0dd84f909c31b6427051e9a34a479e27f85e6a3cb096c2a451e38492055c10051e187f602c28efc3f7089547761fb91db83a21bcc27751d98eee0e728ebc0e5059d47563bc839ca3a702cc1f28422a3a317dc341872ea1ff43fc0f451cf8ef20e747bd8540a39b036421948dd907a23728e5c78f1081472612c84750a95471e8e18542a38b1f3c41d51c3914e236a8e0c619059d46fe0a586d30fc946f643284348fab424c3ea51bb90f6211a8cbc875232d46e611381aea36f1c4c8dac8e3114146ce89091b1a12a042a8d7c46f0c850eb61c783aca35b0edc8d5c8490fc546a60a881aaa34f1e7c44f5183849a403a02ac05300aa08c28bdc79b0fc54566129900ea297084c45a47bd821218dc3de88dca24715ec8c7511d84924672885c0c7003543ce1e584bea1af036408550d39dba15ec77550d191ae18da867c82f115541d60a0866705f905a61c88168a01b0e548c14ffd8a52435a338c56f0ce1243e1ca914a921b131c869490b80424472484c329219d241e2ba910a821b15d40864905870e3ff247fc32921e523f6298917a91f3009489f48bb8dca22ea47bc38d22b123be1c39122900700bc40148178b86) (ReplayFast.packedGroup 6 0xdea9cecc5316ea09841ca838f170e2de415c839914bd34de58f8d370af615d4607937397124d146aa4d37963e0e441c98d370aee4cfc61e8bb1268a378258fc2e5163e15fc2be9372963f484458f5397876e4e4e88385e2a5ef011497b5375876e46ec243536d909243829abc045271d43c61c88393267d2c7e58f8d4e9a6f0b949b94d3187220e4c9554d2b808a01c2603c6b50ce52d564258b3f8fe2099a58fd337171209842c8839107260e5417b92ab05f200645e886490ace00b415a826718f21f9c45685bb0b8635542098d30939f31e415c8ca4821b16ec0864261939e4dd41304263812e134c1f9426184c62c7c1308573167e431c66c4b3f84c62c7c0188cd889ff13fc2f14b39818213e486448838b1e43c2131cd3704c62c7c1308573139e4d5c1c28b3900ce09943f387ef0fd242fc3d5884921522d545848d2b1712301c2c78b5f27260f1c03785ad047a059c3c780f7025604bc3ef888325cd2ce61318b1f04c215cc1328263163e09842b987ef10920edc3f490a9139e098459f8b1f0ae62ce41478cf51a86431635d85ac9a6f098c58f82610ae6273c9ab90c51a56163c65282650fd61fa488090a926da106469b90f18c6216aa862c263163e09842b98265163e09842b990f084c72c7c1308573272e431442b87f104c543164e78261163e008c59f8029006200049ab8d2b1712104c20c8d31218a34da9cbc261163e00c42b98263194a2c7c01887eb22024db658f82610ae635549b6910ea18b10a41e24b318322052a130c261163e00c46a74261963e09843f7884916622c7c12f9380982b025c1f84b55963e008c1db4b31876e353a58fc9cf273e2c7c9ce8b1f27424e5c60a802516aa273c1458b30982b4e844e793571a9e305420683dc982b273c9ab8d311a5630542dc858f272e2c7c00e90c51a6e105c6a48ca50ada18a42d588bd2202177c382914f1ab5431621490c5216a42b29cbd3a1163e4e5c60753a1939e4e7e1468c0f139e0a345fe8c15186218a42b68393072a015c1448589270716ac60fc8c1183721241d74c15963e273c9ab93831862305461b858f273e303c20984190ae2306c60f842917fa42b431890bf117216aa9cfcb1f27062dac0158c0ea73b4e74012801f17114e7659c802b16294e6e238811ea6db16ec2dc936ca723025c05e87b18f621344037537d8b1e16aa9b7d36f118d2c7e9c18b1e980f2ce40238d2a963f2c7c60749518c8a0474318810312a12c7e4e78b1f051a4e0461883b7108642a4146828f26fa301a58fcb1f27074e0c4e74b1f939e4d5c9c08c31182a2ff458f858f008e444442588430f5a42a403785ab2722041c3148c1f083230da9ccc0710f521f0c0a553978062009458f53958d5219ca9c9c095012e4db663c936d1a614e465fe80ff16d54e3e01283b7222a01ba9c6c8550fc54e2e012884b10861eb4854807106524532598cb310b0a09b41468b29045a086c1ca838f0076045c9c4c925270f27dc16a8a0896630a343a7875d0d922cc450a5385a1de23029c1d357051a0f7a9c0d3810ae615c460753819a9e15fc61847db90421f6a9bfd0a90b51202616c92b1101223da9bed357182a4c9c35d8c2896bf011c0384b3196be1ad4598537b8d6a28529bcc5670d094cb60c0932ca6ef011c0c68070a6eb0e441c9839505f20bdc2b2801705114dce1c883931ab64cfc66c5371812a02f29b7d0a90b552cfe9ab8393072a16242c7828900ae2cfa9b6c391072a4dae2ea80af05694da644088b4a6cf008c1335365a50e16b29b1c5bb11594d862e183f0a6bf48dc41153598ade4d629aec87b10a54d6e2b9923ba476099a4abc4c70992255a9acc64f26954d5e1c9839526ab167c0318288a6a7064c0385349812e4d229a8c58f07814d3e31385e2a69b027c2e183f2a6971acc33953498fde1ed4060534787220e4c0a0866705fd2ac6568832915614cbe40588ce98d3191420c864098c70e441ca932e98a70e441ca922c988f0c9c192814b230e19ca621c1f706f1273e3b0874f1886273c6348c4718c61904628c62914252fd654882d514c12eee07f862912812dc62b6910e939f0e441c789cf06f6273c6298bf5268a2dc45dd83910436088c1c78c5103fe077c999533f8cbe0be24e7cc5317ea4d145b88bbb266a31440ef821b044607fc1c7933f139d4cd69a283910436088c1c7872d26694cfe6298bf5268a086c1118c51267e07fc4de53458b0644aa99fc39118db0d9c5034c4398a62fd401e8c4324be31a2621cc43267e31b41c887570e9e0e3c2ec934518a21cc43838a9513b62a361b38a8ca68b310c1c8838f06f1312e327867498874cfc1c983912556312c6298bf5007a1d5c3a78395071e09b42af8583055e31a4621934503f61cbc1bd53458bb231b43ab83910e9e3144398870726870d145465341812a030299fcc53247e2fd299ec345267716ec8a253398ffa0f52629cc630ae6314c99bc03121e2099a99ac20106f14cce4e789cd06d2276a998c6b314294cbe05282ac85cf0b9c456532d8d520d02995c58f008e0f1a994c02d26394c9e2c7914ca64b1adc50a5323811e06ba990c657025e121a98fc6f703a60df298ec14b0f861fb4134531b8c9e19ca98cc72906f54c5e3f688d10ce54c563a7875d0d914c4e3a7875d0d8d4ac630192b0a5cf131c97353118712))) (q (q (ReplayFast.packedGroup 6 0xec442587b7017a040c66253c98252009c9e48ddb081e354c6e993c383c24f0a9e6c84707614f2e01381290f7244d29e4c129278f354c2bb916aa78b005406753c3829248a63e18847107d26a629885371351036e06d80dd0f1d26a64d384c3135147ee23791fa8e1f48a438753c18b0a44aa9dfc5350a6644629dec019002e04d488f8ced0ac6303c20384d31b0d4eee1a98378a7730c841a05187a47e1cba4dcd2f516b126ce8c3867492cb25944dc89af09f626ca4dcc4f709f226e260fc4af1ae501b60368c1ea76f36cc01793a582524c8e41f8bd197a2212a036c06d0456087499149eba76e14d429989eaa1df00ac87753a1a3861502036d3a500da307c29a82250a664ed49d08419082a17d48f18dd3276e27ae57884f713d54e869d0806ca76f14d429984f509f6279a3dcc7b902914ed6298853514814ece26693b1910e210a9d2d3a500d94ebe29a853708a628da9d2c75f0e9a19129d0c75f0e9a19028e1d1c30c7104661d9927b1ab501b62988535148214d45218c1f2742113c0368118a743368429a8cc5274211c449653a185b60ce45154119845e14d410e853708a2115c4a5808b02314e7604583e280db368429a8537273a374c20d84111bb6354c6c385772742114422b894b011601b41ee53a18a6a14dc56b8453085225646b9808b00db46045ac8c67008a01b29cec53b1b89307e29a897496332eac2b88ba1274a4e7460f86bb170a2c641db884b0fe24e842c0923ca12f164402282b904f12c66018802516de0a4458c4c1f975615c460f9096a73b2e845d58bb50d664e729d6c5350a6619243268b9b275704dc24c539d8ae2425c4608849273a0eda9d2cbab16d200bc2b883b7108642a484b8b69005e15c41db884b0da62e845b493a50a6214d40a593a989924e9e2638aa2a74b14d429981230252049c5cd8b7f0cce12629d1c13522791a463278127076e2104425884702421b4c3484bf98b562fe403753a184ca2dba9cfcb9123022dca9cec031005e2dbc5b493958b0648f284bc5710a6a14dc9938b912302425c5b953818b7215dc9cb49698caa1b6c176496784a60cf4807496592ca25a44b353738f061b3a9b6c333063d4d7693785aaa66f15c486253358ade4d2a98fc34305654c660288278a613040c05e52ab8ab2122292dc48700120f1a8ddd113269d435635984ca9bcf43541344d5b812e02f26a4c0930f1d350e2c8804504f134de04b90a49a2f12249ae90aa99eb1ba43984c3d8b224ad261bc7f504c92f46369814a97130f5402c83e2961300a40118de694b704bc1768a5b04d10b8613c82e1139f20443fb4907a3760eda3fad09f0fd11f161c8838f03f630da348c8d105da22a41b5867486ff484c1bf43078afe00c41344305857232d215dc37f24260dfc4e4826107220e4c1c78cd917122f4401681270fea0c0c182830719ea273c68b8d371aaa09a43f787c5029a052c0e981810576356c1be83498cfe0d0215dc02d139233640938b8918c631e413487ef0f8a05340a582350fd620443f688d10fce04842dd8365161209841c2864f05da19d4483834906961bfc61e81e9194a0aec3e8869105bd34de0938d3d1ab6193c69b4d3d87220e3c98c4d1787220e3c2be85791ab64c646aa49cf99b209845e887f5060633d49848d1719b22f44093802d07260e3c3f387ef0fda1fa443a87c511a242a40a6814b03c606046a489cf1ab60d042be864f2729273e0938261093634f46a18657090e131c9c090971a9d1fd6016812704c2273c3fa4a5b82421f9a3faca5b0fce09a42a9854f05d61fd413b4a5ba136048452d49cf98c6273a69bc02d0afa34dc13452598472496a69bc391071e1fbc3f687c511a2053498f8674988f15fc99b4c3d85d60bb4181834903d249644774c0f825e303a61bc72b06f9303e32b84889817063c0384c0180160bb25fcc2d904f12ede2bf8bb180620eda5d6c36914112dd63b98b6b8d7e0e7c52fc83d11e9297660f914c86ff0e441bf8c0b139230045b58c6317f20d14130839514be297240ec553076d0af6176881d0fc90aee130838505760af48a54a818ee60e7a1bfc9c91802303c5b58391071e0dfc6218bb686ff2dac0938a8111ca2dd461e864f06fd2dd64658391071e318c1bd8bf90dee1ca461b8577150716ec2f34a818f8a0e441c788a903a60de21bfc57b005e0e441c786750dee2dd41bf40498132012400649cb87220e4c1c78a8115060d9c4e54b81876e445403847a18f42212a58fd0ef0ff5296e13b855705d5272658f8a5b13922daa5bac1d307692d963c787be93934d1c1c8839305ee4aac17c80190cbe27241c8838f06f207f42544b15a6da232c2f349c98722159c1ca82b517f2098460589c914bf0ae45fe49c987220e541c78a5d14be12a41b4836714c6148c4e44a5b87220e4c87882f90ac2296c8958bb094b70e441c982f705f215842b3839500320ad432481231a6234dc1308b1516ca44ac5c48b7516f20ae40178393072a0e3c52d8c4714bd2d968958b64962b0e441c982f705f215842b3839500320ad43248bad1a6e2c548958b88962b44ac1308b8116ea0a442dd8b15174e23e42c891aa975b4dcc99a8bad07220e4c17c856122554cd6698826118a64d145ba933517020a4458a8ba716f2011447c85910572210484d8278a66b0e441c7939d266a) (ReplayFast.packedGroup 6 0x13cc29a853317da129488c8ced105e14c42998ab3142a19fc55384f915592ace0938d53005e05323cec06d04e2131429d88471136212c36984f31aa614d429981d309fa14045598bed094a00bc88c879d19d92ace417849f03ee36cc69284d30e16361c2098dda84e314ec4208875218220bc036818104e2127c01c8db3186a05740fb8ab30826361c26984850906002c2ac83f2986b20bc24f8db3024604d46ef4ab39bb613cc3aa874d0a6a349439a870b148d14ee6a983b1075e00c42bb8c35268a376a138c06d17da063c5ac81911a2242fc13883d7051e35cc3ca8c6684e314cc27984a50a6a20bc32e849900322fb488c8ced024e354c017875f045e08ac298875b0a6e368429d8ad515d60f648c08b8918ce0c842b18ab3080e361c1f4878f04e20b4453a523180a216541e24ddf99da195c2434bd18db21dac262824110ea04a40c2848701b619443ef88ab119e10ac97649db8a4a080a4dcc64d13664372417cd531b8a20bc6ef874d0eb61b1c4dc93251a2126e60128b590062225e1488c349127136c0df8d8727a6103c2088c931bb643d45d54859a2de1b02417c06d0a6214d441793a91b8920be6ef882f0c9a448a417cddf0af60edc42388d10a6a14cc6d9911919da193c6e2867300da131c26493b4866f193c369857b1152049c33a8673046a06ec4b482ed05d613e426f836b02ca224c44b8821105e1f7c9708049246101b64ed8d87066e16e46a9806d1ba626e46d984d327aa2f446ef864d0912002c00283f310b20eca5e8c9b91b6601b46e989db1b0e134c6a9833727aa303c6768bd117da42149e193b718694f562dc887910f6217442383f300060eca9e1c96d045608743ad833326da0a340d753b797a22fb46a9806d1ba626e46d989db1b0e134c19b85770b7200c41d98841108a430443a910107e6303c04f8ced1926197c09a82fd06a6349438585e697a3354c9db89b9866e354c29a8533223233b44dc8bed005e049c5e883b2937314d4299806d1ba60cdc6a9857712da054424f84991bbe19243828cc5075d01b60368db3093a4f745f6406d93b6361c4dc809717564f0c42083371aa615dc2dc806d27aa2fb42508ddf0c9a22b42c48417183d4f564dc800b00064f0c42586d30292074c0a289db1b0e027c6498097175625b4115821d035200cc04590cc93734f0c42090c1066e276c6c385b912da08ac10e83f327aa2fb49ee8db31b8a26e40d453dd9aa600bc9e1884b0da614d42999119067a33b24dcc06d137212bc6d083d71ae54f564ed8d87066e16e46a993c3108243041f9857700da12746d98dc5090211fc25793d51ae600944568b590b124f2602c911ea7870cdc6a989ed8aee0eba4dcc3371aa615dc036848108fe26e45ac89ed264721041d749ed866e354c2bb89db1b0e16e486083f1085235cc02c911f0b1222b24dcc3371aa615dc4ed8d870b7214d429b80252222210486083f1085235cc8c08c67008a1e3a19bcd531b8a0cdc5d58ddb0a6a14cc4dc8bed005e27b488c8ced024e4c8a4f6c41b094926e64f683371756376c4ed8d8712da01b411585350eb614dc250849f1ba64d146d98c3509a612bc0188d73076246044208c6710ea303c6769085063e068c4dc4cc58f32211a4f6cddf066e2eac6ed8d530af64d1461a8031076e212c3f88ddb066e2eac9a2826918690cf6093814a866f376c6628d5300560cf46e985350a660cdc6d99119093e33b45f6812727850cde4b6833d016608948f18d530056276c6c38dd300da08ac29a875b0a6e134c9e48dc5095e35cc8c083b1108221d46078ced210a197c18f8337116227b40f28d24a79311f4252433d9aa612845f680270e4e16044b6806d0456087424d8db31b8a06ac0d48129095e35cc02c83b1223e212c2b286d30d0a052419e81d303be0e0c6924cc5998a4f246e953db882a0f8a9e4d3c91bbe276c6c3809700da1d343ad849d1aa636cc6e286c7005615ec1db884127aa12042988533142a130c55353d58a6e14d403684af1ae64604633896d0f1e01140478b58a793377c29a853317da009c253911919da354c0938bd121c133166ef89db1b0e025c6ed93d5198a2fb40f080c10f6e212c9e44cc5998a377a9eac02b1aa527b6298853313da130c4f753c9a1c2354a662d3951aa630d4015857b218d276e29a85330a6e4f4c64989db1b6633145f68137093a127c6a984991ba6377c2b285670af6101c00a80a7223e2eac01583b7108a44040868ddb08160f629e3c567093133166628bab0a6a14cc4ed8db3223233b429b93c71bb6172420784071aa6374c00c8803093219746ef53c79aa633145d580270a6a14cc4ed8db3223233b40938bd12269331629a853313b636cc88c8ced024e104c9e38dda93b701b429b853313b62eac20680a7080e158c60fc5350a6e37145c48c1e93b74f4c4b693c917da33146ed93d51ba64f6c649815727ba349438581e513b54f760ab874d1aa6481c87a834306f94f6e6628ddb27a6324c2dd86f71aa600ac9ecc57722114f569e48bed198a376c9ea806ca7af232c4249134a7ab4f4c64985bb0a6a14dc25084091aa637146ef8577226a12bc32688411ae622b42c48b8882231ed408853d38a6614dc05785d5080d1fce01485790fe644d29e8c135279f197c17e4cc58a6614dc20585c91b42101c6a980910056)) (q (ReplayFast.packedGroup 6 0x6145ec85310a6e16cc2dc83e717de105451d8bdf108621bc854806d0a6a14dc358845d0c3a17e42ae8b888d632c4c9d784570b4e130c5f3418597aa01b429b853517b246045df8097162615c401583b71082426c860887507e615642dc8bef030a2fcc24d8be3082a12240978b890012048c5e4856505f60c0413d4185812e00ac036857117ce0edc42090c107de210c85485370a6a2f648c08bbf16262c143a685310a4e1d6c299866b030a1acc3638b1d0b4e2bec1eb845117bd06162b78045003e025c1db88411096210c84d90c10f5a42a413d827907e60fbc03785ad0b561a3406f86030b7e04043589225086901060c2804109552ce623e84a8962714d429b85910b1e2efc8c08bd895f32be435a86b31a0d2be66e786bb1a292ad62ac855524b526c624083bd0f1d26be29a85370b22163c4d4cc55230234ba2ded3951825010657c818500da1d343ad86c7008234d46af8d470d6616f44d78c55135231546a3822b0a6214d43ad853315de2bec25184c5223226c466e832103462ad41818cf693531644359856f135126be6af8d470d6615bc29a8537230234bc2c789af1353134c6a08b11135219249b249af8a6214d42998aef15f6131404789b08b7b01b429a85370b7a31543e6d18107bd16f66a38d5f0d6615bc2c885ad117e23442518b110c9219ca020c18515f201b42b8802b076e2104425884321361eb43f890a9008216f435a86b30d62341c4d7859116262d3c0228c3d04f22d3c015806d0ae202cc1f1844f0b5601c49c78165047a065407f84230c061f32589c29104ce30b24d7c5350a6e317c356d181135d16f60158571076e210c8548b392299098e29a853718be46046b6404180da01042c8858f15cd01060368dcf005615c41db88412182363c13188432152212c3d690bf229a1ae435686bb1a2a128c588856500820ee445685bd18de26be14783de8b7b0ee429885330f2a48c426184c707ce26bc0d183de80832c4c84d806d0a6a149c29b8ae71af622b42e185bd0b7e233c4058b89223e0f5c0208b630b5601bc8938278967315c42ab85910b1e2b9c015918e95cf14d429b8c6f230235ea4d4c5310a6a14dc1f38ae715b213dc26289e502ae26a2588c5350a664eaa131c5350a6615643248263275636e257cc18500da375c2b78ab315f235341db8843215236fc359914c8f9b1f342ec90d095f300ac6a64ab38a6a14dc2c8858f154f31848c08d6e912f14d429b918118c20f5c0228b5290c70304403c7b724ed1f762e585f8830b02cc036821d044a06145f48bdb0402025c3ee8bef17aa15c401583b71082212c3db80c103ca201c5e7482f89a6303a403c72910ea43041c0880717c6134c1318c0f0b862f241a98bc0900f1ca42c087550a6a089429991190cba0d8c5ea88b10b9615c401583b70d5215a42fc88430b1218749bf47dd812e01b42b685b917aa00ac1db88411096211486087b7220220ba0c2c7dd00da127c0c28897012a201c6df8daf1b0a35342e1857100560edc420884b216e21d455993d119d204bc32b8487001a22b425780410b12447c6b7480780da127c0c28897100e34d42b8802b076e212c3f8939521c63072403c5c3154e3504269826310c6217c403887b181e33749e88ab386864512553c5c30ae200ac1db8841109643043f88263247e099c61349d5826a0bf244bc755044a31f46418c87191e15c401584d3076e21044258843108a430443a87b7215244041318c0f112e155463a8c970cbe04d417e8361116223a6354914c830b02cc0c28422912f025c2dc882f87e6025c59c47dd8166108a0c2c49f00da061491f8c13185e309c60e857100560edc26980971082212c43a87b7181e301432f813505fa0d4c60681e5018106162e58581016601b40c2849f016608741128533040a1f746a08d351a9a346426981e513a91f760148573060f0edc138c02916a9061639485f908de107a036c18500da14c429a85331b8a2a842628aa6830b354c1388bab005620bc03683b110961fc40c28dd309422fb46e28191031e34445ac8307112d062e2c2863e830b354c1388bab005606141d8884b0da620bc29a853309a636cc88c849f19da2fb409381e1029906166a98271175600ac4178d8727a6324c04a81851b66127c24d8bed1ba607841d8884b0f6e03020c2c2711756361c9e98c93012a354c015882f00da2c442938ab31ba612845f68dc503160614094840f1bb60ecc420884b0f1e1edc04a802b21ea030405e81bf0dc223a406a87dc956709c45d593d3192602546a9802b0762212c3db8ab317da2be46ed85770b76030427c910895f309c45d593d3192602546a9802b00da060429985370b92101c06080110032074c0ae4ab384e22eac6a9802b112707849a0479d8b0218fe01b826c8a774d0493d83b284e337141388dd30a3e20bc03682711ba6354c29d88410836376c2bb849b1b661d7c3a685310a66104420b8d871b4218fc2dc879d098a307c2c488ad08fe2a9a3cec5311aa614ec4208875105e12845f6849b1b6604a4017806d162214d42428893155a1e745514aad8a6a14dc54b479d825221d424285350a4e2f442288af88a77354c41784a1107e2fb2138c82f00da060429985370a76210443a82710f3a2ab424f80391b6612bc6b993bd02b92ab60368271098a131c29d884b0da6) (ReplayFast.packedGroup 6 0x7dc1c146fd85f60d8a2dec5a9017601043af874d0c8200f4036875b229e16f436486fd19aa4dec65046fd94ae18a46f18d130d6a29622dec03d229e0a2c91e856b0abe158458885bd1baa1bf465f45bd8b7a1c0c66a45bd8b7a08bc3af82d10e062dec6668c491966031c2c8864d05621e9463947038a6614dc5268703080e029c37e8bae8e071bf46c584d31b6916a65f480bb17de16a45f987050eaa1d343978bef00da1d7c3a68bc50c821bf63148a568b7b14c42998703138d16a602093c116d1117658c8b8c860f4a1c2d440bb808202ec9a28b8c81774d1458c404180da01049e983070176102c22e85bd0dfa4e545fd45bd805616f237ec40b0dfa4e5461146fd80da16f489f884b0f6e4dc408187d488bb2f045ef8bd50ae200ac1db884b0f6e4dc40818bc48177010422e806d01761bf49e98bc10b7615b45ea9135108a44049a7840917bd1bf622e80bb00824f4c5e0806d162615b41f28be917aa00ac57a927088bb02ec183804127a601b422e8bfb0dfa30bc609810d188200ac2dd80950ada44241db90f51082212c1a188750f6e4f440608c0509f2303c24f8c268dfb4f4c5fd85bb0ada304c01583b7108a4404204934f1845117603680bb0ada01049e986fd08ba20cc036804101761bf440587d927a612844678c9892a3064c97a48cf8ada00ac1db884321524f4c3598409190a189c2d847d980da02ec2b6802b00821bf41db88452202212c3db8841216e1174279874d0a4e1d6c29980950b761284524933b017a44249a085e3115a1b1c1c48343157206e41b582370c3e18942c681e70fb2233a22ec49d0ada4f4c2ac864908ba00ac1db8841216e25443268657094233c464c813521d24cea4a8c56d00560edc4229101269e10246c9480b893a202c6d6864d0942373a22ec49d08ba3502405c56d27a6202c419cc7d135e16ec8dd84091a75202e9e98c8b0ada16ec89a8841115a16442c782628e0349bc8a646fd80da4f4c4a886fd18fa00ac2b685350a6e0edc42190a924e24c9c2c88c812302311237ec95100da15b437e85570c922c4440587011a81202e2ab856d005649c237ec95100da16ec2b686fd16091c0641988b90b591bf62dd80950ada149c0158b3f0b1616342c88ab3076e442487a88411096211438086fd071242dc3db9101119e0a849b8910f101623da59fc5bb0ada4a22582c9af26c92bd62dd8095005615b429885270a6614dc8848a49076e1c0437e86891082212c42290b70f6e440499d82a126824dc49a785e3071213e427d80d70c3e2b74912924292a34f4c03689510d66322c6a38dbf021b4f5c086495180da4f4c91f8950949316ec2b683b71082211445691010b46178a4a8c56d1abe326401583b70b762114880910f19a902ee03680bb085715c46ac40bb817600ac6ac40bb80da0c1c05d8bef085630ea47dc64d0ce510ae91f8de308563562214c429138520ce2dd90b7115a4cec32b864d068633749e88d5e8e07294c27b8a4c860f00a403685730e06212c1db83068e0700a459f806c860f0c1c65444298a6214cc52784f714910c1e014806d0ae6010429985370e261fbc3da8849060e17242058407076e02449848d3a860f01049e9806d0e261fac88087ef109200a42b983b71ab231f42dd910e81770edc6ac4041808202ec214806d094200a42b983070e051f4609a815c8e2700a41334703805215cc4d78d5f1a8e1acc91d4429808202ec214802b0b7a01b4015849d1ab235042b6802b1a6a32a44d785b9221e2314456845d8c9a1c4a214c06d08ba1c0c214856f1ab20edc215c8432152372c29a85370d6645349938591085510a6381866b008202ec059806d0ebe1d343ad939508521b1c3e8822f0a62087429b8415023a254c61147d5a72a2ffa3e8c4150c891c0e02080bb08ba1c0c250939518811c4e2508d5e8e0712846f146b18ae203fc93f445d81760104036845d0942363c66a8d5f0c524e0222ec06d08ba15b42aa85b9195e34d46c18629226a1acc9bf884288bb01b42b6845d195e34d431493932269117602080bb00da15b424e84f3012e1ac41db938108ba210442588450c4e18a430f806721821edc8808cb31a6e0fcc6ad80c1215e136c06c80fd07be079c1dc91bd0fa11ac62b68d41135e32a43269113221d117604b856d076e4e04420884b108a189c31490c10f6e44046598d3707e6356c06090af09b6036411b87d4885735dc8c08c6a88531acc61644218b960aca1f8c5910b1e06165fb9181183103761238779073e3dec8be40bb80822f6c05d80dd17be10a45ef80b300da1d7c117874d043a14dc4a88bc481bb2f54015806d0ae20edc4229101082a2fbc2dc910f178902ee5ea80410a3e2f6c015806d0ae20edc42090c110922f6402081850a6e14d48c08bbf16262c14059852701762f3c1f88bef084216e469b844f0fc644249c086dd0e06187c06e43f1908642a4589841517be16ac3188bc481772f6c015806d0ae20edc42090c1109201040c28097162611743f183f101762f6c036802b270218a45e240dd908642a4420909b0b5a1a2445a8869086a037406f827881771b741b288432152212c3db802b0ae2025c5898b0509e614c429a852717de10545ef842b0b5a16ac3b7868908aa22d445980bb106623ec0dd84df0e2611fc2288af488bb00ac0368571076e)))) (q (q (q (ReplayFast.packedGroup 6 0x210c36988d12152136c215935918de126c32e8c610932169c093889316e6078435c8148912714cc0258535223231340c28c550ae210b41db884711a2210c85484db08564d64637865d0932049c1f883b907b20f7c24d85a70032004c42586d302261ae40a486dd83a6033a35cc571098e49c22d3cc61076e212c3698841217e0f1c00484710b4e2dcc32881d30299194600c8013019d169e2988535043a089405981e1040205244f489eb099219fc52244db87e2127c559914c885b00bc01880bb17ed012e62a8571030a0fc462e84af009621dc43d884f108e0f1c027c001076d012e0c28c5d095e31542b883b907b2224c62c8b0707e2149c55a8b730082009c04b83b7028a04a4420884b108612942438485217e1edc85486510dba136c1e383c1009e012c216841518d603040ed8213116a1ae431285a6956b06141dc83d9095e31542b8889318b20fc41d78841217e43041e38ab5000e0fcc269841718c1224e0c283b9167e224a5aad301090d2cfe20483d8912706141dc8ab916e6224c0204ab9881a0f62449cc6127a631140c283b918aa0f642b8802f076e10344258b730f6e224a559cc6f0d66317a467c02126ed06160c28571135106164678ab316aa061405d89a915722cfc8b541858a6a14dc0c24b55919e2acc01189a916aa23e259fc18f04c52c161ba8732935314d429b89a8957304a40938b0515ea199c55c48cf919e2cfc60c8573242234ba59fc8cf167d2c1629a8533024604a424c8af4919f14d429b918107ae316c46786311891233e29b853523023154467842b0ae200bc1db8843215226be1f885aa919f14dc29a918107ae316c62a8b05135e158c0a28041017616f44678bf718d61174018862727023162582c5350a6e2b9c2b78b59160a46041318c550d662d8c0a280bb17ee00c48c74b6395ce2d64215802f231d2d6629a85330c9a193c57a911915712c1659f8c1918ae015c573856f135e158c1f88b5916c6010421588cf006a11746b188ad0b863204052801b024604d45828ab896c72cfc60c8ae7005a15bc13487ed11a24d2c1314b598fce15bc13480311a5d2cfe1468c56935f4f2462b89af051a30624d7c9af149a4f241f885731a5e00c41318b318d7649c2589c12916612c160528121115a0bb42d9931e935f4f244d74ab98a6a14dc58243f18b1e16441f88262949300bc1db88410242049c17592e122d50fc62c7859107e2292457349af851e315a1f8cab90b1e16442a785890a6a14cc1f88af5093e197458989af0932048c00b916b223e063c62b828f16852c9633f8382963300b40a543f18b1e16442a789af16321284589812922d6063c5598ab90a9e484414883f0963326bc23e854f094a051405d921107e12c4642291010bbd2ae655c80bb07e2153c90889ae957316442c785350a6614dc55c8129024e2bd488c8b0599be46046264ab98b1e16441318a4d0322153c55c4af58a6a14dc62e91811ad12ae68b589ae956714d429b8b4323022c92524c66b0b1e16443a6875b1491293629a853719f646046274a498d8e4cc413148cf8a6a14dc9cf4819a1361e8a1f8c5350a6e0fc23eac2b9102d16f621580bb008201b424f85bd184e2dbc209841b183a304c6178571075e210443a882f180a4f4432f90850faa20643aa821d044a4b241b0872903ee22c480a8382906702941584819a10a0c343af822f05a11f5621590850cbe4f4402080bb16de00e43aa822b044a1d6c18f87d506c2172c052925305611f563a6875b0d9e22c22dec42b008201b43ea85bd171a1aa424f841b1a8235342098d3509a626bc2b985ad1172230c86088750fe209a4001800525560fca3eac5bd0faa10ac0368573093e08ac3ad89af1a823154419831f19ee421466e8657025e0c0c17588191036427c3f6827b000209a2419ca151a8e202c0c081a3167a008c97b480b8a6214d43ecc7d9274e26423ecc4c3099226323eac5370a6a46042de8041171a10641ec47a58a6a14cc35d84af15dd16f6623806c8b530c3417c445d8a6614dc0538406885702ec5dc806d188e2f5205dc45d0076453c1838bf3060e10ac036856f1626117405d841108362f6c5ea8bef0b72306c3f1442b8a6a14cc326864f17c644645e4430788ba02ec20d806d0176117421585a9082e0c1c25085bd0f4a344c6f186b514b916f6036845d0176105c21585a9060e16f43d2c5350a6e1624381cb8907b116f62de86290c4e32c22dec3af108642a457c85a6860f105c208806d085612746ac89af19ee350469a8d3b0c4e16e42508d5f0d6a1934183442b8ada10aa2d4c0bb08ba105c14883e288bb02ec020806d16d211745d7856d0b7a2e442508bb5275a2e8435985a90c522dea2dec45d175e01b429a853723022dcc2b684a1171a2ed49d693230b2215b445683a90b722ddc9e98b948b53163c24e8b9b174212bc2d388b9217e21d455a88ac875315b49b140bb8eaa1d3405d85a9230e16a405d80410b7a0ea43d287d9007a1d3410e914f0faa0eac38147d98ebe1d54117874d044a07dc895828b05a20e0c1c0855f0ac2481c196913d010200648f843a987521e965d28baf0e0a48fc5da43a9807a1d3410e914f07521d3410e87a487530ea438187d59bc6375c3858d288f4b07dc80783828e071e943828709175e1c0c69347a5974a37543838d210e07) (ReplayFast.packedGroup 6 0x9447c88411096426c3d68d4305b201ba690cf6f1ed232163848a1698e73484692862918e6390c6428ec5052e3be401584610b22157c2b5855d0c360f5c15b8efb00a234a658f8278990b0a3c6fa80ff08e224c2639c6290ea61d2c2c2828b05221cc452b8c73081232142c88d291bca385c70c802b270134a62af855d008a34a407f893105c2119c15b861a9a5339847318025270132167268f511ea633b47004c738c52157c2ae8423190a31cc21c8591008a186c15b827905c21fec07f884911f23982690c56b0ea61d2c20b840d0e6a34943148a571a423be477e85b916e2232c4638849215223e46fa828f1d8a349e2c885aa9a43157c2c2828b052231cc6428591008a349c69080a505620adc13c87fb0fee212488088f916e216e48104d278b220ae42dd827921f62dc2692c3230ad640ac78282911eb638842c888f9008a2104421938f213642a46458d432176388402883d7205934867bf87051f05344e2dc93d89a2338ec3848e3299db025c3584cdf80160302658c0e51933092c08b4c87824e430a642cf570e0a3d72639ce230e0a38725ddcc731776314464b4bbb851e0a2c08d8df71e4e2eec7224c73990a15ac6398c87192e18a452b87070e1632647638f230b22104478b85b926de2dc2657c8eb0d7d32662c2829120a63d9c7178c8391f216446414c6f94ae28946378369231228c264bc56b1eca3c9c2c8829120a238b4649c02517f323e402288411096210c84d87ad21522fe2645c2d90b55321e147828b1e4e37dc3148a570e163c8c2088f071e2e23e42dc884522022dc2642c56b1dfe40cc145829120463d5470d85912222320e937807899031d4c1ae835f058a02b41584c75858a0aba639c7530e9630d2637c9c325d2295a358c02b0d6131ae2b8927094b7195c52d4c678ea6467262fc241234d3176076910a8f7b0b643de4c078ade301a03cc56d00f1316e27a91b698b3114c95748098c0620224aec05f12b9315e37991fe82db085c0b64b7384762dca5aac24516a92ace27b8ab28f4b130c3d24c558ae2437a627c591266d313601583b6989303b483d4c458a42485a61ac51f23a1307e12291ce98371dc447f4c0d8f16403a0d8c46703612fee0b8936c961300c4584434f86d60d3a5fbc23924692fce11d923297df095487c48fd8efe23f244ac77911292d662318b58860f0514183404b8096319a5f6c215044204725f4c37b17bf0e0c0e2836297b702548584bd18af60eda5e7c6a525512f062868bc086131a341844bc9814a02841674bc58a824ab421a4bc1891a071c2764baf843e085c100405d80ba08c25d5c1270b4d2e564928a0b08a628425bdc53701ce08c2064c21f01912dde11f819496e713dc29f48938986224a5b4c645052e182c1444b638c2215a25acc50524c52d5616c80d708ae4afc89040c98496080406480c5211d24163bc8904967f036422a86010869096e12d9222966302941594b078e961d4c3974ab98ef61b1a4b3c78712cd06c612581b0956706ec5594ab58476079a559c23b03d126de16d892e92af0c9c19289b691271dc496d487d915620f475647a58ee2090492a92e688bb0fc443e85711126010405d842b0b7a127c3d28957174230b46e58dad19ce00c432b91ad0b6616e422e8d8292af1e94449842b093e02ec020887d0ae206144ab8b7f17362dbc32b812f095e00c49ba49578f4a224c215849f030a16f405d887d0ae2012c1dc83f107be2ae44ab8031076e2104421887521520a3c24f83f1229a1aec2508d0319fa335c4178d0a92af30146138c3b183a12bc32b812f0b722d523d2c893085602ec020887d0096421418689570f4a15c41f88b6f170a00c459847a5830a0ee443e8893017616f4215804b210a0c3424f89570ae20fc455c87a51812340c6898cfd006212bc2dc83b7108242fc86083c7000e0fcc26984a11a151e960c283b910fa224c05d842b093e012c842830d1572255c3ad874d0d9e2acc6138c1d0f4a134c2508c2e95671aec2b883f1006249c24abc571242230b2449c1850772224c4ab83d89127224c43e85711566462c6734ab3912621f42b893bf233236b24abc95710fa06142b8802f076e224c1f889eb908242fc1e3800922d5255e4ab849b10fa06142b8802f076e210c85483f1095e32cc2d58629082a36d24abc14512ae12944f4c5350a6626be32e849892af224c43e8571024645aa449c87d0ae200bc1db8843215226bc4ab889310fa06142b8802f076e212c3f8804b07720f6465c86291b960a3461684190e262e824abc87d030a15c401783b7108642a44ab84c7264d255e0c8804b112621f40c28571005e0edc423888b077214c429a89e909960f644ab846f15e5255e3a685310a6a0874147808d1942403c4ab82db158d27a62b8802f076e210c85484c9264d224e0c283b907bd21f60c283b907be21f402585350a66224c6a0865d093227a41468c1293d3048c2b9802d263a012c4f48d46912721f46a3804b051a304c44989e983220a3c67b48938ae604a4994487d9a8e06141dc875f0e9a14d42998041085616f45c6849f1ab2350425784a11a9a2ae469a84d3195219043148aec8d73197c34245a7805a379a26dc87d11d510b645685b308b905263b890fe8097317c0c283b907e214d42998c5507b215c40259119189a10b41db884b108e)) (q (ReplayFast.packedGroup 6 0x25b44928a050a5e03642d186ab0d6619b411e84ab071605940a281950f92207c432879f262222cc1848433025616fc15e4a59802e032419c8a5918e70e84148855f0aba4b4c30d80e708cf119c08f4a5984d60a2c318839914b21614255439983ee057400c80ce83b31e9450640c9802e0a44145855f0aba1d6406483990b52046c0ec8b7b9926039490181170682085c12593bb06412a2628f872e8193005c1358291051618c42c2855f0ad615741cc85a901ea2a2430d846b20a23d949ab8e2c818b0dec1c180c501912a262af87530ebe1d2c64980e5166202940648a89070503260fb81fd03ea4b440bc80c9068116a62d489249247248c16c82d71251248e4fd82db12452a263978a59882e325a402c2db12690e662c281198e961d64363404da0ca3dbc73d8e3b01fe31ba00bc74b009a31cc00b83a7023220145188f0307323bd242cc8590a85294e0be89c584fa0c7a402cf030e96005c1d387531dea0e644028a350d061cc2402cef5073218b4792874b074e157c2b5855d0e163cd420b8f0b1c920a5440282b705b2186c2338928900b27ec1628ed317b643bc402480784fa2fea08cc74b0ea616143988a13142e1d2c2c28119074e1c1c645901c82330e9c50b85850c5a04642d4c2db14110466818903f0e0a40ec20b8e65081240bc08c9028802f284c6428585100e005c19d833922521a0c52c897f14a613247984017990a16143168f251e1615ac4e28e49002e0a3c1eb8ecb1e2602346588924802f16147858e4900563c0c2b0855f1bfa0a5c07f80170b5231d47778ed326e22a2499e49c5990a16143168f25082e321440385850c5a3c943a9874b0e6a344451a49c18abe15743b08c83022e2dec072861a900f16143168f251e063c2c3a5870b1e6a201c19d91292312105c24d84a11e6239247958e8103be4f2c4e284c91381201e2c28f030e163cd43168f251e1615ac403828f07ae3b2c78984171c9202342ca8051196224a416b836d04f202fc689c7b30fed32c6015859500a20b6469448078b0a3c0c3858f350c5a3c94785856b1bfa009420b84091c923c6c07f88071ab53216642858681871a3436040bf8186000c05f4a3d88a628f208cc02b023132163a9874b0e6232c45098c850e0e285a642cc85142d33b68b78542990b0a4471c862d20da32c43a5870b20e232141d58257082e320473c4c8594120b5c16d8c8513ed32c6148874b1c3e32c41d58257142640a4012862d206233b449a80ff1a263992676c62d206240fc3828925207603fc20b8e649963284c148828b04d618b48188a0905ae0b6c6588cec9a271034689902e996340c48148e1f004a3d64022903f0e0a40ec6908417124a32c46418e650abe15743b0875f0812119c817861b012e356c16387af022e1e3c1258123219534867c08409082e40bc73288171512356a658d03f20523ad48188705005e438481d884b082e10243db8e651ab640ba639c04d207a32c4639874b074e322c80d4cb18b0a3ce2639c04d207a31cc79c4c9381ca0b2a639c7530e961cc41488e3704d6284c6398a0905ae0b6c4fb8a17190b0db44928c85019626f2639c74b0756462412b8c73219a39dc640c0ff124931ce10a87530e960d84639463391ae18ca026cc510e9601341d3875919023c1477b83990d9e3ccc35d8a3299031d643a585850d920e9c6408a130c6232c46494d1185b633b623889349963282416d84711249324e8048c8b87322822640d04126f63fca00bc5610abe15743a98c81061a0bec00b81c905120b141b04c8584120394504811706da092c4de4c83842a088408b4c73942e281c1b4836b141246244de4c6f804a31360228d43103320640374b5d82ce467a026cb5d00992eee2aa8b7096b716445ad4b5d8c62284a5adc5ab1172230484d8849217a0eda58fc12105d9271e08189309197193c09382ec8f4304f417d404d809a2eea21cd09b1a850136628804c83bb00ac05ed35d076d01364658c730ad6013472581dd08123c7478680970056349476682970b220f5c78a8051076e2104425884321361edc85490bb191602f20eec8cb18e601347258f3703ba3b3414b8e4b0abe15ac2ae8f0d084600ac21c861b07ae0adc78a8051163e42ea0eec1e5051e37fc07f801f01861edc42588f91e190766233861a809b1d4c3a5858505160a4439887a1081201347b08e691c4e412407f801f008a4e42026c40909e615ac4e38c6f1bd638a4015809703b2013450941d98ad63132026cb5b16ba2104425909b0f6e030405e81dd03b203e416c90bb009a1f7c455846d22422842637c5911925271e7288f6319da380a3d0c55f0aba108c21c861b056e34843d08e691c4e417483280ff03ca1c2449a8cb1138d1e8668888f90f42350a465cc730abe1d4c3a58417081a1cd4642862918de295c1a187070e16320c7848f190b722dc446288cb216e426c424913311f23b446fd80a5051e0ac476482b721760f5c0288f1099071614145829120be3dac6418e34990b1d4c3a584170e6a1034639856b190a3c3478e8d251d9a0a5c991855f216e426c3ea8ed5014a0ac415b90bb07ae014478a4d258abe15741478dff11f2210485b90bf1a4a186c213843d21ee3c52692c2b7058a205c76a4c858b0a0a2c1488a13082e34846428d251a23344450b4c85a0ba32148324d25808a) (ReplayFast.packedGroup 6 0x376c90886291bbe3e1a6edc56b1bb648447c44dfd8b7623342f34dfb8ea61d2c1ba87349bef16a45094deb8ad648448274de78ad64844828863120c137962dd85e3119b231446690b70fe242cc1324de3976e3e1a6efc56b081a377c1328023006238926efc7e70fde42dc4248817176e411a6edc56b081a376c13280310046389a6edc7e70fde42dc4248817176e41226e9cddb1ba615ac3188e37004609943f78849222241826edc56b0c5a18a4715802304ca1fbc4249111209d374e2b58e2d20d6008c13387ef109244448284dc58066028c8b892ba986f00c461b4db58b2a4c62626c217097d23be50c82db124d22469d48516903f207c185413d827a313211cc23906da23ba41bc891106d0446014811126e12bde2628af6953b2a744a08453155524f60fe83829227285448983291279264e50a8a870652264a6d9d087201218a48034da1854e0dea6c7c051217534860518d20888b111420e4d8b96620dc48664d878922006a6bdc50f0e5d35de23883e29ae7445403a4d5388da0f8a692c0e91ae52a4655584c913250d36191874b0bf62a4450a8aab153a481c1968529048a1dc406c8993150e31642a18d250716059434688a3113e20843cf88b325c20c2409585bf0699349650a8aab153a1dc41228453086a4ab42a14c4d86aa0bf25bdc50b091a128a49fc93d122624fc50a81650d1a04fc3ba84c90482150c45187cb104223b40ca92e10d820084626480f8c52414214fc767020b1a340b2914a81931dc412084c90a85013600793c4802f284c02680170e961d640648b7b053e0eb48078c83042e094c14d83d70d9e12fc40786291e62041428b485592f2130c4ba480f9e723ccc1e3c6bb0a2d0a7e14d808d0b51005e0268017078e0a7a400c7ad16bd0f1e5bd8471078d145e4be8a51098a29121e3cc8516f6145c1eb82b706760a3c50a83c70c523c2c7898ecb00a2165413c87fb109227b21e3cb7b0b0e0f5c79c8f0d1e663c5476685a300a209e43fd885510920f1c2578f2d18aa127c741451796f611c45bd855f0aba145c230861a8a2f0c8c19d832d0672285414b8b7b072e0adc30c82c50a2e18a46fe8ed31a4a392407f8bdb05ba203c4004d259bfa0e647408f31031e25cc4b78d251221145e14b82c51e7237fc28b8ed49a4b1a343b7858707be19ac1dc86bd167e21a44794d2183de033a1ccc0390731325e2af855d1a411e563fd88550f29273e13c89cf05b92dee64b862d16f5325e79c86311e4d322e128939a853f005c026829f19163ce431684711e49322e314863108e23c9a639c247192d0a7e49182b7053e0a3c0478d5b18e618b43148f251d960f5c78985871e62165402882790ff621543ca84c70d020e82639cf391d9a18c42c88f2707ae3c547868f3300a242ec3fd909b10aa22e43ca84c722990a7e49182b7052e0b1463986291bfa3b4c2dd856b1e1600941db93d910821bdc85b837b06860a7a639c923052e0b1479c8dff1daa18c479385179e1a349478e840d0a2e392a5bdc6291e492426491808912e20b5c4b548eb94660b5c1928a0104fa288a32ac32712dd18ae1d0808912f9032677b86291de903161ac82b2809b284c06485850e961d6406286c9009a0eb48078c83042e094c50a81058eb232144b68105138a322a082ca1109924042026c0c5009a03242c285a90eb21d2c364862d1aa611c480340c5809a032400b80c518e60cb419c833b142a04144b6862d140a04fc4754105867225b4191833b065a28542b5862b0bf624945028c8501f6041430c8a0b0caa1324475c6ed1421195629781650d1a0e2c360890911e623ac3e788690426207c4598195167e049418485b7069b19542ca834d057909ae073825108cd031600b858505160a441358b7b0d5203126b9c0a50595358e0fe84aa818b1d642d48a0905ae03144fb4b7b84d60a4414585850e961d646b186c70eb228cc16b8a01018b03145bd4d69a342150a6b1c74b0eb21b1c1d04d5b92e20b6c488463386e60bf2064cc51009b005c0268a130c66406c2c287590e961b240648c831aa7285450482d706560c9c4fb896d100e2812064c5850eb21d2c364901b0b52403c90382171916032418f4c8b942a25b41948a048c67284c31980f5052238dc1458f6d008a42742b5938e818b157c3a9875f0e961d640728d1119160312694c13102b918ce1488e3705163db4022826b213a15ac3198e7711e303fc9c74633864617ec2d4833b06720cb41cc8ebf142a1dbc4928d29020e18cc4784d2992da28140c780c2938327041138116809b01345094d21a1d6047c073861a9a230394649811f16620d4c10b8251277132c68be8f7b1129325e3bc923911291ac68ad806e809b01343584c8b882e1cba641c257201d1ac62c287590e961b243588a1494b3164463546b1a5be01dc35a906e8a2f025435843a19466082616d8932819309f4642404d802e157c2ae829101920e8452c804d0412046c08b843f0c350136196833906760a441458c83190a161415b8619009a13cc317863106ca282c50a896d124a281406c86b3047a0e2c0b28c8b192e285c1bb8373137a281c0dc8ffd0a2e284264bc46d1422142c62d8a0e991739c407f8e2c99070cb419c833b05220a2c1918c83190b27dc16c892499071614583862f0c6215ac2fd82b70c32013450b8a0b142a))) (q (q (ReplayFast.packedGroup 6 0x24cc4e78c8306464baa409c5290ea617ec06c8c590f3e0f9426e81b309e2292a3d5c77502be18643a2892b0e96481c1cb82b70bf624fc07a8c8305ba0c8c40987ab12da1956448824125b2467c6b4802100de010c02380450ca924fe3ba815f0c321d14495874b240e0adc4bb8a53127d25de29487530bf625cc4b7891112ea0e2c0b5868d048a0364261854318b2228c44f83e510fe22cc3cf84b109ba06cc23e84f112ed294e3ba815f0c321d14495874b240e22445298e3b1409294e12087750a86228c476892b0c26185c15b80170646281434688b50d7e1e543358e2f0ad124ae196929711ff09f446c415f82be21ae19d88678e961d64367415f942a18643a286a902bd1d16227874514761154902892e8e8b113c2288457240a24aa26bc76f08a225cc47f8a1a82bf2844719801722921d645298619056e4b8c294876f0e96481c2fd8759091e12f40af821f127e25cc4b7891107161a3412280d9167e2f14435886709e61f7c3a28fff09ae25da49fc4c90ede09042a1889f10ca38dc49f8e3b916a38e6935813e927f0c8c5058b3f127d38de4938b3f143538d61dc8e2a9c670ee400b91490eb238aa529c32d14a538be349816b0ea61d6443f88211c5d1e66178835e8dc336d445188ed113e1324294868b1c664b6c36088b30f5215bc37d8798837f1b840df84de946f09043ba863108a228fc4868a369c6709046da88a310fe1f2c264868b02ce12cc96a8195077a00840374e2f89624a9c23e82e50cd138b624791369c57123c25c4e29891e4362500c93305aa2802711c14524c938860e382009c3f023c14d4e1b81e608c2045c47b0116046a70cc0a9056114f612081650a79380e04683e296d3148421240e3823e038c5b44dfd94120cac4b645138a2647ba4b5c96b05aa25c26dac4c915571dc42a14a87942a04fc502453da34214f24e0c5f3235d09ae0be8320802f005c8d785f3002d083e045826a802f1d2c107920712da083c3768016869b0ca450f4017938238046fe89c10302083c1cb80170b0616042b586191c062a745558a871b6a05944c98a1515224b541a680670535380e30c8dfd1382083c00b85830b0236d45088a150ede2e545028de3242a04fa6fec9c11bfa38066428a129bfb005c1078583065a09f414a4deb86621b226f3c3b907b128f651e89309383083c12b8017011a27026f1ca11116a28121a6c34d128136d63a5875906761b224fec92f05b227f23cac7951b69325e0b2876f027e4b7431887cf11e6030a4e0c9c10832325a6efc5050a89376e10a84ec956f0cac1928ab6841f083c5094dc59fc2065a4e1ca57138632c627d836d1961083e10785c18e9610d623682c98a2a1512107c2c9002e160c2c0874b0bf61d646e289230c32374c50489b70d8e11440478d5b047e0b6c03383a10b82132409f92d511d623bc1078167113e24b4432843507722f3a6e2c08d0591368e0b2919e8b830c8c2e08294986f05941844b098ee222d2484c68b096522d612088b491d71dd42a1481f82ca0652164c2c914251f2640f87c888d709f41a042c98b5211ac00b85810e961d643638583052e0b2413e829b08e246441a0430b90420c2a412ca2f12e209044b88a2f143228a4519877508a2209245ad2e109924d7a235c46b1023248c5fa893088d7157c2ae861b08d60f8a3fad1910832480a358c6b126f91fa634683290d81005e00b86af811a35da32ac5431146227c4108865086a377c51f462f864a28122e0c5c1121218ac13e86548bc7114409f45c1865623aa1e4c595079103e62aa85e2802f005c6e280f914250f1e0be831e822342dc5ed40f981f2186464240f98abe15ac2ae861b056e044407c862d0c520f1c16285c122061f9c3f790b710922f6c6f145c1a422399a1e3c56b078e440c3f3909b1bd60f5c9088f5f1b6a410a1e3c56b1cde393c1eb8e6b16121fd46da40f98222157c2ae861b056e1d2c2d49207072e097c2b585fb0eb230dc14a83ad201e0b1411982171bb600a413287e70fde1fac3f490b71092204485482dd020603e42e083d7097e1b3c1db90611ff60f1c82c45c1a0d636cc6d28da31f1618bc04a8817054215542e085ad0d761abc45a88a710d2150c2198a3a9bb71d2c3ac8e771cbe18c473883d7097e1b3c1e38e74986f0adc2b5828f186e00a413287e72136379c1eb9211208a376c8304c378ad639dc72886311ce20f5c7368e69186e363a088c55f0aba186c15b825f0221377e9708a1a9bb7363c7b04b0984ca440c0188e6682230a5c162856b24222c2413287e70fde42dc42481110c52378c5ed8e6682233e247348e2701fe04426e9ca2905b624aa6e2ca13002e37dc6e9807f1b8a374c2af855d1bb6186c2308de70c5a18a46f54ddb8e96481c2af856b0ea61d6415b92111bbe18b43148deb07ae105c206846d2086415c82d84ef208e376c14782c5201e1b3c7c38217049a37f425f86f7112225926edc2b7006634947af92bb0b2a01448c482791b161fdc6ed8f869bbf15ac3a59211240e157c3ac8de707ae1034236904920c2411482c8ddf051e403c7fd86cf042e1aec25f85169bbf0adc0198d251ec24aec02891892176362c3fb8f891bb7426440b4dd384be157414d8297065a376c6e982889bb71d843af874b001e005402d805f019e462412691049ba715ac15b82c51ba6) (ReplayFast.packedGroup 6 0x220441d40e580764332071c50b09d9022e27984a8811311ec7014017802e10c408e85fa802f0c2407280170e96046c0e08a5504660b94044825108f6022c2e080e28383046c3a591670382046c07280170e96023c1f0865504a211ec04580e3a256038a32ac23301ca4e221f0c333041e41da0e0c23302360c240728017149e2fd40e08930841f48f414d41c1811209443ac85c10382130c521817322f212fc97f83d3247a0a2414b41c1811228c42e08a21064e09440e08a430b82288419382470ee2083c044825107c20a5c49f923d23ea480a1f0c26f23024bac1f08823089e48da0e0c7530e961d64716817322f244dc97f8569223a127c24e85c50e5e07022e0c08902e20ccc46942338e96481c08d415f848a114c2a1411f8aca159c30d411b8b82046a08ec60b0c12005c2b4411b8612005c3ac82330236047c4bd897d12f245cc08e815f23f625820afd1730d26057c4bf411d8caa085c08e469392e237f4658411f823e285233ccfe125cd17ee1848a12874314942fa8b06823f047c1848a13002e0e8223bcc6d13790e860af9172823f284408d8dfd04660e841258309023e284a1d0c11b142e13245048cb1137907064e18a30832b0734158415f8cf61d4c3a58678823b047432a411b92da046c50a411d88f6023408e411f88ee038208dc11b14210476113811e823708cc0ca823302360c243a58c831426182c306860906460e5c07a80e5002e0b8c40690bf048236d444f8865114623b426487710bf627dc2b48a0b140a057c906813f2656030a08dc74b074208ca070c0cb0a42046c08e8bed0382080401a80e08cf317d4544462b92d62442172ca01146508ce119892483af13243b882410a5236d46398d69113e075c3cf4233846603949c34233942a28444b689250c560c243a583a7201e08cc509860d042e085400b86930c16183430483650eb20c7417283bd0cf213243b887530bf6282c5ca8a0718b236d41f2889f09e2209c4648a0e8dc31dc471d46938ee22e545028e391bc519e617885688cab130c0b589748c570c24072801712da132412083230ee217ec3ac832d140a284c4fb860d22e6282c5ca8db51146227c0af8865141a38d490645e3842a0eaa184c6af061116fe238939c8b53124c1fb84e889bb00e40ae44d78a42081a258c08d053110e650482d713ed0e861968c82868f0f2c715430981ca32120d9c61516c506562278e0281cb03943078a1281cb1704072415f91da38bc33592da81cb057c0728a2f0d5e26da0b5c48f0979039600b8309032a057c1a3816b01ca10e41d081b312fa18ac64541b381ca130c0d989748873039430c844f08a202348c889728743005c30b861302d615a41d08439048e23ac451889f01ca1dd404684b1191625f2258c8ed070e14a43a9874b0bf61a3419388b318e61afc1b2866b0df638bc52389750fea1cc221cc16b01ca023421c8c8b12dd10e63ac880712d90e860b580e512e206ce1288089273505ae30986170c32005c3ac83a11ba6356c2b4880711de05ac2618a2b05b624b20b5c68d08a21dd40b582db048e0c9c49688eb114623b4717866b0d7d05ae1c584510eea14a43a985fb125228ac12280d918b205ac47583e51146227c43f88b30f3e12c40d984dd08fa13c45164347832a057c3098617002e10e407285690eb2023424783468873184c30b80170eb2356c7168568886319e408c4347897a085c9cd4195868e0652184c6130c2e0c221a3c6130c2e005c184c74b0eb21b1c16ec6790ad1065612081810eea057c30c85a9131210e496c889105ba113c3188451146e28a46e98a3f1436019c07280c3023e23cc47a824b114e1f3c41e89bf22fa06540f1889485bb060421c88910b524b640af898904821dd429486130c2e186400b85fb11d635a4451889f10420b745198a45144615a41c382db18e61a4c95386490caa22cc0938347163e1e8a16ec1810872224412088eb114623b42d492d90eea057c4c4919f0c26185c30c82b7002e17ec18480f50caa0b743d1838718e6426c21888b51a86030a218c2411436287443585688613090447588a311da208443f889f0eea26246b4852911de10c41c588b50d1a030c18487a525b612cc45985a51b1e049c32687f911a2206c4b48674887317ec15b861902be16a425684310872060404685bf0c62114451f924f09ad16fe50a85fb056e18640af85a9095a10c404684390eea281492788b488630e844778329086110e60af85a903020d0216ec1810eea0b7450c8825101a325c21c80c2886309043ba85290742374c477868d0bc61324228838b02ca23ac45a8d691146227c3ca8045004223b443288b3167e10c403780c30d7e192c2df87a30b4a168c45645a984fa057c00b86e12506236416385a9011a0a4c89581168dc309f40c0815f0c26185c00b87530eb21eac44885a901ca023464986e1089e047c08d8569042a2cc468887988dc303d419182410eea18642fd88eb114623b43708a0a927f44ac14b46e1941a090450a8a090f4a4b6c1c38c730c9a1b82435c6490dc1204e29184a88f5709f43098617002e1d643a2c17d064243641dec6670ad1057e4358a1102be18643a2892b0e96481c1cb82b70bf614a43ba87ab148a25f451f85171446059c120838b0d26150c451889f10fe208445984b1096611f41de83bb1026)) (q (ReplayFast.packedGroup 6 0x345e3c285449a2317242b4445f90e2329c29785290c62040c22f45c38a5e14ac04f85c307e9341e297852b0a5a14a457583cb15b933be295852909f9332e3188cca99db14b429490d4987f30fc6a88c3f10da14bc29685291a8a1acc265888910e211643188ca6987f21b42b58ced1a0e34146774af395e614bc2948c3e9a0f15ac682858318562bdc3188cb68007214485f885d10820fbc00183b69a0b14b429486b3075e4ec42654cef8a5e14a41d7884310de11643138dc8991714bc2958c8a99db15ac676852f0a520ebc421886f08b218b46614ceda42637642c18c3299a714bc294845b15e72bcc1d74c97814e006a5f8c52f0a5616e41f64bb38a5e14b49a8486d9aba21b45f8802f0a5e14a46ee85711765324e44584cc97670edc421886f1765322e04b83ee990b078427e4c758a5614b4094848490db21b46ae4c3f8c4e11625d9c4590c62334a5b0c047078521b64369213187d2bde297852915ed21b6297852b0a5a14a401e8c85176637742b88c7516c2334c318845910da21bc85f90c110ea210c1db8003000a42b41f78d791b1a0164053801b026e04d46db8cef0cae122a642c02b0a5e14a4669810308b621bc421913f1bb931d6297852918ea116c437884311f2377263ac10719a506f685b809b054606f43c742eb8cae0baa639c781074d31b600f806e989b164402288412716426c95a44b391d649742594c378eea150254dc45708aa2a6a128c25704a1306e982854697eb09542a34bed8e9611325e2d07905112eb635084be972b12448bf4b6b86b64aca58fcb1f05992d8e33186610ec52c7e07482b295ef2edc22c8af390e22112239c4730c8924c632d86590ec51dce121877312620e7a2d4c6eb0b5120d637483628c43054c0ad917e89ab341c682823081bb1de4123839f107223b434586c11076229c2a1816715e60cac3458779048e14a41c384510c62188406e839f107220d43e5887f11662ddc48492e70ca6135409480471a2d2bce1958779048e4b5496e863124cd2b4641c883b10fe229c484815f26fa42e48554acf8d2e1a542b44acd8f06461434a86770d912b2e34584c70d812b2634c8ac7879643cc113844c956f0b6c3bb493992720532484c167098e242255ad1c50eed2ac63a88a2e94fb1dd453e4a7f8ef61cba53ec24508ae150a53dc32b1d5929e6396820080eb19dc55c407380ea000403949b38af622a432789b294ef17242034a758b361d8a539cfa51f521c147d54a7182aa053c1ca917f0462070c91349af895626bc252439d84860e72302c52f071a181499782c2849f146c1278a6f88da151a529c55d0ac617e2525ca07175a285a523c5c70bf12916291873694871d4c3a38640946f147c39b4a2f8cfe2ae222ec45d00d928b63c186448d63011c314856d0d6108ee3ba823b2741257601083b6827304e44ae499b8afe266a0b5c69d02d521ae3b7886a94570ca461b4a238d3a38aa50ec5cf18e9286e0128bd08a271b9c28948918d3a38b21e3c6a5078d21561ba92c28f2f05943cb45178a2e224442a4a018b2e15a22efc5df220e0eba4e7c96b0d6e1aec7ee49c39dc2484c7dc48dd843e13b230dc899108910f62cb843d0c3518de8ec88dd0c6d26fe04f9360936f049c8e549b580a245ea4d6c2b918dd26862bd8f3a933f15f47ef499b8aee15c479c49998ae615e42bf9060931316449ad4985a1a615f42bf8fc293074f5460749818c9a19d2274cfbf24263b9a162c2c509d1110622090a2835f423c0d7497fa22200946b9497d805e448a4bbd2ad260525d60dd84f715691dde3bb839e92df3eec9098ee28c6f1ddc31b496b9f463f4435a8fd492d31dd48e34961848e1de42a18f7b23a9257e1fb84488c6b1ddc31a88dd23b1255e3b986a90d1a255c5b54195a2ea06548b041418282129a26fc6d9037613e426f495b97e6433c91749598b021ae23d0c3610f420d724a4c771098633b44494945811e0a6249fc21f044e02c4847493b80a209ea184c309245d24e636988c2926f0a6c18982969263297c96d492da00e1acc80548efa00a41a435a906691b3091c2a1480d8ec21d7c4069195051121663b8868b09862162469cc4d0bd10f2602883c885ab0b5447789369193234c46442d5925a0b6416a8ac891a7236416d88d2925b29bc16d8a76919323244ad48ef928a0b5c4ac48d9959a0b5453d48b5916a236456882d514fd236649d8a72916b22d44af48d385b229c2464c93905ae251a45ac93b12910d1e3ac834703651fd609b84a28f9f41d49e884a486df1c2c1b747ab8c62306a37dc77307351a4e3d586fb0d261f3c26189ac8df71eac37d8af70fe91eae3d586930f9e130c4cd82d713011a4e26484c70d251eae37d87f5098a1eaa44ac59707a92206186829690d71dc43b98acc904b2664193899e90472adc558480d80be11ea3fcc01905f91fd63fa89ba85070054007828302f201923fac9a105ae26123e7c9b5133a0b5c4c147ab94f20b5c56546938d2629d23ccd1430b2e0f7a23dc7610ea61d7c3a5847a8df72bfc56782d714f91a4e57982d7158d195632f912c8bf7028c05082308b83003c00880f289d3173c158447ba2c60a22233c4a5095619743424431894604dc0ae43e18a1613a2184d08b26150946073808d08cd08ce27b81bb1ff9070628592f2823b403c10b831c8237) (ReplayFast.packedGroup 6 0x36746a6806d0ae213b461780bb005e0edc42388d1013a2d4c0288ba509da30bc03693c10522141a028cd4d00da15c42768c2f017600bc1db884110961edc42291010a12361404b8051051a3182028cd4d09da30bc05d802f08861e3c44b80511add142685b8d4d09da30bc05d802f00da15c49e9840d0816323c5d28dd517b64dc47a682d9197d02766ce8d4d00da15c42768c2f017600bc1db88410886125c04e8d8527a610346478ba508b302543c7409d892e3534036857109da30bc05d802f076e210c85488412136110c1f88b0f0a4e116422e92f504f21e3c9c785ab0306062406b8097013a0b643f044599bae116442388d100da4cd46df45079bae342c22c8c068a0b03fc35844eda4263532273d27d2221125e29a8537008a011c55344438252049c22144598c9e1934221cce9277e36ba201c78b0c810e6e53e8f7b156d0b7634082dc868f0e5430b876281f345cc32240e384ae4b1a02cc0e300b2145429784030a56113c071911b158203e4335873f04161cf42a38bf5243e151412c89a513c21e143c4877f129a2b8456f8ae305b60cac1b68347073d016622780e301f211642c080590736085410b825509da151427387490e8e13bc2218497097e10941f183d30c6913b628280e28737113c1cd80e280b3113c071839b089e038c10a84ed0a5a113c0718509080614bc4ef84970a0a03e422c844f01c60f641f180590b0215143a384ef0c6a109222cc44f01c61424201852f0a5a11641cd821704aa141c8b489de8a0f45a4221c44f01c6141c88d840301f219ac39f852f04161cf42968abf15b6268c1b685030a8a35743c4832b08862b5a1a3c3470e1d116622780e301f2116432d865d0a06376c2a345098a12487a22cc44f01c60e6c10a84590ad2140c92645078efe141c2a244ed8a06139e27687470a890e6e2818546839f143c95241cb839e231a071c52d0a5214bc2018ad50a562b7424684e707a6113c1f180e3039e072c00d80350c35038e29685290a5e100c56a852b15ba12341cd84e707a2116407146358066325a30dc50b094916a612481a889e3186c27e4495a17e0f021cdc0f90b0a16041cd8dd91aae30e46658af687370e6c20180f9089e160429785290c862b92202c9030e21100e2028403089e142c94d4443868e1c3c37d44058806113c278840508861e340f3844f092a130628a8bf48887113c201852b0a5214b42214405880614ac2968529089e1014221c1e715d51016278852d08061e2429584c115da1e34562834701f2110c2c084048887100c221874b089e4a8428a886f0dd6306a1a3c0f90cd61d04105873d0c4e18b41a344f188061304295852d0a522bac3c28aee8983100c22781e68887110c260852d0a562a82260c40301f219743a58749089e0f2c260444381f21974201874b0e8e113c1fb844708861ff2260c4c10899100e20183cb09cf113c1ec440389e2139c294852d0a562bac07c844f0c6a16a41fb841d0b0206cc94c84028c6b14ac294852d15d60fdc29585290a5a2bac22783cd0db9100e22c8569080613ba278c4e70a5a14a4295850b15d5139e28a844f0a891256295852d158a0cac4d54405999637620e8c1d10de60d7a1cdc62d0c4e330a1a3c39f14be1af2106c5811a2103e62278347080a377c07c8405068e113c3a485032572085c2a341e78e961d2456340f9880a0d1c297852d01f2079c3c28b5915b1079e22784051bbe0d1a07cc44f080a446c1a380f910da1d0c297820d04161cf42968495157e140c28c8bf50a8a487c2a38adb13461e244ef825906562b5c1b6894b07360b6c41d86350fae1c140f384e3828a12aa24ac40516b20d1a202c40509e20d1a202c873068e30fc293844f12aa0f6c24a84930366111c226840509ce138c10c822d24d212aa4aac873068e30fc22783cd08b2124c0d9856908061ff41109290918f072c00d48898a5214bc2968b7b15a921ce29785290a5a2b545bd834689e3142c25143e187fa0f82221c221088613c21a3c52b0a5a113c1a38873111214645784889889e0d1c88d852d0a5621cc56280f910da1d0c10584350f122bb491089e706da222427987050a8e18d412c82db12a9222629688730a560d1c22784350f122bb488d8ac50a2a151c12c895505b632f2439c44f068e21cc1e5852f0a56222428c8ae2911314bc227886d01f20d1c43983cb0a564a8412a89a504b2253491089e122362b043a1820d04160db428a84350f0a1e242558ae115be051419582db0df618d441d8705253d21ce9508217097e1d2421a486f8a5e14ac2968217043245a456983cd0c2a11321a3c5290a5614bc56e852d15d630fc2278d07068e11341138bad21e61d6434e84470dd70fe42b444c1844e130236ec44708921d4c945445b83a2482222cc6eb0dde15a207cc86d08b61b74313856f0a5e14a422c886f10e6231c46080f910e301e465346dd8ade2bca22dc86d08b615bc6ab8d051b91117e01d80ce800714bc295800288b721b42b7852f0a5614a422f841b082612ac01c845b1a8a36046de83af19a6210442380f52182226c1f784fd01221b7222dc56f0a5e14a46828ced1a66352c4428889218221c444c85c308b633bc63d80f503a6433222fc86d0ade117c6a28b9f19a6040c65b445f90da15bc6828ced1716117c4444d5d8a5e14b42948ad915aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241e19f865a905f00c42bf8907105d268634d831a891714b4295848a933726844cd44ff804615e427f8264944b1e1c1d346b18d361ac24f3d117076d27863a887470d9524ee2ca893a93bf1d4439849cd849a4b924e5c759059926ee262919e86ef09341bb915e8bc71e041b985e322c126c63c787a300e126ae28f841c934b0dac98548fd84aa23f24d1c21f042e080a2b2c55d0aca14224d0c36d2665266e54693329333092471046f58b02252a184c36b0611139627286f493074f3c190416f8a1605ba4aac5810bf117162e285c70ec525362fd8e1a8fd71fac1d5474587a21a943a2494ba29215a42e582ce922f157c9bc49039332266c786856d1e15203e33b867d0ad118b63168631101d18b6827862d20c11c3e3c3870e89a705dc24884d287f30fe41ea42099466082452a48f18922129a463c78119e923169e08d62912f166c34c83d4912315c41d748738ae216449c142a1857216ec85d80070541218e91f86cc8ac70f542b184069063147c255481b8f06046432244218b9610823f9c8910ad11fae10c82d08fb715c45ad47d78ae2164405e47c5977616aa380c7490eb21912342c34518020a8a210c421055e02a41684593805e48a4589455b909620fa1dac02f0769146e3c591a28a0b131c0b38dc5121113b6306889489b3131c50a44d38d3212f212cc25925410fce2e58b30870b0914555426b8d4a09aa1bec70111f10dbe3788362869716448624305808a4d4a176c01f0a090a7e0b287db145509d62f390a1226507a60dc836b03d109ce898868484bf15e415c862d1bc9012602482e68223078c99940498222012467290f1268e129a024c0491b8e097c059811104ea34746298c89068a09ca13ac3910436088c1c7837914f20dea139c11117ca097c05983910436088c68e81ff09d904460248dc7272a044212fc0491b8e04449a28b9c8223484c614410d87220e3c621404987220e4c0248dcd021a4cfc672410d822201246e6810d278230a2086c11101660434644857704be00c415d82690fda20c413981d303ee07e468e8dbb068a0dba139c10d191215dc01882690fd6440408880b304be0aec0248dcd15061bdc14f8d1d068a09d2088cb9d02221fcc6144111973a00ac0868c89009237342bb827303a6044468e81df247e2f92088c26107220e3c1be86f7150632d446282b9022109ce13093410f5e42dc1828bda821b15dc1c8839526d635fc139810d03a6318c5ce809710c509ce0158c63173904360868d1d072a0e449b58d7f009237342bb8261045208b410d822304e6318c5ce82ed185232d41a584d50606272a1a5c26105222d2c02288f085db025c2dc91a523d21fbc3da80c106d609d624f8a5b1b5509ce0868d1d072a0e449b58d7f17ca318c2bb8b9d012e077c431410d872a0e449b580491b9a1764631810d053e1cac211410d809237341ca839126d635fc631810d17ca16e42bb82730fae36ac10d822309360802139c39507224dac0868be5024e318c5ce8365009237342ec826108461cac14f834b04ea09cc176434b872a0e449b58d7f012e00ac2bb927885db13cc1c88393072a0e3c5328a6b14ce146c36d8a69048e46d214fc391071e0df2086cd7f009237343e28dbb093e36ac2698982809315dc1c88395009232249b58d7f0b72318c5ce802b226a025c420884b108e430436988d107e634dc0868be510ea16e41308b0d070a0a7c67293471b5619340948487130213644d888ad0ce6052c34589090dfe164c9b4429f8242193c09388ad0f1e09d4861410d84c234c4672864f115a16446e040498092043443940498b7615dc5868261070a2f9414f91350092225c672429f97ca16ec2bb8b0d04c20e144e48ce521c20126093864f005e21044258847024222b4369804911a2430c17685931152052c339867503720d2c11a829e821b4d1c672864f0b7615dc1308391071e04345ce8dc10b220ea42ad884110360edc8538c431a390436086849d1b75225e2dd857704c234c49a389c917ca36ac0158095226a04a432688410f1e42dc456827317b521ce6d5864d1b8215dc130859107524c8a437c5352489070624681c08c6f0b6c22a863690db1df432047e18b060a6a3ebd0df0cae46aa3e5c82313751ede2c0826c8f1b0e2c0b287de8edb086c11481a88e1b19bc2ee870c8e871db40dd84f924b11d0623286448e7f1e2c1d3470f86621a6c36746fb85b2180c3ba8a7d08ae470a175c12f05d51bce20f8a7708491b762bb85710af641ca35ec57113411ac63c183350d9d196e04781ac8a1345cc32044ed83be273217fc57909fe4692173c507194a196c16b8391072a13b4157856707260ab400c82ff19b214246aa85b304c21d843a78d4f0c8216445b8856d1442289417388c48cb732942848d550cb618a46a7465b871e14243b0874f0c8228c2276c4ed1949186e00c801102b9185e1c8821b04460e3c9ca837b06f24d1453c4509994a314c276c4ed0a0f0e544fb44ed84c20ae463c4497847e090c48b4443899220e4476887f0f960cac123839b0ee224240b38acb11264b742b7804715a102761d7918d180d014604e8b5300da014422784ed185e1d7c117874d0a62087429b8cbf0c8a18c41468291011a0b448078a3d119102762768c2f0176008424b806d00a232fc083806f0f5a212c47c8d4c80a3) (ReplayFast.packedGroup 6 0x23a627984a5277e339a426c307022213cc29a8533187e335a3d4c0bb0f5201b2400c30709e6117425547b580da15c41db86ad8222302442190a900da1ab46278c2c8d5b04446048843215201b41f8845d18821ad48a6408b811602ec3da8c13004a1ab23dac06d0f6a0fc401185730d5a200402280710f5a230c8628428900326a422e804725f2357a356c06d0f6a0fc461088f906fa4bd442586b50d591ed6036811119ee23e401292f51096200452646ad90022b9a19ec1110e9a1d6c367408b828a1ab404593bf00da044419e8cf719ae1ea62b8918a867b0514356808b277e0084033806d0f6a1ea43d687c310960cf461c47b5804201c44678c00811704440458d0318423502356c14500ce11f40458111249e11722dec5bd005e009458e45bd97aa008459e435f89e614cc29b93c106bd0bae18182ea8b4f0a9c16740cb81962042214d2131a8d101e117822b043a0894617415d806a0572088c1110a6a14dc356425fa78e101a088c25f0ebe01b402587b50d52169c0888aa7118221245db884d085601042de8b8d261a07dc3db8428909b0fc460541118f6a1aa403683f1022221322d3c25f0f6a1aa403683f1009604442d3884d98261f562b88a5c8b4f01b41f88573154e230445e884922022edc68c85a71ab2302c2de45a78e16432454185a68f6b1ed408885310a6a145c61a47b79ab218a465447b58222023c14b47558b961ca42fc4713941e284427a8a168de7284c29885370bcb2a6c49245a79a6a4f4c63e42ed8c9a193c2d38c2684bf04440368bdd09e609cc12f82ed18262dbc0208145100612a42d3d3bf18090bb690882ed1719097e088827300da2f7412f8bff1952158e5d8803110961fc486d425f809601b4088822f0ebe0b441398bdd04be10642b18c1318761c145ce8c2c8ac701b4025822f0ebe0b44139825f08322f741f892131ab218a49b785e484bf2f741f884f30b4e10749e985630c6216ac4608849075e304c6ac825f18f9169e1f892c90826158c31885ab1172230485b8849075e31f43ea8d348ac734ec9098c2285db01b4020802903c21c4c3f785a70f6a337a139c06d17ba31049088d5e8223044418384f30955044605d830700da0a44088821d045e4f0408b858509e60bb459e8c55108642a4139435f8de6109400887b684e72cf41f888e904e50bb62798225043a08041f882ed06fa1aa413942ed8a6214cc6548b8d03c203fc490891b09ea2472088c29102224f042c2804b017601b427985350a6614dc33d872906be0cb41b9826d05f2003c00880130846158c20389e90b661d544268ca9171a35641768d2e909b01141f8857118aa4e3c4208843213622b48548d430b560b6464e865719651d5659e8b49165e299c5a1435f8cfe0874148830709e608ac29a875b0a6606a41af4111860e0a44279875504561d3429a821d0eb614cc1d581a9022221341afc341187e0c82088c22b0522087418381a90e9a0eac2798225040602ec3aa85310a6a14cc4b28b3702220d7c61fd11909492cde59b818f1a3d30e659788f919b930d66a39213185930be26a8b4f031a2f9a614c18f03222cca610c06d08ba306e62688f8981700b49ad4c01808a06125f2c16714d12f762b7857318812eee8a484ea975b17b42f985688d0b193c2ba87070b7619d446f90b702421a125d2d197264112e625c817709752e7635983af172f211c42188d1215219c23d7c7af26812d6e8548c3d06022d6a5c0c51509552dde9098fc28e8318343a04109848a04225adc5ad265a01c2030c46f07c50176030805c81c311c407044938dce19fc3bd88d9113a128c61a85ef092615a25a9d269040117569288200815f02bc2ea82b0969703bc00d4ab78a1a071c55b469d88ae09148d944b989722f3c34e82fa968b4e341e2448982521222588c16514d114fe36c84f51166227c29f4b0f8eb21d2c36445b18a06152410b92b88b5f16c42a785ae961b00846054a758b2e29d24e7c521038e273c1fb80cd083d29be12a8a6e9377059c3bc89ba8bcb1c142f24a678cae299a15ec1270c9e0af24cdc39713351d0e1b6874291b31b9c6bd439b848e0e6a164c78505911af63bc88d88d2b15fc35e4497848e125a03ac69500e92bde02c8bdc95e7016469c4af180b22d12577c0591b3d2bb602c8d9a95c701646704ae180b233fa56fc05918412b6e02c8b9695b301646d24ad780b235f2568c0591b212b2e02c8da6958f01646b2438780b2365219bc52b066d04161c5810483af0e1c0eb49cf8a164232466c323139d20e62bc88cc901b1664406430b861620e23dec7750f792b1602c8d1a9583071c28691e2957f4afc2a04ab78492055c1014ab58f1210d2555c33b144920d6165873b8e9608648074717906a0de231bc2430c6d1c5638b873b0e29030e3b880c289b72b2c26d89088c7b1554588463b8c7618f44984aa78b2215cc2d649b58afe15c477347b9805e1ee41db45958b2a26d2546c36b152929e60c681911c1529de11f8ab516ed1ef612284570f7921f63bc887c94d71d4c399453f8ed614fa457c02517011b5e36b86d5115d12063a8873287770eec240917a90fb21f446c4a69848235a2533c57118aa163c8d54a658f02320a29dc02b0a75297e12291b094b70dac8bb49b9804215bc4dc46378c0218da51eced924263e72518d3b10761)) (q (ReplayFast.packedGroup 6 0x1560168054830b00b4806414d805a22ea0a5c02d22c504fe01690ca826300b432340bb805a04c2045c02d0ec501b6016823080a309245d781aa809700b438c87210bde458c2b44041824a07540a6402d84ce00b4020857100d90106016806d008202ec1d7884711a20f14215808b00a230b42508c410c9a4d2a020c041107e00b2020c14b027e210c85488410242099c020802d00da0fc42b885ab0c622ffc020806d0c4e18c4354826301160144148828d199a3354650804b0e4e126c32a8cb305d6327206ec32b01b9052e42190a90f2200b209fc267108642a40a5813f005a15ec020806d07e2220c8a686b517fe098c1488ca0829700b42bd804104c64f242c4806d0b5616b431886b3197104fe016857b108642a4020806d07e216ac3188caa8083052c0168263045e08ac10e82251b2e0f5c6b6806d07e215c409f8dad0082466462a88411086426c8548e2308ba0d7c616829109aa4534194893a8083022c0288041082e2e8209fc263029601b4585802d00ce022c02885310a6a14cc23e849b093a4efc6e78be719ce00bc62a81850c9e2104425884712fa048436988d10d6a0cdc64388a9027e059411a8aeb0cf2065a133d21300590616016808b00a2126c9df8dcf0eaa339a0a5c08b00a2052c20b8de70309052e0c28267095e022c028814b0856010424e8b9a829700b40c28267095e052c198806d18aa211c468827304e2310435982ec84e300b41388c54866301b4045805109360d7c613414b80da061413384af005a098c04580510176315442588430da642a40a5849b08ba0a446278d02829700b405d802f00da1d343ad86c7266236e49df8cf1024e13640a54273811601445cd849b277e2ed49ac8b7e830b022c028818504e6359c20b8b9084e701b4016857104c60f5c1af8c23017609cc0c882911a0106160368185005a15c4131802b076e210c8548c4f06be0cc41eb8d010522308a198c06d06be0cc460c435f988e00b2198c06d030a00b42b8802b076e210c8548c4f19f60a441314267955a0cc4133806d005a098c9098c1d01760a441af819119f9099e1dc826707b10d7e016857107e227ac62a43318662098c2988535142a023c3ec4331885e098c1af808f011601443a685310a6a149c3ad8aa3131a148428f824113a62a940dd8bf3115620f43c68a850d9e14d4191833104722a3a1afc5350a662a82016c02d1a8d099e045840900a100b6016874d0eb61b1c01684071abd00b60458051045608741af802d094206aa016c35f0302022c028849b1a82098c14881a318262f54094802d16321f0c133435f8a6a14c413184291a8e0a44609808b00a212845ea806d07e20d7a214cd470e9a1d6c40586cf14290d7e3ec8c0a84cf1fb4133806c85db0bb44be4273811601448cc8d9309364efc6d4875519c5098e1398263186909ce1398b3d04c6484c591427386be10a4131808b00a208ac2988535043a28543ec81a9094209ca214c35f080f1ab450a43c581160144613849d17710d7e131874d0eb61b1c214818f0116014424d806d06be304c61384290ae246621b0c4c314290d7e036845d085a4d9a183c64f0606321c39c8c0684c7098c183874d0eb61b2c1af42638116014424d83070942098c5998b1d167a2d242c98b4e84c7022c02884a10b7a126c183822f0456087411282631a0633dc26a8bcd18524e92131c08b00a212842de849b04c62f8c6a08dad06c20c144678af486c31eb42ad42638116014425085bd060e087411581ab06c2098c022895117ce101c094939884c70c1c10e822b0116014425081ab0b7a0d84268808b00a22f9c2038263025245ac023814b0aa6153c2bb87bf1b9642fc43a878f081e0f1424483e91b05134610e822b0116014425081ab06c214d429b81930b262efc8c08bd9095e26321b0c08b00a212845ea8d47031a2c4c3e084d1110e0c144d4880b228d0c1e11585310a6a0874183828b00da02ec02583f10de600bc2b8836117f206a45a787d924e11bce654822f0ebe0a2c168804b00da1d3437993450c821edc53082b918fa1ea6419855f22551bce117875f011601443a6821d022e1ea420a8d3b0c8a1bca3d4cb3d171a01b43af822f0e9a087408b8ca90c821edc07f89408f2301b41f8914c8eab15ec8c546ad8d6601b2216c7910859158e2c08754885b008c695442981160144250842a86c301b45958ca9197201142b8895d222a2c3219ec00f25450aa61548360822300d404787d08117022c183806d02220cf46048c4719ed0cf6045833d060e01b43568c3486bf01b457c8a14811713cc255842d00da1174215808b032204442038429185a351c4748c550606210484d893b1ada0f5c1af4429811610ac2168191085110b6036811109e614d42998cf70ae212ac4d78013229e4844604408b82221ea4045806d085a15cc01690c719ed10b63d481110eb608ac2b1845d04de0c7c036808b0ae60fc42158041093e42145c28cf71a06335c5d8882f0cae21042168cfc8f5301b4045833d08521ab635d8a148ac701b404585630eb604443a686c90ae648443da456380da022c2b9811119ee158c68a408b81161ab459e87a903161ab403681110e9a1d6c3648cf70f6b4dec6af47a998261ab63d4802f017601b42b886ad075d1ea60368571076e210c85487b5060e20043d4884d189e) (ReplayFast.packedGroup 6 0x10f621e83de93370e3c1c88535933614d4999471da10a1ffc25240eb81d62d2a21ec267087a022a331c74b14d512063a4848089cb1c7433184e4953702c4848432182f20c82547c6950afa15cc831411b82362422546d2131fcd2a2e3a887590eba1bc2544d02524263c020d3d227034d1b8650a8a11140a1b844b64a8783f645b2542cb35194603fc5c34a799c2e03fc7304a75a11e069a1afc0a906bd29c606680c7211d299e117928c94c3439c72e4a5d89da11ca2e9cc630ba62cc2497c92910fa24ba176c22705d92946374837893d71584136402d82a607ac016801a8c7b0edc31e80bc932b13e457d45c58cf6171221dc43b01e525a64ca896913d529363bf872d0a891e663cc89e907bd0d661ac8380835f094c0d74a2388160f6a50dc219237127ae7d18a791d3127a604583310d4d273e51884ce92d3064c0c88dec924317bc2b4486b88c22b223bbc60312d10e7e3bb839f10d62bfa2b3c56712412626014898886ab0c3c1aa806c8dd71c8438c87388a0b0f3437542f5892e14120e4c1c905e927060fa81ef00d91d8e3ac8762935f12dc1ec49a98ea22f024cfca11150e25b24c8d0111de6311c7fb498d8b02099c38c85f892ef1d6c38c8017011525ae4668a148a7714ec7b9414182823c82364c77b0d9125762b8932700564e122e8c72918e517362e685d085e70bcc190495192a2128a0a1c49b02851cee82992131e511126224873b088d17962f28a9c92a71c6c4984951826e05720a0d213209904d609a8140929b145c024493b919a254a16ec6c505b914c63bd8530919f1dec399473987261ce2018c031119d0fe635186a507f218ea498c7510e8e1b1a417c77b105d24862b085f8923b1ff444b47b58bde1ed248dd05524263cba466c8cd12d63e9c3598faa922b2ddc7754907841a107a474d14905a1233e0158e40918b1f0476b48bb9522295216ec6c304ce0b72454c9bd142e0dac503404b8bee012a441c4c517c921be23289ce8f8f07dc4624231849208c23e0c02f0f8d010601380408ddf1dbc3e042d38dde0b4a431c17523ed1fe622a91cc85670d4c2b0855f0ff20aca426c08700fe006a0a5c26f029502762bd809c89cf0094273429f87160a7a0ebc32b03ad1d163a28bce8e1b1dbc38640dd898e0372411cfd11dc63eec4118f428dfb03cc036460b9446145a1fec3fd135d18260bc831c87a70f4c6c345658032073437e4535951a2a2a26cc77d0aca1904304880f02310ad605682b485d737f450a414d89b20534175883c829b1df429a814c89b31df4322860b0c85053697e856509b2053440742eb84de09843be85f10bd60bac298460b8c162b3241ec29524c20a62378c6f101151c5e50b8717141117ee3c186450c1617ea417cacf0f6a1c6404541d9942228540ec896c8e6b3b6c9098fac8e2f0db44de460590fa2942248c7530e69092e38b838281c3092c070414b84c2052a1b0ca1106c22832176c21f016205e206fc0df0c0907560ea82ec82ef05dc24846a18ad2168635085a0904b0d8c1c0482380621f5a2efc5770e0a177a2e9c5d30115202e3be85f101f120062b8856d1f811fb6380831c8fb315e44cf47d18c760c72062c0ad01891f2e31d83208f8709346064491892212ea3e0c7710ece2c023dbc6e31511137625584a3026e13723b1c7510ec51ed656786c688730a5402b829526e61d7421c47ab8e5216043c8c2670bf11d8e2eb863a8ebf160448b85f88eb717dc2f7863a8bf718242fd43fb87f61ff208bc21b045a045a156c2ad055e00442af826c8e9b41d425443478f0e0d1a08ac14b0439043e08a810f00d91ce631d808a86af1d441ab831c84b7446c20a825a89731ffc25c46f38286006a378c86f0d4215a21a6c34d13211b2e01b89c104d916861e885a08cd31054255417f8482245209dc6690276123c0bf44738f1211ca35ad3c10d990bd617a83630de215a2358d15308451ab607f80728cf31dec46c46558a3e45b2323c1fd219916262c484a88c771a8c34f856886b30e541538359211e01b20e5c1cb09dd17ee16e81188ba3174404545c58d0615a22dec64f1749108621082cc8b27172c2b4442f83aa07cc0f6842e8b130e5439285ef0bee08ac2b4455b8f562c2229bc71f0e4a022a293c5270a6e40fc35b90368a6f1ad435d90388a6b1d3c3b086408a672cd463b89ad1a4514c656786c88a4f3fd47f886b31fdd028e05180ce89b32c3c98644d5a72a081a268c863120d12fe1108219040512be0c7895d0f72212c00487ad161910be0bf806c85d717c43be82eb0e3210ba22ecb97143502f62b880bc834b06940ce806c83bb15c40ee44398f0644ec358814b051110be0a58568885b4dcc3668581159d10ae928806c880b04d400d41bb83761b6420244298872284a193ca0514120c9c50a4407904620943e542758b7609d21f8c1cd0392006a1f0c97717e505c61c9817100d90d765ef835c878b03247bd8a7a85a712341f0405fa2fe0b4a02dc05f00b601b21afc0ad00d90d1e34d8dea84e701b49288272866f1a64367405d87ae12fa016c02d00b90cc60168a7485db00b45a942eb805a18ea139c02d1a5109c6016894c84cf00b42e24263805a0d1a118c02d14e108be01685fa845700b45b14225805a24c210ec02d1789067e016819e83ab00b4965413b805a04ea0cbc02d24d1))) (q (q (ReplayFast.packedGroup 6 0xd041c98331259a0f52131c33d07b104c619e80610522021c03f828f02620cec1ec82630ace294c1ea80f110220bd4106844705b90bd608c893107f600643fa8135258a14845f4835d0a6a1cd2131c78309d904c619e806100fe023c13183d914ba159c529843525420f54098874b043208343fe4131826202ea131c061051e0cf41ec807f05ea294c1ea80f10522023c13142f580c201fc19e83d90fe60c8c1dc808f00ce2854504896d05ea283219ec3c5067a01d433f8492878b11b41e2443d92a220c21e2c061011e0c8c033844f142a145c508896d1546283219ec46f082a102c529833d06762b540308291011e0f142c08acf0d8a1b0c52383911a7a07345258734878b24c4556433d80c20a4456a92b7011e11bc20a840b14a611b4043828f155a1fd43a984eb04c73804115406180c20f8a098ca4d223648841c1411f8bca270a056c131126501961d79213108e210c46890a900ca3cec98d8eee80cb16b42ab85910ce63b3a030c0ad023e19ec38c87210b02018403283930bde1d6c2b482630879019603280ad023e19ec33f87190e4216041a085ef162615a49ca826d22f21db4007879880cb02b408f867b0cfe1c6439087290b0201841c7832d0756085c10c80650eb24c1c21e406580ca09ce2f786f080cb1e644f4879300c9073600b8811072a022a08fc0ad023e0f7c55c86990d2e09cc0e6829684e71dec2c187b4839b1e4c844411f815a105408f84ab272a17bc2fb8461052e1a843e6411f839a0184056841501760d04392871f09564e542f785f708c21ce45898959023d073603080ad082a0ce489291e50f0202ec38f81cd094604dc115848f0bde17dc589422b8a2e25ba0e6c0ad00c20ce405d871f224a1e0420a832d071e005c29b84ab067a128c1158799096a0f7a098d29314a902b6030856714a6106420a80ad0b024adc16e8d3d0fba088c10d82050a6502b6030840b082a2c4458c8a530ace02b419a833f126212ac14b8a6b155a128c3c983df262612dc0988df7121e285a098c38303e609ca056c46d08321184205841516222c6414b8061163202b42558a530bb204c41998ae909461e4c8a08383091a07344b78535159a18da098c061078902b60308811002e0a5c1ca827d04fe0d0425587f515d206840ac92bd22fe4864056813096232c74236844f065a0ce419d829704de2c42139c15b0c4209ca58ec41516334e542554b138ad2052c14b417f848a05fa0e6c34114d64af40ac8b95039a0a9c05848c5918a3b7474a8bab1f1d231690988c51dd52c4650a896d14222c245024ad588de159a567c6c30d8a16042378790892710542498a9c955b1fd42558a9d23de057419e914093eb1df4276c4ed0c8927c65898fd88d471a8c13148c5a426231473e491b8a5214b42978ad4918f1d64167480f901e2b3c131480b82960a22203c631080d1fce276922a8d4345e43f945cf959e1b3a2e3c0c723c114fe1b8924089cb171c272450f86e6231a163c5cf058d04ee113813a89f314ac29f41bb89f206ea249c50f092517f64058642817b009405e44dd8bfa17fc45643db8f9a0a620a0c46113e902ee0a080bb07b604da26ac48f0d410f6e05d8141268a135205dc0bb0282137405d891b02820f6c1c789f087b7031c1ed8341072627c606380cd09561fd40168afc87b712ac3fa8afb109a0f6c03182928177246c05d814107c6070e4a884aa8177050448d907f040e2ab41c7824d040a02ec0e189f0955b050448d921f078927d655683fa93e321341f1491b93e20504227846d0956051451a891b06460cb450a8a1312da2844502876f1621246e8a88c7315fe246a4f8c46d078927be4b78915266213a24cac99513e227d427a89ee828310540a08a57a4c20f8a0a0c4151632446c0a08a35942a2844264896c8283446c0a04805946a201452b4b198a2a0f120a0caf502812c4e7de8e9b0f823e52556c3cf15592c2e1d383a50e964c1254dca03126a0b6452b421f843e089c54d4b038c760bb2513c3fb07a918de51386371f5d2c06529856712950f1650a8df715ea0f1257fca17137a13ec5084637932a18da57ec84d07b92bee0ad8153003526564ca84fb09ee2bf257cc92b0dc12bd6509892508ae2842573c3c514290bb6176831c92f315bc5ce41958b960654916497192e221f44bc4a8b851e0f8a4f9c017059a20424f2c47714110b1e1638e188a47148c25543c592da28441e28a0893bb45fc8a482ce925b1d2454548ef91de24b435b86bb20d9111e11687610ff90f361e68615088d247e0e180b081d703ac0d987fc8c6f247c4ee89f30c6e2792566cfb10d663ed2547c1f303da015234aca8f0d2a3c3c2b78f0a921f1cd448a8709121d2b262c887d4955b03ac2264aa78fea21321fdc01b01d60fea2f4c2190bd12a8e3b88b5c953b128c3fa8498805b07c401647f58fea12aa542c37f05cd276617389d7a4262ff248cc9d71232115c4ec42cba2fe0b2a4cac9951605272e3b886be8dfb38249098df2826f12ac251813722790ad610291550569139e00384e68627016c18986fc933739049098e5692b309f414b49179bda382470287c11c211f2e4ac87ca8a67266c13082e719462a1429947cb922e1f2c1a042f393960bca535c793051111ae2358296887b10f41f1490f9dca484c7de42f3921e0b2c11382f322fd) (ReplayFast.packedGroup 6 0x14c1f141df886220c20ecc1df1d6d075e50a8a11001a28320eac219044e06aa02fc01900220a9c02f41c38afa008c13441b7836e2a3477841b79fce070c72d93451fda1b747f581d51c260a347cd8f4b0c5216443eb85ab117222f485b909b220242f415090e5056e06da0eacfe70386396c9a28fed03ae3faa0e1cfe70056070c7f18feb03b2384c0ea88f91d46212c0c687ad0d5a3e6a0eccfeb1fce00ac930828d1f363fb47a586290fad07567f3939503aa3fb20e1c1d90386068403041d99fce3fb47f582911c26075e01281d59f3602f6314856d017a15549cb41c3811a01920dbcfe9015e3de2060c09521321ecc880933b01820dac54141a1852235da0cdc39903ee06840cd8a6683631184212415f8e92277a096cb31025904c62eb85c4825b031410041039f52395429d8f9c81f70bac51e40e393c21cba06ec0292692440a037cb6b058e022a023d341248e2a0a006c96d099209043b885390d5212b4345816701f6284c08180dd01920764259894916ba2164534889f0b1e15bc3268047004204a4432888f01c61e8c3df88df00de43744c084fb025a43dc5a2885710a6003443d81b709120fac270412d88fa14a43008c5926220f94503845b141e0fa41f383ba81c704a4010858f217e21d426e88ad21ee12241f380db08650376227845708a2249450580e7025a18c406e80e3141104b6073868b099209043b8890d09b61b0403383b911e606c44af88a7137a2dcc507410381f6284c35482eb0206115c228892504a2282a081c0fb14261aa4175896d0652281449589f70c060e3419181670d1612b426482410ee214e429480c903b212cc44f88a508fa4434459909311ae040c4928257074a299450b931109f2281c507837108b626f41f283e107ee282a081c6530c060e3412082d92562035c37d91270216042416185b718be15b404a806b025a165207dc96d09921dc435480fb0646057c17540fb82060224492861d12da03ec0988a0882070224492853908a6040c50540fb83aa059c4dd80fb03ae146428b41318ee225b43548089099204c40afc089124a25b40b3878b0e82282c0af889f10ca14e4256845303b211f406c87c30dc226f449589f7071a4c0c62f823307ca06e4507845b140d040e232860d245611943068a1112da495c50b8089124a18743548a35141237f40ea8cb1271226f428c86430896070c2908103082639ca0eac44314f5070e437871280a711c403285831c3e10542c080530b06070c14d405388e201942c1829b082a11b404785f70be6102c20c80530b020f5c553855d0b02160c03f81d50d9a0064074823083ab1b344088295051206665e7822a80a7019c2c086cd0be6157c227838f075a093420c8415081614fc0cc82af011e11841eb807f010e02ec2ea925100a6006448f822703aa13bc332899e83ab158425c899e80a7014c0ea419980ce113c495807f133e0664028454380f6489a118c84d0176368448f4199833208c2282c6cd12d5079e28281e68a6b02240984533802e4c3440845198ed613241208543114621fc48488ed0f4a2d7442c8883112601ac2b7937d025224e228bc77904821e944a48859137626e44414469847e131c345832b16e911360a2866b1701079e23483cb03ce17a4226450588d20f2c3a5875911a513b601c803523350a8e2dd82a289231d2c24844d3a1b212f4463935481e7140c24685b10a921d446ed405380a603ca25ccbcf153912de9ec8ee8887b16e421e449782f20d02139c7250e3e09ca220c5970881124e3028a3283bf077c734427b8b2209ea17cc4b50b36198435342058a4a08120a4ca151422283c0a489bc85ef0bdc17c801313d5123e3978a510e6d111e36e844720c615d483044478ada15bc832443d8aea2c521ffc67f146d0fee28583ff08450f463a487512492128439843c58af633121aec7510e8e263216bca63155e0b5c54a42f58fb23ba42b68ee6847b0e0c1bc851f0dd229fa0bfc49702fd046624b8119047a251a131cfc11fbe3e643e08e9e826311bc03286428233125c0bf899c80eb3e2404a8e6880cb01942c082f504c601d408c86a90d321b14517879104c20b9c5648cc0823301942c0826300ea0184043807f051e023c3af867b023219ec39087290b020f5c5e7817702620d0400d8bbb0756065420c8215042e08648b4820d016104661ec83d11241019603a835d00c2046434c826310d61b1c3c28ab90ace0cec19a86a905220bd4043807f051e023c269801b05f60f141c180c705ba13a40328edd1e7e262472b43c5823e105402e84192102070a1aec061052227bc17ac061011e098c03382f4867b293c52a897b14422a443b88da285eb37dc19d86ed1bee2bd4196899e85bb26d476e85731f7d098e237807500c20a3c04782dd04c617ec2c0834102fa38a42fe87ca84c7018403a846f07b20f4416e808f1036098a16ec06108de0a3c148861d05ba023c19d911b146a208a16ec06108de005c14780750b4248ac516808f0682436413586671759098e1a08e29175904c65e784b880eb0cf4030807f011e04c413180750ef628bc558867f07b2227444b85f70a3e14145564263867a04c428c80610522023c13182dd0cf608ac38c8721002e145c024897713d10b76030807f067a04c413189f5011e20c405d871f0e5a1c9421e912515f6)) (q (ReplayFast.packedGroup 6 0x330407780b904c20e4410d8223072a0e3c15c810713f227ec1b38369137a276c50141078172348a077c0b905ce03bc4eb804904c20e4410d8223072a0e3c15c89f913f6348c1b38369137a081450140ef8172348c13080b919820ae43ab83910e9e0e541c7923f13f2041c4fd87330a4a03ba083c0b904c20e441ca838f057227ec4fc8a0306d2348a082c07b0106006a07ac38f0eba1d5c0e640bf811a045a05cc2e70172484c61840b9817202cc660826104de0e4c1c780bf1a1a0a640c59315011e261a05fc75707221d84116874f0eba0e3c148861706f2326432081cc817333041308ba718c63244057c2b90a0d025e00b840280eb418414582911ec2389c0228591015e008405c8075056e206413c407580ea3e2405c82911c4e02bc010814505163d84022809720561ea473481d9017d01d605c82911c4e02bc830828b1ec216440228fc1012e40ac14e82b9212e0b843fb862d2132205c824840920ba078c03a840d1cd102e6057814520c20a2c7b085910522389c0228fc1012e03d407f81071cd2414408287a9017104167b08fc1056e09e43fb9099020a3e240728417002e12fc1684105856e041205ccf890572425c3fb9099020902be75b8fc10522389c0d0802d190239a204bc2911c4e025c7348fc101fe06844924097812e074c01d828b0342033c7e08f6101ca34947c482b913ed025e830828b05223f047b08e27012e39a43e389bc812f011407f801f00ea31b43d187a721361ecc6a180b9056e025c0579048820b205c206904880eb007c07f80b31f1201d484b8d13017102fe3d880be81b715ec34840438aea193c01082af21c225f437f86f91082212c42186d30085026601782ae80871f043aa82350242232c0dc8c870c9e049c017890b01b60d442dd88ad00860b0c2c581048087010c04c878e81b71a341c58165024e00bc415882d105220844768213116e29243f480db0b16187c2da82bf0c0d0b1e0dc930b23fa0c2448084590086084a161c78d11ea1fa2157c3c517a103be1b389bc80df08b403740e781ce03ba0cdc049033505fe2bb90e48233046429c817e827708a409d42a187260c4a142c56d0c790a0e756839e84ef0cfc26842758b021baa0fcc0650c8107c6521877d0e5e19ec28441eba0fa15a414282fa82f71dec407853082a7023c2d441258d021b32020c12516ca0102030cec11d7201846f88153188e3a12030c0611d8605ec75040619d7201849098e8480c34d140f58153233601820f5cec102a637c47508eb903d638fc07f81978ae2065a0f5ceb902a637c476085711d423acc47c884b1086205485484191d7a18c408382e30b5e0cac4bf41d18d76064c8ae417b82f63b020cbc4e7271d05ee05e8eb882a73a8400b828d1d16054c74882cd057205ec36589fe82f73b0431886291d7a19a476141539d820a34745859105223acc750808f0d964984761856d0c52349c4bd88b9118622f484d88152202439475d80af056e09dc19282de827f1d3c3b0864481df012410c8227014203bc57d8a668147460418d402d814648f42af883301ca07c40fb81eb166202942b0923f009200e40a9819722fe006c03691f9005a0a0c0bd849901020742051c0a303e207dc0f581f9247a48fc0248039027e0a44146805522a21b3403b80c70a86065c2028319130d04fe05180c7009200e401683de814707e491e85610aba4d1491f80490072028c328928d009a44f405080a7027e067c13a82a1228243f45bd82af0dee123c51b916d0e8e1df41bc8565100e20444668fd51c163eec22e8fd0855f1b341c18717206a149c4ca42a180720124328913d251a028c050819f0da107e69a28049007207e40518651251a013489e80a1014e04fc0cf86d1247e48f42b08275030215ac2ae9141095a43f45bd82a10dee123c51b916d0e8e1df41bc8565100e204446684cf1116221c42388bf11c20ebc7df86711f850a8636683830e2e149c4ca90271c3a00944e742758a2a2fbc8b38a9d0e8e072a0fcc0c703e207dc0f581f9009200e4925802d032e0f7a12bc8411096210c84d87ad16b509460fc8736822723e47e0410da382023c87c9181053102f601280bc8093095c0598049022610440868c6313920b9c1288395071e106c4088ca319a2326c6388cc9195a15ec1a2870704e90126024822d043611d4963411380921d3c8e4874f01660434128821b0092152c63189c904ae0e541c784191022328c6688c9b18e21a146644049821a044c12b825104521d741ca838f0542127402484bd26261a4c2df88c905aa130c45a42a1822602cc4e48c630542326c6518c710d0a106c66442a184a23342089c2e701660dfc05989c904ae09441ca838f18c6043408988110e9e1d5c3998391072a334464d8cbb18e2328c38483450d0a2aec4a18abd0f7a29b2089c10d18c602cc4e4825704a2098413780f502260a8419184b085431d3c3ab873307220a846688c9b18e2328c384934285430b9c3ab874f0e660abc15087090e164e546f042af84c231dc6918cf3135a0a4459a42a1872a0e3c16b411385ce095c12882611976318c64682b90b7e03d41c9838f1ba231bc5a88113052236646849315080d095e3b0874f18d1094691f80b31509090636f82e9250108ce3c491a2835709240ab833f02da06aa054c2f5118901be054806e8463) (ReplayFast.packedGroup 6 0x311c0d08c1707ae2b7a003c2f50a5614b402c8af1168e06845908bb7108221d4242812f0246001c59641a1a47e0bd202cc57105ea00941db884110ea001491f82f50a5614b456f8c25090a04bc0918c03000f4f4402c9082800b15c401283b710961fc49b34003800a068485f88410416000c57788f915e1000e00280030341001600282f50422001c6d8849f17d5001e108800505ea001c568849f15ed001e5d980038416002c003840d0005084610582110612370a108c20b0a5e14b42948309042230cc1488d0f03220dfa108c20b061215fc5db83131082064485f8d0f06a20a3c632420b95e635441058bb2800742fc420821110a22174297852b000615441f6421193da3622003c00b0a5e14ac296841908262bcc56b80070aa2153c1f690b50781001e297852b0a5a000c18d83c3000e0fba105c85110ba07960058419081a0cc46ab404f881a002a002c04f10ee213c0028bb31aa1013e0028c75025e013c5e9410b987a2ef2027c2f515e6079466d40058a5e14ac296804f090a120c002810a809f14bc296887710f6213c42383c10786153c027410b8012154c4f383c28017082c005852f0a520ba2079c0f30e92042a105c46d0015079684293d100b30bd4297852b0a5a14a4250805883c30bd49e890850a5e14ac296852900b3127c97990d915d6118c569400b85ea078457b84a103c22bdc02c82f50a5614b429491ed15b2002c5629395093e2b7c5688bb7108221d42418485181e19240918ae3116242149e78d1721b24bcc575400b95da01640f08af700160bd4295852903ca13f444d8847176e48fc56f41e185ea082c568849b00160164015852b0a522bb40f084fd11364f32105c00b00b231d443c887b10ba2264423913515b214ac2948c8b15ae103c6428aec82171d1c114405995e611841b3800b068a2bcc1af8bd300b214bc295820b04221cf42948add038e0dac4a7851108de081c4cc820115ca0d944d3824d15860b6c1ce883b0f760da4085436b868a14a41b3852f17a616fc04689a716760da60c78d4486cf11b4579435f97a611b4297852908c2278c0f0852f0a52352c295850b15b90d16579800b06be0d1417a83d7167635449b3923f18210d163f390c1191634cc21b8d510a5e14a4236846f08162b941a28d5686bf34b45798d511766214442e8c8b1a6642fc45c858f081621c46ab41a1976606845ab400b97160e3c5c7836b06d22e641b38b6715b60bd4297852b0a5a0d7c1b68b6d176e21048608875181e120c2428b7d0ab2002c9e8871d07ea4bcc86c8b93086e2b4a1b6c36917320db45cf836716ce14ac296852927462df4607887710f6221c42384cb17521aec47c8b8305222c5a1afc38f171e2b6c0e98391076200941af439186d62e8c295852909e10e3e1c790bf1082214c43d836716ce0bd4295852d093e2e6424184850aa600141db438f97662ea21bfc313099a153c24a888486db2e7c0c0852d0a521334445884711222ea21b5c36716ce128417a412f8cae04bc245436986ce2d9c24f82f486cf2b6c2968529173e2e2c0178ba90ae20edc1848847171e222c266818f06bf0f5c58b4309861231521aeca3109990cc65f88d32864b00940178b1a862714bc2968529099a221444590bf108e0c4a17ac33105ea0e1c579832515dd0d56246891a86a314bc29683c8868b18a465343318a5e14ac294846d08c2222456e43258a5a14a435984cb2762224218dc52f0a5a216c860884f10820c4e02783c28613445c5d9430788324b24297852b0826112c51c83f30836476a17acacb0a5e14a423682e988c228ea0d0c52f0a5a2d82041c08300f6068211bc23703750abe2f885eb055d09962bc91e704c90b9e00b82cf1021086e140821a834b11ac14d404980920692171c049151d0b86024835e84e7012413942df80920d5216bc04906b90b5602489c0858701242e642bf80921eaa15dc0490a6d0abe024882e853b0124217410f8092043a08ac0490229016e024805a84e301241984267809209c2130c04904cd08be024822e844b0124112421d809208720cfc049033d01560248054846b0124549408b8092022a036c04900d908b616d845712c108a695c848d11b9088e59886b084372c7c474404b8092012a102d14923ad078e11a881e83b3054c1a041a180920924215413f8d324ae208bc01305de1822083c14b053103d62238fa71e7a3eac7ce8e551f1a3ea47b9859100560edc32785bb235503be2d9883281731abc03240af932e0db44b1405d80721092024c261017201740578c9f01de27245bc8a85193601245e1830727823342077c0b904c201740578c9f05ce03bc60d8b2881df0174173802b017209840578c9f0b220e4c1c7808f130e1aa463540af815e0a4402e89d8815f017413080b90b220b9c2b88393071e2ca4022837d265a22ba02ec7610e9e0174059804905764d143208395071e10a202ec0af01de02341ca805d18a61d843a78641071e204205fc68d1395017602e826104de0a54057c7570e9e1d741c780bf0ec21d3c04481f880bb02bc077808d00ba1d3c07a405d815e03bc114874f0eba04fc047847900ba1b3c4a640efa49e0982057c0b905ce0a4408b80af164e02f40328c94815f02bc13040b98eae0e443b0874f0eba0e541c780b919823244631922d0c8202fe05f81cc8173)))) (q (q (q (ReplayFast.packedGroup 6 0x4c14a814b0a4a37ec50e890300620bac33b814d0cfa4524023d0a3084500c67ce8fa91ee639540188046802700cc29280070b0a48fc00b87530e961d64024912503a637ec5d7818b229e041c14c800f0022004c16293cf063a08d4309817b130e040a019c7590092001c89280330a4a37ec33f834100aa48fc145914f175e004c4c140558a4a001c9838049224a19fc1a0868303e200cc28e8017084611040cc40338a4a001c983849103ea07bc00393c101c200cc14b8059101900ce24881f501c207bc0038049224a00cc02a826706920cd40c74059852e24dc11782a0809304b4062833300b202a40f780070a4a4f04124807b0c32203414b810d009101ee003812d018a016405481ef2782092407093070666203414b807b033a099a096c0590152001c9e080c5000e1c8c112871b011604b4199833f03ee44940ec412d867e0ccc0ce81730d4e167414b40c580b202a40fb81d50189043621f8444818b016405480ab94e20b52054c1570a4a12fc4d180832239016629281570325013e14b819d034612fc027405198aa00840af404f81060a5a003c525015217d400380c501520434027800701c20314892881100a2261402c40a980a2001c06280e1224a074c39b8b0706ea21b440880ab20ea02a2055c0070951014600380c5025e038489286f703a602ac0968737160e038c1ba886d05ee20440a7898700a2261c89581f503de157410e8944829f3e747d58e9313663e32096c0c5015604bc09687250e3e497c930800f020e0a2414c412d800e03d62c1912b040d02ae00380c5015603d4086d15706ea4b2410340f5800e02ac2c1812f268a497c5d78013102641d4876831d0fa21a7c2e480f48157001c097873722da0dd4055912b0ac200ec02790ed063a18240ba80a7095203d6289849881572ebc3a6831c800f031409780e1224a074c0c88811021a1cdc8b680e3000e0dd4055923d055a15844ea80f524020bac08140f5a47a15740f981ed1022087414c808f130e03d2055c10d01c204bc07180c5224a06444088a3d064e449408680e1025e038c06281911022001c39b8a3d05d6108c0f981ed025a02ac0b8412d825e03140868737029e038407191250322204491380fa822b1014304410d825a4e540628115245a043409785c715f6053e171829a825b04340c8812f01c2120433186c90176053c0aa8140822b064406280e10229043607080c50322043408ac6e922ae0dd446792c90b960ad412480ba821b17dc2f780c5245a03848928191102204bc0ab815b272a04344e1841908160a548fc86cd20ea02ec581872503da07cc38f8114821b038428e85e4818b04340968525025e0314583818503420b320c2c12f0a4a04340628737025a454c32d81f70845043609682490a4a07148ab8375054e06a41018c49244d031606281a7018a04b41248525025e1d643a587530cc607840fb81ed029e0554165917f030a067c0868a23127d0786292812d025e074c028804f002e4d144c288c4834f04b4097842103430b3c13f822701d2023c0d340c5825a092429285cb07e64b5c06291e2825b149409781a10e962c1c30986630352078494188ff04fa04b49ca829483c304bc0d08b0f034204bc00b91250dee261c7d581a59f463e744bc8fa6834314940d281a103c2290c2f041e1834a17d40d041a98dd22c120d2c525025e4a1413e916d09020dd421040e38ef6038a0d0c1a503420dd429181f70a4a108c8a98621059d06960d083750a4a1084140858903420dd4210827f0bee09cc310829c834304bc29280e10e6e120436480ba83272ebc12481a90402088404141918bea0e84436412f825e20c20c7c0c714e2125a0afc0450b22095a097c00b025e2ae40ab800b148a07b40f983750a4a2c1c097800701c2449428e8341084610948a9818f0b0e21b40af8035051e0b8c1798afb094620441eb83fb080213544b7860b1539063e1a0803d247a0a2c2b084a313aa09ac19083fb2755057e0af805b052d057e0d2893700da02ac21d412f950e057a085c065063d01660e988c4809f41d4409400b81c20192003c1f704a10016169892c8007002c001810b000e370c0028c2a8007001c5a68007000635ac1eb838680173514003c007025e002c17a93c11865001e097804f16ae001c02c818f041504be027800700b204bc0c7810b188e2c82085c00b27820bd2027c0070216013c56f8aef052204bc0c88ae0825f001c02c802f0a5a14a49d9913e821701640278c4715dd013e1eb800300b2013c60b8c471ae1013e001804f1682001c02c802f0a5a14a41488cf903220d72027c003158e001c02c802f001614b4294818f099a221444590c1108e0edc2bb8d75060e013c63f85c31ac101660018d2d15e60f5c59d81e5000e063c29685291926217a003c00717a6001c17a849f00b22bcc69f81e510be21ec09781e119b50166005841715e5001e17a8007093e2bdc236800317ae341c003835508c22bda003c003000e2bdc5eb83d7000e2fac0038b1b064a2f8402c810b03262f2a085c2f50a5614b447c8841213621d4242812f02462f1c8418301061a042a003c1a1000e0bd46d88aef09422edc4208875025e0784675420b8a5a14a49d98bb680b314b429480590999068600381a118650166295852d110a222c43a8847103a120a003c003000e) (ReplayFast.packedGroup 6 0xeac10b82150b8a1e042af86e501e6022c34783d1093600fc37940318e56005c0198373065a0cec00386af008e454c111842305564a3401883df05f21292023c0170e360b341408131002e0b341458339051e100c19d832d0646011c2068a8a808f1abc4928017059a0a0435791c10bca001c4de86f7056e17142d9804701fe02dc19e804f0c524f64712404f9bfe484c71340479206011c0278e4b242639a2027c6290bce392441c8e52808f22ec0278046823f19ac366411794320b6c510410f84322fb201bc037007a06b2000c3e300023a5c7dc802f1f8e3f242b889c305223e84042811680030f8c4e18fc71f920a447d0810f051a3d047dc8c4f1172426c08f800104f60c0418190851f25047e7e389c305223e841468f411f923ee462788c11092047c1d98fca821f270c1488fc9021e3f3208fd395138504662be86b7262e070a08bc28d1e81043e7d0866b0d9a4dea042c34b24de44fa03ec07d010a0fc2085c9d500be101203bc10f052a042c70a80770c7d043e0858e15051a2642085d0110216404c7d180bd1fed042e03383e300ce3fdc20c8e5d14c2065a083c6890daa19b43b38049195d03ee32583a881e71ae499f86e300460aa2077c50301e5023613883de80af09640328ab52416145412c846d049e015c36683ad17ea023202bc0570532015c3ce829480af482c02b846d051a0f8a02bc46d0536015c0778567086a1e1495b40ef8b021c04239854d0f1208cc130917308f6085c32f87d0811b0e0c05d40898f06464c30785ed01121e0c0fc842c80f33a4c03c8e3d1d4a02340878def01fe065c757408d9d4a3ac42bb80791c7a00ac1db8843108a42a48808eaf0c521f1203ccea5011a3ac403c80fb1bdd01e603c81071d55023603c84191d5501e675280791d5e18c4749407981de37bc0468eb1242639fc14680791d5d03be04680fb1d6102360468e3d268a042a046ceaf01de043c0468eb081df37bc0808196811b02346f780bd1d2502362ec808d089e3a4c32189c680f33a943138e890b2201e40ee8e3c80f33a242c88ea50c4e3a4c03c87db117a0adc15c91011d1e03bc5b8410f9d4a4984085d2131cfd041e75783d71d4e163c7528eb1020e38f4749862900f222f4880817f081a3aa2083ceaf0b1e44d442190a900f23a4a07dce93017a3aba07ac1ab070503b615784d881d3193c4be40e1947e25cc1958a28814743b41ea859b014503360a087028197023c13b829a814b033406381170035013e73a84ff1c8d011e6f48df905fe38c2021c717259e292a018c0a52575008e395871d0e56008c1b987ce8047001c01886830cbe04f439587230e521c6c9dd80472782008c0218089040a00cc0d98881020e0a4c8518315021e1072023d21d000e0de417793bb0d061cac394804f247a011c31d86a507fa1d8a023c0310d06013c91e826d0cbe1ca43918509000e1cac38d8033260e06cc2e0804720ee0de416f8d5304b9013e01886830e561c8c394871b0cbe010c019930722e606cc4408047820e011a021c311062e0a4a018c0310e520234011872b0f9e1a0c38e80070e360bbc4268111094a108c20092a50e8a4462018c729011a1cac011871d0062108a011c0230e561a0c0f840238d06197c00380430ca20bec026837306a64f0409e87230e361bdc065840d009e1d8c9468399033600e40e680a1033e47cc4ee81eb0b661bf40708edd1f82008c13240e1804a484c25b40cb8d06197c003865105f6013439587230e36107431a80cb0e7228041ee40cb85860fe41ee40318e461c6c0a583170061013e341865f000e010c32882fb009a0dcc1a993c1027a10343b18033260e06cc236804f01960a52027c30d0272013c13340cb97f60c3c12e8266809f196c12e4043800e197c32882fc8027484c774400ba12a29f2003c00700261c9c394800b247e03d2005c00700260384892804f0086002c065806501f5039e0258294819703a4027800700261ca439380e1224a147425f85f50832032c073811e81d3001c00987290e4e042c07480ed15f612fa085c04f0086001c98382ce809f038400380130e4e1ca4103907f009e055c0859125023104b614a829b00ae202a08cc11901f717d433f82e701f50466361875b0681013e003867b000e004c38c8721011609843948727040e042c8ab93d12102160489285690b320a54977804f0691042e00380130e521c9c84082070b0203842e581190cbe42142c982750c76166408541198026001c39487190e4221540ca8119260e022a08cc5cb0b021d6432c821b0b2504360ab91651346020e25f80828017387c00580128087001c00985810e521c643908727224a4b241f985cb101e215432f859305021a8c14a804f0681000e00180428207000c16340c580060a7a054c0030f1901ee001821280b3000c3cf405580061f7a024c003116500ce391871b0115004e0198013000e19fc07091250a3a012408c866b05d6015450482831076229c43480590d7a124c4b8892f149e255c5ba8469143e1a1c520817d179e43cc1dc8b3f147501662278b69278225ba02ac049000e19fc28e8a348067449400980e11bed004e009886c80630b0c2e24013800e004c30a86110b89004e0038013278200c40248033002e449407d403180661d6497840138066005c3a9874b0092001c89286f703a6)) (q (ReplayFast.packedGroup 6 0x3802036d12b0ac215749a286af0076348401693c1000e033c072813f000e02840268299082e2c1c8b68bc90512021c1258103062a1dfc03681ad04b9021e3c08087023904fe357800700a64d144d540e98bb603a2053c6270fad017620e8425014e12ac3fa84a300ba006c1e7825e801315c43dc8009115d04f605c8036825b11bc0964137856609b209ac1cb23de0132096c1110c85045e0e3813f02de085c622411586ae0dea088c11108de295a088c5ed01720064216829b011e044417580768223015c51a410f82c2058c3cd40f993c21592076c0ed07fd03ae38b81c51495033633d85668187405c7d28629203102c64f28a45149502b604a927317b5028e509881115360eb427a89fc811b1fe495691208117151408785468113035c16c869c810f001c53286510c65020641a82cc80fb261c1d686e080cf1b9c0e740659226264c22b814a80a7029c22f40478c061dbc31c4035848a2afa018c45521ad008e0188e00803302e4032900f0f0e1e2c045875f006a008c00c84aa806b0194807878b0116159c3a383a5006a055c1c0807d008e0d8c3ee808f0461011e040808f065d00d603283a5201e1e1c3c5808b0ebe159c3a486af04b60e64011803503f614fc4ea808700fe019c023844f0816014c3ee82ed133d011e3af8505107a0f640238609259a028a023c26f008d01960458215049a008c0469261015a289436680890b0201942b1811106de0e02056c08d04a6008c12680ad006b057401a87f4815b022c01192610ebe11bc066408d8046498401180190956129432e808b0b020234529821916020a54535870f0ebd0236237878b01f1022e00385d10f02403c1298023010e045a011c3e30116008c3f0841508ce1f84107408b80461f8412d851f0bde174463987810e3e403c903808d042e15a400384ab022e04dc0b5803d0455008e3c387e100ca098434c83e308c20f6a00cc019201e086404540198a3e1e2c529874b0e8e021c03f8035082a103c07583d9015a1c0c5138b0b08961ff400c8221044e4b1405885810046050a058c521026a2092056c41507b21e2c3a58749010e00d432d840f01d61abc28f911b08360f2c05685cb12aa02ec253813d074626bc17040ad843e12f424d80c311e248642f288ef0159022e807851f082a446c20780eb00fe085c1d38115025a48ac2b38a53010e00d41ec870301161d4425a86a5029e129a045c217042a103c20d8415011612f4272813d06b602c2096c6af082a1d6400b83d9112a04b42f9816b01f104b615f80c2822b0e9c20a840f0e821ff43ac8017057e1412075c787201e01fc10c83d90d9e219c48e40cd8e7e17cc3e1878b18ce0e0407c900f234604b410b82f10fd901963c385ce806b02e425085210a3e127420a840f019a1abc9ed807f006a0f6403287f314a62e22032d11b095a43649ca829526aa146c9ca86950ace02042f280650e7623bc2de8154818724ec000403580fe00d41e68b0b0892112c1e593950fe60a549aa80eb0abe030c30d82b08187030c30d811481871d243ac80c3201d03ae2b387dd01d604d40e483808187018c10b821901864ce2066c51f093a0564987825302a2403c3a4874b226e294c20a80cc829f062c37a812c827b0f4c0a7411b847e046c5404015827a2fda007c00f002a0a1c90741758c021dd462c41559fca484c7764037806e497a0a7c17715f9053648a937b09d1052e1a68a1480674c1c019413d906e47aa09dc8f724ea0b0209cc01b04fe13aa098d345235d0226044829a804b00943eb412f8cfe19e2011c0230d71045e28f81de8127085c09d404181260102076cb250479030e26984ba8113022421c40bd8ace294c483407d80fa44ba04bc46d000102161bd800706f101be2b8808480cb412c9098f1e807b00d46bb809702b200d401e829b00ca11ac29a881080cb00d401e829b02b6056404b801700720074354833500de0194076803e80cb0a5c137829b064626f438b838300ca484c0618a791221019614d8f031bea3be405e80651e09030e9098a791c2e40a44948927126a061c9ad82390b1a0c2a037c035007a0a6c19a829704de0c8c0ad89bd02b2025c0a2806f01861c5c1c18a888187005c0768a2f01861a1c0f181650f9101be03780890c55025e01e8035053613b408b8065012d045e08b86ed0061045e2768e00820f0fdc54e4103891e0e0a07fcf9f137e3dca074c10711590266327802b1006049c04c90e10f8203a43aa884103b61d9c0c181210206232a027c6af041101264d4921a806300fc19c832d06760c8c01880ff1426012450a8a050d5e28443468925146a0e148b789ca8093285c15b8a150ed219bc5028a11133e011c4b6838b0d1a03240278d430b22227c311909f0dae012207fc6af089e179454580f081e7001c40240c3822e249a037cd5b12f5013e26480c9114623b40618a0480631abc0328030807f1abc6fb40318d5e00c400b886d1bed00c63c08031017200fc140828b0b0e1eda023c96d140a2854508855b142500fe3c08017006202e43f582cd05a2195403740318f02005c11280310e5216041d587eb04320a044a54031802e0cec62e8781065a001c357803107561fac10c828f05160b3c01f86512106178c2e9851f249100fe00b87810756086416787eb050200fc15585c4807f005c3c087eb0502) (ReplayFast.packedGroup 6 0x5e065812d003a005c0148081009e00dc01c8001011e251413f865b00f2286c95e85270b4e02c201cc8fd005100de0148081000e0de400e80170cb600f40a89219054e04e2014c03f25f6007400b808f0cb6286c01e8157059e0e0c1c082a7035d007600b801d04aa094c12480010852018402d886d011e06b414d8383247e1c5c293401d811e286c89781ad05360a640b8821d007a1574136400b88ae002c084401b88ae284a00cc0570001002622b8a5f14f9000600e80010012044405c80cd01cd002600c80010bde02e428f85f700fa0074004811109461fd400d829b052a023c2cc859d0576014200dc9850dee1b8c2b483bd0c9219844b789150cea237c47288e7024221243f883af1dba3e747c7811904d23824099802900fe023c42683011cae024c00d401d8002044405c801d0002002409e811100a21cb458c401d819a012c41e400180fa007400481110ebe106400080370072019420d87f50826044420c856707b20f2c0a08a9d0ea601b201bc111083600243af84aa803b002400e800100320024088875f0ace02e403283d90796010c290871707063eb40289213006e3b6a021c107083d0076088875f017210542559395029a28f2004c1110172176435486cd024a19fc0668a530bf21f7441e8079041a00642d9826f0f26010c91f93450c7e09b41f19141003a113c20a84ad066e0b4c3b2807d12d202140e984d706f60d0c0048fb71f7e3eec7048f75013e133c442888d111642dc3d688bf054a01cc40485ae8013273c7e88e990012382a042c3830e2e25947d740438222006401f80b905361b3433f8111107a1e4c00c80cd14a6083409287dd05ae1aa40218b2517d20dec0e985210e3a1a6c05280bd07ae02147208ee71dba257476f408585ba484c4cd80dd1f6d010e00c811105ae010c39a40818f02456203ec111003200fa03cc65b011e48fc14d4055871a035c02a407794222d544fb407580263f0200dc6af003501b6357813480471abc01140658d5e1792016c6af00590186357853280b71abc17240538d5e3802028c6af017501363578924807712b48a0401b818e097411740038d5e44ac00d8291009a01941968561268a00b49e0836500763f6c7ee8e0d1f7e3a74036800303fa3e5c32882fa8077006c032832d00a21bdc026828b052244ac2b093452782111c357802d0076016c0e980cf0ca2014c1c0809105f60d0c030807700ea3a5479f8f851f1e164415e4077875e210485b812100ee01e432788cb1d0e3a342c883a880f33e448998f7080ef3a7c4658f9880c301847e18e111e9206dc0178c55008a26da02dc01b00ca0cb4026828b05220c8c9a293c1088e1abc01686d100ee01e42c880611f8638441be8c5510e6016c4204079851644ac2b09345005a01dc2c88079075e21cc3ea88490cda1f8c2ed8e9f04c60ed409182fa80f301e403a40658dee013400d828b05224d149e084470d5e00b41c1893d03a601b403b806500ea3f0c03cc7051f7901de7a38f490e0a3d12036cfdb1fba1c147eb4065875e212442083230b2221cc3ea805b0cda1f8c2ed8e9f1c1e00bc0af405b80c23f7c7088ccf095e187c0744051809a006c14582912256157c9a293c1088e1abc016803b1b16039409b864703a6098c48b89f10e0a01847ee8fc300a23d22026c6af005a00ec9e0804d0c8e12aa026c0170262006c14586af059a380200dd12b0ac2157c2ae93450d5e00b409893c1003601e402d8a131b66105c20680c300ee01b403e8ffb200600bc5e88841216e43040408f7d102e019415b82b9000e45b44918f4f009a021c1444081826200ec3578d8b01e6039203ecc511ff210f48004077a03e314480e406d8dee1abc9a2801b00b604c45098db3082e00ec20680c3005a01e4895855f0e0a3fec801802f17a2210485b90c100ca3df46c58df680cb205c9a682b70145016e357802d003601e4895855f268a04c401d93c11f523eac7ce802f00b60eb46c5806500a60ecc42090c101fe109c0d28a73082e179400040659f3a3eac03c81d303fa0dc453989b30e9a3e3202dc01b1f3a1abc01693c11f564d147d48fa700f2111c01d836500b6381c8888003108e3e3444d81371ee616ec03281d3000e07f42578a731f4a177c280862710fa2a52032d34500363ea401d86af005a4f04042834300b63e741b280791f56381c0018f8d026e3dcc2dd84472222210c854884711a2210486090b7053209bc0178fa70706033c02986f7012203fc1428671054a189435585a301f6037a02dc6af005a006c03c8f9d005e4f047d593451f523e9c1468f3d014e000420b8a7312f201da00dc01b051a44ac2af813100761abc02d80651b16020470040658036016c35a8017051a04c401d86af13e620441938137063213aa02dd3c10d9a4f044b5401ba25615849a286af007600b409893c101660d94036807d00360e0c06780e5070212ac20b800100ca142c02d4065868e03e202dc3ad00b63f7450a86b70291016e02d862726f6250448c8aaf142a2aa4377823680b74dec7ef401b818e4f04357803b026200b40fe82991a4207d402d8a750036019435793c1007601b414c8d21010a028413e817905de1ea408a836281431b344c3407d814207f40638a751bee01964e683ad06e2460c3a4810300ca01f2081c74d0c11028600b80cf1792))) (q (q (ReplayFast.packedGroup 6 0x223c26f800b06ca1dd401f89f708fa1b6438691eb0026192423f8a0d226e43643a887a1054e0022009c5db00721dd43f287e30f5a218400992c1006a034c8524013a2422294849889f10ca091405b8c15167e2d7c018400b8db21c344ba8ab318b644e401381290bb619b48df400794220134011800522422284471889f111e003c5048157000e285c36c800b06ca0dc489c8a070cd606fc2908b388017003c50492fb001e0ce45044005800a002c00387128017009400f8005002601340118a11156e2b0402480b306c2002c06880aa804b007c00cc00f0031007e002800f14120934972896d09e6003c5048a1100461dd400a8a15146a075c06488a311da007c191832d140a059405f8a690cd6138a00fc005001e28241bb871317821d1c8c14013801e28240118015002e004c01089cd15f10016279800f1412008c00a8a11000226f457f84f70f02283c01686e70d1e001400b801315f20082002c067000a00260078a0904a60ce48d440058002003c5048781005a23640268023002a28444b68a3503ae002400289f6801f0134011801500020e5c16d802515ce007c00780ed15fd003e00f84f3072e008c02682db002a0094573896d1422003c191887d098a013c50681170e25003e00f84f3072e008c02682db002a0094573896d142200040208713022e2834262839b045a00243178365149627dc34d800f138a0294840401f872e008c02682db002a0094573896d1422307c482801f00ae0c8c003862f13ee292c34d800f04fa2684178803302b6219c0854033942200944b683970046013416d801515ce007c4fb89050c5e1a6c19189c5042e003c60f8057000e292c0758365014a07fa012c023009a0b6c1cb8015142200040128c1f120a007c1b2832313ee00cc02b871708ee0c9c403827d0eb20f4402f8863020a41da019c3230065009650884f3006e009450784f7137a05b40ab808315d100962798025000200dc39b866b249200f450a8397142201341228023002a486c55b8a0d06c22524116832708ee201c62b4037807a0e5c026802314220d94116836102e600dc4de837909ee07045074025807a01340118a110e262bfc0248ab706c2009201ec4f3072e000419f80410e262bfc07a8ab6803f284401180151412091c61b889f221a0adc00f890506460134301926d011100e62d185ff047500ce290810c805f03643ba808d23a600d2002c0330d060012016c67f11b100ae0008002803716942d180508033259c5044015803600540258a14802b013400d8039002a482c22a876f089e2d64022824305b600b426085150032022c0d883b900ba02cc335802b005e00f44e98743154900be05789630376265a015c02b005e1dcc5504045889e00ee88d8a088073145400a8455152e1aa4227929d14de28244c580e105b6131c2348167089a29da00ad20b08aa113c0f38a9f2236282491082db13a200540778a98802b00643a1928f002900be54c898f03ce131c550402d889e4882015c32b131d00961b2822c803704b400d4023825a284a010c12d00a5007e0968428802704b401140039f82004c00f8e0f051a3f4c7a3801f1c1e000c0168e591f8200ac148806b1f51007e03a80210516007c7d440219e8e000c03a802d1cb23f6c7e0880100b24d5a00fc01f1fb61aec7e9401f804a3f7c0018075005a396400f8fc11fb600847d48c6b0aae0272012c075247e000a010c0751f82000c0168e59003e3f6c1458a591e8d000e7ed805b100200bc7e0803b1d3e383c01090df1082212c84d87f126ce3ba4001828b1e8e011452c8c3d1a86016497a8301056e035c72c818900c21ea4062878f01363dda001c801005e3f0474f90df10961fc470780251fbe4d9c774884711a2331c0328039189639640018fb2804b19ac400802f1f823a7c86f884b0f5a210484d805b00760c8c7078021198e018c774806d1e8e011452c8025187a350c02c8b0d00e21dbc180868d056e035c72c81830312018435f87a90f1e23cc7bb809b00f501b601d806305163ba2031d2131f81016e0178e0f00c63ba402d936680c700ec145806280cb00e404c4063900200bc7e08e0f26ae3d1a030c129024e3f3c3ff8f9880773f4c0178e0f1d3e3ea4010803b1e8e0c143d6884b00c100ee0328fc51f523a7c7e0802f1c1e167c031818d00423f6c35d803b139d01967ed8e9f005e383c7d4802110020742017cfd31f823a7c01780651f52484c774828d1e8e01ae0378fda80cb0a440094061907e3f0202dc7ef1092044a02cc59101ee03f4080801f008a331c4008fc118d644443eb88af0ede210484d8c3d04f2059495888d511b6208403d8a2b0256352202bc36500ad013e33f804e80af00a438b40098c06035c1c6824511d600243bb86fb0016227c455806900d6443489388f70b76025402c81bd00ae1eba02cc0a900b230f408787fa80af035c02b4051808a014202bc1b9036a04ea028c5bb012a007c03889b10f461e9c85b88ad01820904151404f803200a44a98a7e8097113c164404389f6448445088e30fa6227c41388ab08ae1dac1c489a5069e06e40f486db12b602d4388864f0f2e015402c80d50159006e508801b0099010633f80e2807f05a42a0403d8656046a01cc02f01b500de0ab8152805300641ff401d804e010200bc017017246bc00b8339007d) (ReplayFast.packedGroup 4 0x227c886800f141224ac19683c713ee008494a4007804628440268003000200140078a09002a02244cf892b13ed00060008365001e2aac50440018002285c0048007137a1aa4001896d142201340118005224222843e9889f104e09140058a0f0022281c1a78a5b024e07a401380428023142c001896d009a008c50881c123ba476c5068a0b07ca13140ba400b8bb6177489088a111c61f4c44f888f10ca25d455986d909be47ac0138147016a44e447d864d11be430443a88ad0f1e429424383bf167d000600389bd142201340118005224222843e9889f111e003c5048001025e19fc0148a0f0a1e0d944ba8a07028a06fc28f8b38801328440268023000a44840078a091142238c555833b06ca047c38a4007801e273450440038032001c0018a0f002e00140268023002a284400080090a1a00bc0054009800e003c0048a088017477c505400984a60ce48d49207011e286c04092fb00221d2c1ac82ce800f005c50a802b030228440268023000a448445288d7113e209c886801513ee01dc3018089224e23dc00d80468007003c5048a15000e000c3c09206800728440118015002e00144de80390302013489088a111c61f4c44f888f048a000450b84df001622a40018a11009a09140118015000a448445087d311c6060400b8039113e)) (q (ReplayFast.packedGroup 2 0x1340008023002a0b6c04b400180460054508804d000a448444f8865000625b40008a15001a00245028b0904de001c15b879501e22cfc505400780460054001896d000a28440008a15001228141948a350a7a0594026800700d24484455824513ee01dc00e80548013008c508804d000600040eb80052242) (ReplayFast.packedGroup 0 0x423680010076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29118 : (runProg 6 (evenMask 217) (s29118,get4 s29118 0) p29118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h86 h88 h90 h100 h102 h106 h108 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4257 u22 22) u26 26) u86 86) u90 90)
  have u81 := (R (R (R (R Z4258 u22 22) u26 26) u86 86) u90 90)
  have u33 := (R (R (R (R Z4259 u22 22) u26 26) u86 86) u90 90)
  have u97 := (R (R (R (R Z4260 u22 22) u26 26) u86 86) u90 90)
  have u84 := (R (R (R (R (R Z5194 u20 20) u22 22) u26 26) u86 86) u90 90)
  have good : Claims4 f s29118 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R Z7664 u116 116),(R u1 Z3 1)⟩,⟨Z719,(R (R Z5325 u22 22) u86 86),Z719,Z719⟩,⟨(R u102 Z1907 102),Z6182,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u63 Z2814 63),Z6768,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u84 Z179 84),Z3722,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z950 84),(R (R Z5509 u26 26) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2096,Z6316,Z2096,Z2096⟩,⟨(R u106 Z3005 106),(R Z7050 u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z366,Z3878,Z366,Z366⟩,⟨Z1341,Z5870,Z1341,Z1341⟩,⟨(R (R Z2374 u38 38) u42 42),Z6468,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3191,(R Z7243 u108 108),Z3191,Z3191⟩⟩,⟨⟨Z565,Z4960,Z565,Z565⟩,⟨(R (R Z1551 u86 86) u90 90),Z6054,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2572 113),(R Z6611 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3294 127),(R Z7441 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R Z7689 u98 98),(R u1 Z37 1)⟩,⟨(R u79 Z748 79),(R (R Z5349 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R Z1973 u98 98) 102),Z6207,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,⟨Z2865,Z6837,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5572 u26 26) u90 90),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2181 106),(R Z6356 u88 88),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3061 127),(R Z7094 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4767,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1393,Z5963,Z1393,Z1393⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6520,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3214,(R Z7273 u108 108),Z3214,Z3214⟩⟩,⟨⟨Z603,Z5010,Z603,Z603⟩,⟨Z1644,(R Z6084 u108 108),Z1644,Z1644⟩,⟨(R Z2645 u116 116),(R Z6644 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3328,(R Z7505 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z7732,Z88⟩,⟨(R u15 Z765 15),(R (R Z5404 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2015,Z6232,Z2015,Z2015⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6903 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3799,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1153,Z5727,Z1153,Z1153⟩,⟨Z2241,(R (R Z6390 u88 88) u116 116),Z2241,Z2241⟩,⟨Z3096,(R Z7171 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4823 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1443 u90 90),Z5995,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2478,(R Z6548 u98 98),Z2478,Z2478⟩,⟨(R u63 Z3242 63),(R Z7313 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5084 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6112,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u49 Z2718 49),(R (R Z6678 u108 108) u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3413,(R (R Z7529 u88 88) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R (R Z7766 u98 98) u116 116),(R u65 Z129 65)⟩,⟨(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R Z5428 u26 26) u90 90),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z885 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u102 (R u100 Z2057 100) 102),Z6280,(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u113 Z2952 113),(R Z6982 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3843,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1205 u20 20) u22 22),Z5830,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2319,Z6423,Z2319,Z2319⟩,⟨(R u63 Z3140 63),(R Z7208 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4905 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1497,Z6027,Z1497,Z1497⟩,⟨(R u113 Z2527 113),Z6571,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R Z7360 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,Z5167,Z689,Z689⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6147,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R Z2775 u22 22),Z6710,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3464,(R Z7573 u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,Z7671,(R u1 Z9 1)⟩,⟨Z723,(R (R (R (R Z5329 u22 22) u26 26) u86 86) u90 90),Z723,Z723⟩,⟨(R u102 Z1952 102),Z6188,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2834 127),(R (R Z6796 u88 88) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u84 Z184 84),Z3727,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z969 u81 81),(R (R Z5519 u26 26) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z6330 u108 108),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u63 Z3019 63),Z7056,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z377,Z3882,Z377,Z377⟩,⟨Z1364,(R Z5915 u98 98),Z1364,Z1364⟩,⟨Z2378,Z6478,Z2378,Z2378⟩,⟨Z3196,(R Z7253 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z576,(R (R Z4968 u26 26) u90 90),Z576,Z576⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6062 u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6623,Z2594,Z2594⟩,⟨(R u127 Z3298 127),(R Z7451 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R (R Z7694 u98 98) u116 116),(R u1 Z41 1)⟩,⟨(R u79 Z752 79),(R (R Z5365 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1978,(R Z6214 u108 108),Z1978,Z1978⟩,⟨Z2872,Z6861,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1064,(R (R Z5578 u26 26) u90 90),Z1064,Z1064⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R Z6364 u88 88) u98 98),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3071,Z7110,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4788 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R Z5974 u88 88),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6532,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3221,Z7277,Z3221,Z3221⟩⟩,⟨⟨(R Z613 u108 108),Z5034,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1655,(R Z6091 u116 116),Z1655,Z1655⟩,⟨(R Z2669 u20 20),Z6652,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3355,(R Z7510 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R Z7746 u98 98),(R u1 Z100 1)⟩,⟨(R u79 Z785 79),(R (R Z5409 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2025,(R Z6240 u88 88),Z2025,Z2025⟩,⟨Z2912,(R Z6914 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z284,Z3813,Z284,Z284⟩,⟨Z1174,Z5740,Z1174,Z1174⟩,⟨Z2261,(R Z6394 u88 88),Z2261,Z2261⟩,⟨(R Z3119 u116 116),Z7184,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z481 u42 42),Z4857,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1464,Z6008,Z1464,Z1464⟩,⟨(R Z2503 u108 108),(R Z6554 u98 98),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3249 127),(R Z7319 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5088 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1791 u33 33),Z6120,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2732 113),(R Z6683 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3432,(R (R Z7549 u88 88) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z146,Z3686,(R Z7826 u108 108),Z146⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z5439,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u100 Z2061 100),Z6286,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2961,(R Z6999 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1254,Z5835,Z1254,Z1254⟩,⟨Z2342,Z6436,Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z7213 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4920,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1504,Z6032,Z1504,Z1504⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6580,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 Z3266 63),Z7393,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z695,Z5179,Z695,Z695⟩,⟨Z1886,Z6156,Z1886,Z1886⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6726 u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3489,Z7611,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R (R Z7679 u108 108) u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z739 15),(R (R (R (R Z5336 u22 22) u26 26) u86 86) u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1959 102),(R Z6195 u98 98),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2846 127),(R Z6805 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z194,Z3735,Z194,Z194⟩,⟨(R u84 Z1010 84),(R (R Z5539 u26 26) u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u106 Z2113 106),(R Z6338 u116 116),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3036 63),Z7081,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z390,(R (R Z4735 u22 22) u86 86),Z390,Z390⟩,⟨Z1371,(R Z5942 u116 116),Z1371,Z1371⟩,⟨(R u102 Z2383 102),(R Z6484 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3200,Z7261,Z3200,Z3200⟩⟩,⟨⟨Z581,(R (R Z4975 u26 26) u90 90),Z581,Z581⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6068,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6631,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,(R Z7493 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,(R Z7715 u116 116),(R u1 Z45 1)⟩,⟨(R u79 Z757 79),(R (R Z5370 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1998,(R Z6222 u116 116),Z1998,Z1998⟩,⟨Z2878,(R Z6876 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z244,Z3769,Z244,Z244⟩,⟨(R (R Z1072 u81 81) u86 86),Z5605,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2212,(R Z6376 u88 88),Z2212,Z2212⟩,⟨Z3082,Z7116,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4796 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1427,Z5982,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6538 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3225,(R (R Z7284 u108 108) u116 116),Z3225,Z3225⟩⟩,⟨⟨(R Z617 u108 108),Z5049,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),Z6098,(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6663 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3373,(R (R Z7519 u88 88) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3645,(R Z7752 u98 98),(R u1 Z104 1)⟩,⟨(R u79 Z789 79),(R (R Z5413 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2038,Z6250,Z2038,Z2038⟩,⟨(R u49 Z2926 49),Z6930,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨(R Z1180 u88 88),Z5750,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,(R Z6398 u88 88),Z2295,Z2295⟩,⟨(R (R Z3123 u108 108) u116 116),Z7198,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u106 Z489 106),Z4880,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1471,Z6014,Z1471,Z1471⟩,⟨(R u49 Z2510 49),(R (R Z6559 u98 98) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R Z7343 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5107 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1799 100),(R Z6130 u98 98),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2743 113),(R Z6690 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3451,(R (R (R Z7558 u88 88) u108 108) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3691,(R Z7850 u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨Z934,Z5460,Z934,Z934⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z6294 u88 88),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R Z2986 u42 42),Z7020,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),Z3862,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1274,Z5856,Z1274,Z1274⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z7226,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4941 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1529,Z6038,Z1529,Z1529⟩,⟨(R u49 Z2544 49),(R Z6591 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),(R Z7398 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z708,Z5188,Z708,Z708⟩,⟨(R (R Z1894 u33 33) u38 38),Z6167,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2790,Z6747,Z2790,Z2790⟩,⟨Z3496,(R Z7640 u116 116),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3555,Z7683,(R u65 Z28 65)⟩,⟨(R u79 Z744 79),(R (R Z5341 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1966 102),Z6200,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 Z2852 127),Z6831,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3745,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R Z5561 u26 26) u90 90),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R Z2135 u97 97),Z6348,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3050 127),(R (R Z7090 u88 88) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z401,(R (R Z4754 u26 26) u90 90),Z401,Z401⟩,⟨Z1388,Z5956,Z1388,Z1388⟩,⟨(R u102 Z2388 102),(R Z6496 u98 98),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3208,Z7268,Z3208,Z3208⟩⟩,⟨⟨Z593,Z4988,Z593,Z593⟩,⟨Z1617,Z6079,Z1617,Z1617⟩,⟨(R u113 Z2633 113),Z6638,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,(R Z7499 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R Z7726 u108 108),(R u65 Z66 65)⟩,⟨(R u15 Z761 15),(R (R Z5392 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2006,Z6227,Z2006,Z2006⟩,⟨Z2884,(R Z6882 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R Z268 u22 22),Z3793,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1130,Z5700,Z1130,Z1130⟩,⟨(R Z2236 u108 108),(R (R Z6384 u88 88) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3088,(R Z7136 u98 98),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z446 65),Z4809,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1437 84),(R Z5990 u98 98),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2454,(R Z6543 u98 98),Z2454,Z2454⟩,⟨Z3229,(R Z7290 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z621 15),Z5053,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1765,Z6104,Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z6672,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3395,(R (R Z7524 u88 88) u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R (R Z7761 u98 98) u108 108),(R u65 Z118 65)⟩,⟨(R u79 Z793 79),(R (R Z5417 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6264,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),(R Z6957 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1192,Z5826,Z1192,Z1192⟩,⟨Z2312,(R Z6410 u98 98),Z2312,Z2312⟩,⟨(R u63 Z3127 63),(R Z7203 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4891,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1481,(R Z6020 u116 116),Z1481,Z1481⟩,⟨(R u49 Z2518 49),(R Z6564 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R Z7350 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z679,(R (R Z5112 u26 26) u90 90),Z679,Z679⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),Z6136,(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u108 108) u116 116)⟩,⟨Z2753,(R Z6703 u116 116),Z2753,Z2753⟩,⟨Z3458,(R Z7563 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3701,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R Z940 u17 17) u20 20),Z5497,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u100 Z2073 100),(R Z6310 u98 98),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u106 Z2994 106),(R Z7035 u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z356,Z3868,Z356,Z356⟩,⟨(R (R Z1283 u81 81) u90 90),Z5861,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2358,Z6459,Z2358,Z2358⟩,⟨Z3182,(R Z7238 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4948 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6046 u88 88),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2548 49),Z6599,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3274 63),Z7422,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z715,(R (R Z5315 u22 22) u86 86),Z715,Z715⟩,⟨(R u102 Z1900 102),Z6174,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2801 u86 86),(R Z6759 u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3503,(R (R Z7649 u98 98) u116 116),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,Z7665,(R u1 Z4 1)⟩,⟨Z720,(R (R Z5326 u22 22) u86 86),Z720,Z720⟩,⟨Z1911,Z6183,Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6777,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u84 Z181 84),Z3724,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z951 84),(R (R Z5510 u26 26) u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z2104 u33 33) u42 42),Z6320,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u106 Z3008 106),Z7051,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z369,Z3879,Z369,Z369⟩,⟨Z1343,Z5871,Z1343,Z1343⟩,⟨(R u106 Z2375 106),Z6472,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3192,(R Z7245 u116 116),Z3192,Z3192⟩⟩,⟨⟨Z567,Z4962,Z567,Z567⟩,⟨(R (R Z1552 u86 86) u90 90),Z6055,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2574 113),(R Z6612 u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3295 127),Z7443,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,(R Z7690 u98 98),(R u1 Z38 1)⟩,⟨(R u79 Z749 79),(R (R Z5350 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6208,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨Z2866,Z6838,Z2866,Z2866⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5573 u26 26) u90 90),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6358 u88 88),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R u127 Z3062 127),Z7106,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R (R Z4784 u22 22) u86 86),Z406,Z406⟩,⟨Z1394,Z5964,Z1394,Z1394⟩,⟨(R u106 Z2393 106),(R Z6522 u116 116),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3216,Z7274,Z3216,Z3216⟩⟩,⟨⟨Z605,Z5030,Z605,Z605⟩,⟨Z1648,Z6087,Z1648,Z1648⟩,⟨Z2652,Z6645,Z2652,Z2652⟩,⟨Z3351,(R (R Z7507 u88 88) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R (R Z7738 u98 98) u116 116),(R u1 Z89 1)⟩,⟨(R u15 Z766 15),(R (R Z5405 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2016,Z6234,Z2016,Z2016⟩,⟨(R (R Z2908 u88 88) u116 116),Z6906,(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3800,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1154,Z5728,Z1154,Z1154⟩,⟨Z2248,(R (R Z6391 u88 88) u116 116),Z2248,Z2248⟩,⟨Z3101,Z7172,Z3101,Z3101⟩⟩,⟨⟨Z455,Z4848,Z455,Z455⟩,⟨Z1447,Z5996,Z1447,Z1447⟩,⟨Z2479,(R (R Z6550 u98 98) u108 108),Z2479,Z2479⟩,⟨(R u63 Z3244 63),(R (R Z7315 u88 88) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5085 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6114 u88 88),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z6679 u108 108) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3417,(R (R Z7530 u88 88) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R (R Z7767 u98 98) u116 116),(R u65 Z130 65)⟩,⟨(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R Z5430 u26 26) u90 90),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26),(R (R (R (R Z886 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u102 Z2058 102),(R Z6282 u116 116),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2955 113),Z6984,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1208 u20 20) u22 22),Z5831,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2326,Z6424,Z2326,Z2326⟩,⟨(R u127 Z3151 127),(R (R Z7210 u88 88) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4907 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1499,Z6028,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6572,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),Z7375,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z690,Z5168,Z690,Z690⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),Z6148,(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u108 108) u116 116)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6712,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3465,Z7577,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,Z7672,(R u1 Z12 1)⟩,⟨(R u15 Z730 15),(R (R (R (R Z5332 u22 22) u26 26) u86 86) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1953 102),Z6190,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u127 Z2837 127),(R (R Z6801 u88 88) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u100 Z185 100),Z3729,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z998 84),(R (R Z5521 u26 26) u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2109 u33 33),(R Z6332 u108 108),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u63 Z3024 63),Z7067,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z378,Z3884,Z378,Z378⟩,⟨Z1366,(R Z5934 u108 108),Z1366,Z1366⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6480,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3197,(R (R Z7254 u98 98) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z578,(R (R Z4971 u26 26) u90 90),Z578,Z578⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6063 u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z6624,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3299 127),Z7472,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R Z7695 u98 98),(R u1 Z42 1)⟩,⟨(R u79 Z753 79),(R (R Z5367 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1980,(R Z6215 u108 108),Z1980,Z1980⟩,⟨Z2874,(R Z6866 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1065,(R (R Z5581 u26 26) u90 90),Z1065,Z1065⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z6368 u88 88),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3073,Z7111,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4791 u22 22) u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1413,(R Z5976 u88 88),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6534 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,(R Z7280 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R Z614 u108 108),Z5042,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1656 u88 88),(R Z6092 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6654 u108 108),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3357,(R Z7511 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R Z7748 u98 98),(R u1 Z101 1)⟩,⟨(R u79 Z786 79),(R (R Z5410 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2027,Z6242,Z2027,Z2027⟩,⟨(R u49 Z2917 49),Z6915,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3816,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1176 u88 88),Z5741,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6395 u88 88),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3120 u108 108),(R Z7185 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4877,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1465,(R Z6010 u108 108),Z1465,Z1465⟩,⟨Z2504,(R Z6555 u98 98),Z2504,Z2504⟩,⟨(R u127 Z3250 127),Z7331,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5102 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1796 100),Z6123,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2733 113),(R Z6684 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3434,(R Z7550 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z152,Z3688,(R Z7830 u116 116),Z152⟩,⟨(R u84 Z906 84),Z5442,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z2063 100),Z6288,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2965,(R Z7006 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z3858,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5853,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2343,(R Z6439 u116 116),Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z7214 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4937 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,Z6034,Z1510,Z1510⟩,⟨Z2541,(R Z6583 u108 108),Z2541,Z2541⟩,⟨(R u63 Z3267 63),Z7394,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z702,Z5182,Z702,Z702⟩,⟨Z1891,(R Z6159 u116 116),Z1891,Z1891⟩,⟨Z2781,Z6729,Z2781,Z2781⟩,⟨Z3491,(R Z7631 u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R Z7680 u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z741 15),(R (R (R (R Z5337 u22 22) u26 26) u86 86) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1960 102),(R Z6196 u98 98),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2847 127),Z6817,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3737,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5540 u26 26) u90 90),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u106 Z2115 106),(R Z6340 u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3037 63),(R Z7083 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z392,(R (R Z4737 u26 26) u90 90),Z392,Z392⟩,⟨Z1375,Z5950,Z1375,Z1375⟩,⟨Z2384,Z6488,Z2384,Z2384⟩,⟨Z3201,(R Z7262 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z585,(R (R Z4976 u26 26) u90 90),Z585,Z585⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6071,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2607 49),Z6632,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3320,(R Z7494 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7716,(R u65 Z62 65)⟩,⟨Z758,(R (R Z5371 u22 22) u86 86),Z758,Z758⟩,⟨Z2001,(R Z6223 u116 116),Z2001,Z2001⟩,⟨Z2880,Z6879,Z2880,Z2880⟩⟩,⟨⟨Z247,Z3771,Z247,Z247⟩,⟨(R (R Z1074 u81 81) u86 86),Z5639,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2214,(R Z6380 u88 88),Z2214,Z2214⟩,⟨Z3085,Z7117,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4797 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1428 84),Z5984,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6539 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,(R Z7285 u108 108),Z3226,Z3226⟩⟩,⟨⟨Z618,Z5050,Z618,Z618⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6099,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2700,(R Z6664 u116 116),Z2700,Z2700⟩,⟨Z3375,(R Z7520 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R Z7753 u98 98),(R u65 Z115 65)⟩,⟨(R u79 Z790 79),(R (R Z5414 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2039,(R Z6254 u98 98),Z2039,Z2039⟩,⟨(R u49 Z2929 49),(R Z6943 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3826,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1181,Z5823,Z1181,Z1181⟩,⟨Z2300,(R Z6399 u88 88),Z2300,Z2300⟩,⟨Z3124,(R Z7199 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z492 106),Z4881,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1478,Z6016,Z1478,Z1478⟩,⟨(R u49 Z2511 49),(R (R Z6560 u98 98) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),Z7345,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,(R (R Z5109 u26 26) u90 90),Z671,Z671⟩,⟨(R u100 Z1800 100),(R Z6131 u98 98),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2744 113),(R Z6692 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3452,(R (R Z7559 u88 88) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3694,(R Z7852 u116 116),(R (R Z166 u20 20) u36 36)⟩,⟨Z936,Z5462,Z936,Z936⟩,⟨(R u102 Z2070 102),(R Z6296 u88 88),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7027 u108 108),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z349,Z3863,Z349,Z349⟩,⟨Z1277,Z5857,Z1277,Z1277⟩,⟨Z2348,Z6450,Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R Z7233 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4944 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1530,Z6040,Z1530,Z1530⟩,⟨(R u49 Z2545 49),(R Z6592 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3271 63),(R Z7399 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z709,Z5190,Z709,Z709⟩,⟨(R (R Z1896 u33 33) u38 38),Z6168,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u102 Z2791 102),(R Z6750 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3498,Z7641,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3559,(R Z7685 u116 116),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z745 79),(R (R Z5344 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1970 102),Z6202,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2855,Z6832,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z211 1),Z3746,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R Z5562 u26 26) u90 90),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨(R u106 Z2168 106),(R Z6350 u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3051 127),(R Z7091 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4763,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1389,Z5959,Z1389,Z1389⟩,⟨(R u102 Z2389 102),Z6507,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3210,(R Z7269 u116 116),Z3210,Z3210⟩⟩,⟨⟨Z594,Z5006,Z594,Z594⟩,⟨Z1629,Z6080,Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z6639,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,(R Z7500 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R Z7727 u116 116),(R u65 Z67 65)⟩,⟨(R u15 Z762 15),(R (R Z5393 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2007,Z6228,Z2007,Z2007⟩,⟨Z2888,Z6883,Z2888,Z2888⟩⟩,⟨⟨(R Z269 u38 38),Z3794,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1135,Z5704,Z1135,Z1135⟩,⟨(R Z2237 u108 108),(R Z6386 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3091,Z7151,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z447 65),Z4811,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1438 84),(R Z5991 u98 98),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2465,(R Z6544 u98 98),Z2465,Z2465⟩,⟨(R u63 Z3232 63),(R Z7291 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5054,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1782,Z6106,Z1782,Z1782⟩,⟨(R u49 Z2707 49),(R Z6674 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3397,(R (R (R Z7526 u88 88) u98 98) u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3663,(R (R Z7763 u98 98) u116 116),(R u65 Z126 65)⟩,⟨(R u79 Z794 79),(R (R Z5418 u26 26) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6268,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),Z6970,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3831,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1202,Z5827,Z1202,Z1202⟩,⟨Z2313,(R Z6411 u98 98),Z2313,Z2313⟩,⟨(R u63 Z3128 63),(R Z7204 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4898,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1482,Z6021,Z1482,Z1482⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6566 u98 98),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3258 127),Z7351,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z682,(R (R Z5114 u26 26) u90 90),Z682,Z682⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),Z6140,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,⟨Z2755,(R Z6704 u116 116),Z2755,Z2755⟩,⟨Z3460,(R (R Z7564 u88 88) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3703,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z941 u17 17) u20 20),Z5503,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u100 Z2075 100),(R Z6311 u98 98),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u106 Z2997 106),Z7036,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z359,Z3873,Z359,Z359⟩,⟨(R (R Z1285 u81 81) u90 90),Z5864,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2364,Z6460,Z2364,Z2364⟩,⟨Z3184,Z7239,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4949 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6048 u88 88),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2549 49),Z6600,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),(R Z7429 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z716,(R (R Z5316 u22 22) u86 86),Z716,Z716⟩,⟨(R u102 Z1901 102),Z6176,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2806,Z6760,Z2806,Z2806⟩,⟨Z3505,(R Z7650 u98 98),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R Z7668 u108 108),(R u1 Z5 1)⟩,⟨Z721,(R (R (R (R Z5327 u22 22) u26 26) u86 86) u90 90),Z721,Z721⟩,⟨Z1912,Z6184,Z1912,Z1912⟩,⟨(R u63 Z2826 63),(R Z6793 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 Z182 100),Z3725,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z952 84),(R (R Z5515 u26 26) u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6324,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R Z3013 u90 90),Z7052,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z370,Z3880,Z370,Z370⟩,⟨Z1355,Z5882,Z1355,Z1355⟩,⟨(R u102 Z2376 102),(R Z6474 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3194,Z7246,Z3194,Z3194⟩⟩,⟨⟨Z569,Z4964,Z569,Z569⟩,⟨Z1553,Z6056,Z1553,Z1553⟩,⟨(R u113 Z2576 113),Z6616,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3296 127),(R Z7445 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R (R Z7692 u98 98) u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z750 79),(R (R Z5360 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 (R Z1976 u98 98) 102),Z6211,(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,⟨Z2870,(R (R Z6845 u98 98) u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1049 u17 17),(R (R Z5576 u26 26) u90 90),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z6362 u88 88) u98 98),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u127 Z3063 127),(R Z7108 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R (R Z4785 u22 22) u26 26) u86 86) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1400,Z5968,Z1400,Z1400⟩,⟨(R u102 Z2394 102),(R Z6524 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3218,(R Z7275 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z608,Z5031,Z608,Z608⟩,⟨(R Z1653 u88 88),Z6088,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2658,Z6647,Z2658,Z2658⟩,⟨Z3352,(R Z7508 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R Z7739 u98 98),(R u1 Z91 1)⟩,⟨(R u15 Z767 15),(R (R Z5406 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2019,Z6236,Z2019,Z2019⟩,⟨(R (R Z2910 u88 88) u116 116),Z6910,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z275,Z3810,Z275,Z275⟩,⟨Z1168,Z5738,Z1168,Z1168⟩,⟨Z2249,(R (R Z6392 u88 88) u116 116),Z2249,Z2249⟩,⟨Z3110,Z7177,Z3110,Z3110⟩⟩,⟨⟨Z459,Z4853,Z459,Z459⟩,⟨Z1452,Z6003,Z1452,Z1452⟩,⟨(R Z2501 u108 108),(R (R Z6551 u98 98) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3247 63),(R Z7316 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5086 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6116 u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2727 113),(R (R Z6680 u108 108) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3418,(R Z7537 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3680,(R Z7768 u98 98),Z139⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),Z5431,(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨(R u102 Z2059 102),(R Z6283 u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2956 113),(R Z6989 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3848,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,Z5832,Z1235,Z1235⟩,⟨Z2327,(R Z6430 u108 108),Z2327,Z2327⟩,⟨(R u127 Z3152 127),(R Z7211 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4916,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,Z6030,Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6575,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,Z7381,Z3264,Z3264⟩⟩,⟨⟨Z691,Z5170,Z691,Z691⟩,⟨Z1871,(R Z6150 u108 108),Z1871,Z1871⟩,⟨(R (R Z2777 u22 22) u38 38),Z6720,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3467,(R Z7590 u98 98),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3545,(R Z7673 u108 108),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z734 15),(R (R (R (R Z5334 u22 22) u26 26) u86 86) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1954 102),Z6192,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2840 127),(R (R Z6803 u88 88) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3732,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z999 84),(R (R Z5531 u26 26) u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u106 Z2110 106),Z6334,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3025 63),(R Z7068 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z380,Z3885,Z380,Z380⟩,⟨Z1369,(R Z5935 u108 108),Z1369,Z1369⟩,⟨(R u106 Z2381 106),(R Z6482 u116 116),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3198,(R Z7255 u98 98),Z3198,Z3198⟩⟩,⟨⟨Z579,(R (R Z4973 u26 26) u90 90),Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6064 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),Z6627,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3300 127),(R Z7489 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,Z7703,(R u1 Z43 1)⟩,⟨(R u79 Z754 79),(R (R Z5368 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1989,(R Z6216 u108 108),Z1989,Z1989⟩,⟨Z2875,Z6867,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z237 65),Z3765,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5583 u26 26) u90 90),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2189,(R Z6370 u88 88),Z2189,Z2189⟩,⟨Z3079,(R Z7113 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4793 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u84 Z1425 84),Z5979,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6535 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3223,Z7281,Z3223,Z3223⟩⟩,⟨⟨(R Z615 u108 108),Z5044,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1657 u88 88),Z6094,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6656 u108 108),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3359,(R (R Z7512 u88 88) u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,(R (R Z7749 u98 98) u108 108),(R u1 Z102 1)⟩,⟨(R u79 Z787 79),(R (R Z5411 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2028,Z6244,Z2028,Z2028⟩,⟨(R u49 Z2920 49),Z6921,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3817,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1177 u88 88),Z5747,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6396 u88 88),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7186,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4878,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1466,(R Z6011 u108 108),Z1466,Z1466⟩,⟨(R Z2505 u108 108),(R Z6556 u98 98),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3251 127),(R Z7338 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5103 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1797 100),Z6124,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2738 113),(R Z6686 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3436,(R Z7551 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3689,(R Z7831 u116 116),(R Z163 u36 36)⟩,⟨(R (R (R Z915 u81 81) u86 86) u90 90),Z5453,(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6290,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨Z2966,Z7007,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z343 79),Z3860,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5854,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2344,(R Z6440 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z7220,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R (R Z4938 u22 22) u26 26) u86 86) u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1516,Z6035,Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R Z6584 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3268 63),(R Z7395 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z703,Z5183,Z703,Z703⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6160 u116 116),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u102 Z2782 102),(R Z6734 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3493,Z7632,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,(R Z7681 u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z742 79),(R (R (R (R Z5338 u22 22) u26 26) u86 86) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1964 102),Z6198,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u127 Z2849 127),(R Z6824 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R Z5541 u26 26) u90 90),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u106 Z2116 106),Z6342,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3045 127),(R (R Z7085 u88 88) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z394,Z4740,Z394,Z394⟩,⟨Z1381,Z5954,Z1381,Z1381⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6492,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3202,Z7263,Z3202,Z3202⟩⟩,⟨⟨Z588,(R (R Z4977 u26 26) u90 90),Z588,Z588⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6072,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6635 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3322,(R Z7497 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R Z7723 u108 108),(R u65 Z63 65)⟩,⟨(R u15 Z759 15),(R (R Z5372 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2002,(R Z6224 u116 116),Z2002,Z2002⟩,⟨Z2881,Z6880,Z2881,Z2881⟩⟩,⟨⟨Z249,Z3773,Z249,Z249⟩,⟨(R Z1075 u81 81),Z5645,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2229,(R (R Z6382 u88 88) u108 108),Z2229,Z2229⟩,⟨Z3086,(R Z7125 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4798 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1429 84),Z5986,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6540 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3227,(R Z7287 u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z619 15),Z5051,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),Z6100,(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,⟨(R u49 Z2701 49),Z6668,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3378,(R Z7521 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R (R Z7759 u98 98) u108 108),(R u65 Z116 65)⟩,⟨(R u79 Z791 79),(R (R Z5415 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2040,(R Z6256 u98 98),Z2040,Z2040⟩,⟨(R u49 Z2930 49),(R Z6947 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3828,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1190,Z5824,Z1190,Z1190⟩,⟨Z2301,(R Z6400 u88 88),Z2301,Z2301⟩,⟨(R u63 Z3125 63),Z7200,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z496,Z4889,Z496,Z496⟩,⟨Z1479,(R Z6018 u116 116),Z1479,Z1479⟩,⟨(R u49 Z2514 49),(R Z6562 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),Z7346,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z676,(R (R Z5110 u26 26) u90 90),Z676,Z676⟩,⟨(R Z1817 u97 97),(R Z6132 u98 98),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2745 113),Z6696,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3455,(R (R Z7560 u88 88) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3697,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z937,Z5495,Z937,Z937⟩,⟨(R u102 Z2071 102),Z6300,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7029 u108 108),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,⟨Z1280,Z5859,Z1280,Z1280⟩,⟨Z2351,(R Z6454 u98 98),Z2351,Z2351⟩,⟨Z3175,(R Z7235 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4946 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1536,Z6042,Z1536,Z1536⟩,⟨(R u49 Z2546 49),Z6595,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),(R (R Z7401 u88 88) u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z711,Z5192,Z711,Z711⟩,⟨(R Z1897 u33 33),Z6170,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u102 Z2793 102),Z6753,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3500,Z7642,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3561,(R Z7686 u116 116),Z35⟩,⟨(R u79 Z746 79),(R (R Z5346 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 (R Z1971 u98 98) 102),Z6204,(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,⟨Z2859,Z6835,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z212 1),Z3756,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1023,(R (R Z5563 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u106 Z2169 106),(R Z6352 u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3056 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4764,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1390,Z5960,Z1390,Z1390⟩,⟨Z2390,(R Z6514 u108 108),Z2390,Z2390⟩,⟨Z3211,Z7270,Z3211,Z3211⟩⟩,⟨⟨Z599,Z5008,Z599,Z599⟩,⟨Z1630,(R Z6082 u108 108),Z1630,Z1630⟩,⟨(R u113 Z2635 113),Z6640,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,(R (R Z7502 u88 88) u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R Z7730 u116 116),(R u65 Z69 65)⟩,⟨(R u15 Z763 15),(R (R Z5394 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2009,Z6230,Z2009,Z2009⟩,⟨Z2899,Z6889,Z2899,Z2899⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3795,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1136,Z5706,Z1136,Z1136⟩,⟨(R Z2238 u108 108),(R Z6387 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,Z7157,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4813 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1439,(R Z5992 u98 98),Z1439,Z1439⟩,⟨Z2476,(R Z6546 u98 98),Z2476,Z2476⟩,⟨(R u63 Z3235 63),(R Z7308 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R (R Z5074 u22 22) u26 26) u86 86) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,Z6107,Z1783,Z1783⟩,⟨(R u49 Z2712 49),(R Z6675 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3399,(R (R Z7527 u88 88) u98 98),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R Z7764 u98 98),(R u65 Z127 65)⟩,⟨Z810,(R (R Z5419 u26 26) u90 90),Z810,Z810⟩,⟨(R (R Z2053 u36 36) u38 38),Z6272,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),(R Z6977 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3832,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5828,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2315,(R Z6412 u98 98),Z2315,Z2315⟩,⟨(R u63 Z3136 63),(R (R Z7205 u88 88) u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4899,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1495,Z6023,Z1495,Z1495⟩,⟨(R u113 Z2525 113),(R Z6567 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),Z7352,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z685,Z5146,Z685,Z685⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u116 116),Z6143,(R (R u100 (R Z1867 u98 98) 100) u116 116),(R (R u100 (R Z1867 u98 98) 100) u116 116)⟩,⟨Z2764,(R Z6707 u116 116),Z2764,Z2764⟩,⟨Z3462,(R (R Z7565 u88 88) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3716,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u84 Z948 84),Z5504,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2083,(R Z6312 u98 98),Z2083,Z2083⟩,⟨Z3002,(R Z7039 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z364,Z3874,Z364,Z364⟩,⟨(R (R Z1286 u81 81) u90 90),Z5868,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6464,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3185,Z7240,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4950 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1549 u90 90),Z6051,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2550 49),Z6603,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3292 127),Z7432,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z717,(R (R Z5323 u22 22) u86 86),Z717,Z717⟩,⟨(R u102 Z1905 102),(R Z6178 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2808 63),(R Z6761 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3506,(R Z7655 u108 108),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3525,(R Z7670 u116 116),(R u1 Z8 1)⟩,⟨Z722,(R (R (R (R Z5328 u22 22) u26 26) u86 86) u90 90),Z722,Z722⟩,⟨(R Z1923 u97 97),Z6186,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2829,(R Z6794 u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3726,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z960,(R (R Z5518 u26 26) u90 90),Z960,Z960⟩,⟨(R (R Z2107 u33 33) u42 42),Z6328,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨Z3018,(R Z7054 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z372,Z3881,Z372,Z372⟩,⟨Z1356,Z5890,Z1356,Z1356⟩,⟨Z2377,(R Z6476 u108 108),Z2377,Z2377⟩,⟨Z3195,(R Z7250 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z574,(R (R Z4966 u26 26) u90 90),Z574,Z574⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6058,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6620 u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨(R u127 Z3297 127),(R (R Z7450 u98 98) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7693 u98 98),(R u1 Z40 1)⟩,⟨(R u79 Z751 79),(R (R Z5361 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1977,Z6212,Z1977,Z1977⟩,⟨Z2871,(R Z6846 u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1063,(R (R Z5577 u26 26) u90 90),Z1063,Z1063⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R Z6363 u88 88) u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3068,Z7109,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4786 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,Z5970,Z1401,Z1401⟩,⟨Z2401,Z6528,Z2401,Z2401⟩,⟨Z3220,Z7276,Z3220,Z3220⟩⟩,⟨⟨Z612,Z5032,Z612,Z612⟩,⟨(R Z1654 u88 88),(R Z6090 u116 116),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2668 u36 36),Z6651,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3353,(R (R Z7509 u88 88) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R (R Z7745 u98 98) u116 116),(R u1 Z92 1)⟩,⟨(R u15 Z768 15),(R (R Z5407 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2024,(R Z6238 u88 88),Z2024,Z2024⟩,⟨(R (R Z2911 u88 88) u116 116),(R Z6912 u108 108),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R u102 Z282 102),Z3811,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1171,Z5739,Z1171,Z1171⟩,⟨Z2252,(R Z6393 u88 88),Z2252,Z2252⟩,⟨(R (R Z3118 u108 108) u116 116),Z7181,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z460,Z4855,Z460,Z460⟩,⟨Z1454,Z6007,Z1454,Z1454⟩,⟨(R Z2502 u108 108),(R (R Z6552 u98 98) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3248 127),(R Z7318 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5087 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6119,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2731 113),(R Z6682 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3420,(R (R Z7547 u88 88) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3684,(R (R Z7824 u108 108) u116 116),Z141⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),Z5432,(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨(R u102 Z2060 102),(R Z6284 u116 116),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2958 113),(R (R Z6998 u98 98) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3849,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1248,Z5833,Z1248,Z1248⟩,⟨Z2339,(R Z6432 u108 108),Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R (R Z7212 u88 88) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4917,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1503,Z6031,Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6576,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z7382,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z694,Z5178,Z694,Z694⟩,⟨Z1885,(R Z6152 u108 108),Z1885,Z1885⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6721 u98 98),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3488,(R Z7596 u98 98),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R Z7678 u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R (R (R (R Z5335 u22 22) u26 26) u86 86) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1958 102),(R Z6194 u98 98),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2841 127),(R Z6804 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3733,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1004 84),(R (R Z5536 u26 26) u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u106 Z2112 106),Z6336,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3031 63),Z7070,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z383,Z3886,Z383,Z383⟩,⟨Z1370,Z5938,Z1370,Z1370⟩,⟨(R u102 Z2382 102),(R Z6483 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3199,(R Z7256 u98 98),Z3199,Z3199⟩⟩,⟨⟨Z580,(R (R Z4974 u26 26) u90 90),Z580,Z580⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6067,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z6628,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,(R (R Z7491 u88 88) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R Z7709 u116 116),(R u1 Z44 1)⟩,⟨(R u79 Z755 79),(R (R Z5369 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1990,Z6220,Z1990,Z1990⟩,⟨Z2877,Z6868,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5585 u26 26) u90 90),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2191,(R Z6372 u88 88),Z2191,Z2191⟩,⟨Z3080,(R Z7115 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4795 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1426,Z5980,Z1426,Z1426⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6536 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,(R Z7283 u108 108),Z3224,Z3224⟩⟩,⟨⟨(R Z616 u108 108),Z5047,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),Z6096,(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6660,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3372,(R Z7518 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3644,(R (R Z7751 u98 98) u116 116),(R u1 Z103 1)⟩,⟨(R u79 Z788 79),(R (R Z5412 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2030,Z6248,Z2030,Z2030⟩,⟨(R u49 Z2921 49),(R Z6929 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3820,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1179 u88 88),Z5748,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6397 u88 88),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R (R Z3122 u108 108) u116 116),Z7187,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z486,Z4879,Z486,Z486⟩,⟨Z1470,(R Z6012 u108 108),Z1470,Z1470⟩,⟨(R u49 Z2509 49),(R (R Z6558 u98 98) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z7341,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5104 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1798 100),Z6128,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2739 113),(R Z6688 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3437,(R Z7555 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3690,(R Z7848 u108 108),(R (R Z164 u20 20) u36 36)⟩,⟨Z917,Z5458,Z917,Z917⟩,⟨(R u102 (R u100 Z2068 100) 102),Z6292,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,⟨Z2976,(R Z7019 u116 116),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z344 79),Z3861,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1273,Z5855,Z1273,Z1273⟩,⟨Z2345,Z6447,Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R Z7224 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4939 u22 22) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6036,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),Z6588,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),Z7397,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z705,Z5185,Z705,Z705⟩,⟨(R (R Z1893 u33 33) u38 38),Z6164,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u102 Z2787 102),Z6736,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3495,(R Z7638 u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,(R Z7682 u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z743 79),(R (R (R (R Z5339 u22 22) u26 26) u86 86) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1965 102),Z6199,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2850 127),(R Z6829 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3741,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R Z5560 u26 26) u90 90),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z2122,Z6344,Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R Z7088 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4747,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,Z5955,Z1382,Z1382⟩,⟨(R u106 Z2386 106),(R Z6494 u98 98),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3203,Z7265,Z3203,Z3203⟩⟩,⟨⟨Z590,(R (R Z4978 u26 26) u90 90),Z590,Z590⟩,⟨Z1606,Z6075,Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R Z6636 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,(R (R Z7498 u88 88) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R (R Z7724 u108 108) u116 116),(R u65 Z64 65)⟩,⟨(R u15 Z760 15),(R (R Z5391 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2004,Z6226,Z2004,Z2004⟩,⟨Z2883,(R Z6881 u116 116),Z2883,Z2883⟩⟩,⟨⟨Z258,Z3774,Z258,Z258⟩,⟨Z1129,Z5650,Z1129,Z1129⟩,⟨Z2230,(R (R Z6383 u88 88) u108 108),Z2230,Z2230⟩,⟨Z3087,(R Z7135 u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z441 65),Z4807,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1430,Z5988,Z1430,Z1430⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6542 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3228,Z7288,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z620 15),Z5052,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),Z6102,(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,⟨(R u49 Z2705 49),Z6671,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3380,(R (R Z7523 u88 88) u98 98),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R (R (R Z7760 u98 98) u108 108) u116 116),(R u65 Z117 65)⟩,⟨(R u79 Z792 79),(R (R Z5416 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2050,Z6260,Z2050,Z2050⟩,⟨(R u49 Z2932 49),(R (R Z6949 u88 88) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3829,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1191,Z5825,Z1191,Z1191⟩,⟨Z2305,Z6404,Z2305,Z2305⟩,⟨(R u63 Z3126 63),(R Z7202 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4890,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1480,(R Z6019 u116 116),Z1480,Z1480⟩,⟨(R u49 Z2515 49),(R Z6563 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),Z7349,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z677,(R (R Z5111 u26 26) u90 90),Z677,Z677⟩,⟨(R u100 Z1851 100),Z6135,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2750,Z6700,Z2750,Z2750⟩,⟨Z3456,(R (R Z7561 u88 88) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3699,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z939 u17 17) u20 20),Z5496,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u102 Z2072 102),Z6306,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2992,(R Z7034 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,⟨(R (R Z1282 u81 81) u90 90),Z5860,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2352,(R Z6456 u98 98),Z2352,Z2352⟩,⟨Z3177,Z7236,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4947 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1542,Z6044,Z1542,Z1542⟩,⟨(R u49 Z2547 49),Z6596,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),(R Z7409 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z714,(R (R (R (R Z5313 u22 22) u26 26) u86 86) u90 90),Z714,Z714⟩,⟨(R u102 Z1899 102),Z6172,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2796 102),Z6757,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3501,(R (R Z7647 u98 98) u108 108),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3572,Z7687,(R u1 Z36 1)⟩,⟨(R u79 Z747 79),(R (R Z5348 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6206,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨Z2860,(R Z6836 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5565 u26 26) u90 90),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u106 Z2172 106),(R Z6354 u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3057 127),(R Z7093 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z404 u88 88),Z4766,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1392,Z5962,Z1392,Z1392⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6516 u108 108),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3212,Z7272,Z3212,Z3212⟩⟩,⟨⟨Z602,Z5009,Z602,Z602⟩,⟨Z1631,(R Z6083 u108 108),Z1631,Z1631⟩,⟨(R u113 Z2636 113),(R Z6643 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,(R Z7504 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3620,(R Z7731 u116 116),(R Z87 u98 98)⟩,⟨(R u15 Z764 15),(R (R Z5395 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2013,Z6231,Z2013,Z2013⟩,⟨(R Z2906 u116 116),Z6900,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3797,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1148,Z5726,Z1148,Z1148⟩,⟨(R Z2240 u108 108),(R Z6388 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3094,(R Z7170 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4822 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1440 84),Z5994,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2477,(R Z6547 u98 98),Z2477,Z2477⟩,⟨(R u63 Z3239 63),(R (R Z7310 u88 88) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5080 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1785,Z6108,Z1785,Z1785⟩,⟨(R u49 Z2717 49),(R Z6676 u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3412,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3666,(R Z7765 u98 98),(R u65 Z128 65)⟩,⟨Z864,(R (R Z5420 u26 26) u90 90),Z864,Z864⟩,⟨(R Z2055 u36 36),(R Z6276 u108 108),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2947 113),Z6980,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3842,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1204 u20 20) u22 22),Z5829,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2318,Z6416,Z2318,Z2318⟩,⟨(R u63 Z3137 63),(R Z7206 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z512,Z4901,Z512,Z512⟩,⟨Z1496,Z6026,Z1496,Z1496⟩,⟨(R u113 Z2526 113),(R Z6568 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R (R Z7359 u98 98) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,Z5166,Z688,Z688⟩,⟨(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),Z6144,(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u98 98) 100) u108 108) u116 116)⟩,⟨(R Z2774 u38 38),(R Z6708 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3463,(R Z7566 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),Z3719,(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨(R u84 Z949 84),Z5506,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2095,Z6315,Z2095,Z2095⟩,⟨(R u106 Z3003 106),Z7041,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z365,Z3875,Z365,Z365⟩,⟨(R Z1287 u81 81),Z5869,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6467,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3188,Z7241,Z3188,Z3188⟩⟩,⟨⟨Z562,(R (R Z4951 u22 22) u86 86),Z562,Z562⟩,⟨(R Z1550 u86 86),Z6052,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2551 49),(R Z6610 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3293 127),Z7440,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z718,(R (R Z5324 u22 22) u86 86),Z718,Z718⟩,⟨(R u102 Z1906 102),(R Z6180 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2811 63),Z6762,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3517,(R Z7662 u108 108),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29118 ok29118)
