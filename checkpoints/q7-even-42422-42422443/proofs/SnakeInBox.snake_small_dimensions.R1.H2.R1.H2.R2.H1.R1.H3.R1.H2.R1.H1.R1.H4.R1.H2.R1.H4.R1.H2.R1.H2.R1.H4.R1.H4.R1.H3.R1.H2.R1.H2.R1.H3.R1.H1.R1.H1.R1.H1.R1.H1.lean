import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33797 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 1008911880453062800) (lf 8855193839290336739344) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15772377291) (lf 138551351017536) (lf 15772377291) (lf 15772377291)) (node (lf 140753663541480) (lf 101167015591986) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11342520453) (lf 774708755769425936) (lf 11342520453) (lf 11342520453)) (node (lf 8633913991695749628042) (lf 11543085080) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1540295949585891398) (lf 1117024657037197396) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 141303956283577)) (node (node (lf 88520417976457) (lf 13087637548) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107859607) (lf 8855301932278463594524) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925315) (lf 93468420816916) (lf 1925315) (lf 1925315)) (lf 2105591)) (node (node (lf 12550627467) (lf 1116994973108994106) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 9150593959243499175976) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742795) (lf 115460130095146) (lf 7315742795) (lf 7315742795)) (lf 3309861))) (node (node (node (lf 1597579) (lf 3539297) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 9664364560) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137682572) (lf 131955757547606) (lf 129757137682572) (lf 129757137682572)) (node (lf 16846315699) (lf 111063828348996) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 1134996725959720976) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884109) (lf 16643981336) (lf 130304812884109) (lf 130304812884109)) (node (lf 138003542139083) (lf 101164197019656) (lf 138003542139083) (lf 138003542139083)) (lf 16980599003)) (node (node (lf 12013723795) (lf 1135001675037114412) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 9298239962830412316700) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906709733) (lf 103364025614356) (lf 15906709733) (lf 15906709733)) (lf 8657838145)) (node (node (lf 103914386186389) (lf 1135020366734786638) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 7600878308063751618604) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129722662957) (lf 120958225186866) (lf 62129722662957) (lf 62129722662957)) (lf 3506479))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (node (lf 7046897705) (lf 927820693713305616) (lf 7046897705) (lf 7046897705)) (node (lf 6510206993) (lf 9150449851752004452406) (lf 6510206993) (lf 6510206993)) (node (lf 136355885498596) (lf 134154512400466) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 86321394720901) (lf 13087506460) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971431) (lf 6346436651858344083484) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057693) (lf 129751499767816) (lf 68725987057693) (lf 68725987057693)) (lf 114852565098911132447113276)) (node (node (lf 10000416900) (lf 1597524) (lf 10000416900) (lf 10000416900)) (node (lf 11585104750433446281242) (lf 105564391079976) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16040911047) (lf 6936741474914936373286) (lf 16040911047) (lf 16040911047)) (lf 3285391)) (node (node (lf 8117414155484147122316) (lf 1080983768276009050) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 1080958476085788716) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 111063291478076) (lf 16980484325) (lf 16980484325)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 58827026571307) (lf 9298239956233342550032) (lf 58827026571307) (lf 58827026571307)) (node (lf 8929206034056095482002) (lf 9298167925027583557696) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577880247)) (node (node (lf 9731956875) (lf 11275624488) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 105563585773596) (lf 133603213598867) (lf 133603213598867)) (node (lf 140752589652128) (lf 129751768203276) (lf 140752589652128) (lf 140752589652128)) (lf 139104664395965)) (node (node (lf 10330428900450345598996) (lf 927841589735833654) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548349) (lf 8043645199630836695080) (lf 1548349) (lf 1548349)) (node (lf 16712016103) (lf 7748515307749944885286) (lf 16712016103) (lf 16712016103)) (lf 3424537)) (node (node (lf 2214830105) (lf 6198808649475800924176) (lf 2214830105) (lf 2214830105)) (node (lf 15637995717) (lf 123157516910646) (lf 15637995717) (lf 15637995717)) (node (lf 16040911055) (lf 129755660517446) (lf 16040911055) (lf 16040911055)) (lf 3227975)))) (node (node (node (node (lf 9518817189505810874372) (lf 3391835) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 3020234757) (lf 6862963493724590800912) (lf 3020234757) (lf 3020234757)) (node (lf 15906463941) (lf 123159127523406) (lf 15906463941) (lf 15906463941)) (node (lf 7852679219) (lf 107764488110136) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 13087408144) (lf 2885787659) (lf 2885787659)) (node (lf 7315234859) (lf 1008900880973791256) (lf 7315234859) (lf 7315234859)) (node (lf 135254360342726) (lf 9150666047623862812768) (lf 135254360342726) (lf 135254360342726)) (lf 9445854497302812360888)) (node (node (lf 87970662170764) (lf 864785697394393132) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107986675685277862) (lf 8265069172313467502620) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1597603) (lf 103364025614356) (lf 1597603) (lf 1597603)) (lf 2023663)) (node (node (lf 1286173) (lf 981890282822516800) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 783720898799976492) (lf 139100905906333) (lf 139100905906333)) (node (lf 16846266603) (lf 129753781469226) (lf 16846266603) (lf 16846266603)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 131951059927056) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 131956025983066) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867109) (lf 120959433146436) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 24740957888517) (lf 107213926793240) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763674252) (lf 1008906378532012056) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1126020867820241050) (lf 111059801817096) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 16846250203)) (node (node (lf 14161436819) (lf 107214061338670) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184567) (lf 7084324435803647606824) (lf 136902151184567) (lf 136902151184567)) (node (lf 15906676933) (lf 9002893894868871446548) (lf 15906676933) (lf 15906676933)) (lf 17249050817)) (node (node (lf 103914654638229) (lf 123156241842260) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620096901280) (lf 7084387488397454164012) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 13429788191944845590572) (lf 103366441533496) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309875))) (node (node (node (lf 13221666949) (lf 3309941) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160359) (lf 1008885487811330064) (lf 128105521160359) (lf 128105521160359)) (node (lf 184725470445584) (lf 8855301948771138011194) (lf 184725470445584) (lf 184725470445584)) (node (lf 8121147507) (lf 134155183489116) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537279629) (lf 927831143905607708) (lf 10537279629) (lf 10537279629)) (node (lf 130853629149350) (lf 8043537106642709839900) (lf 130853629149350) (lf 130853629149350)) (node (lf 16980353243) (lf 9002677717688710758412) (lf 16980353243) (lf 16980353243)) (lf 139105067245757)) (node (node (lf 3691192343) (lf 14631329882) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 123156577386536) (lf 138001394393267) (lf 138001394393267)) (node (lf 15503777959) (lf 103365233573926) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 270351) (lf 1080987068958376032) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 105564793733166) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 127555966140476) (lf 1957999) (lf 1957999)) (lf 3473729))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 864776894657298456) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158341) (lf 1080977167783460942) (lf 64327135158341) (lf 64327135158341)) (lf 9150697582724241866934)) (node (node (lf 11745222795) (lf 837761900606865448) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376418857106) (lf 119857237147676) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 942183) (lf 8707709956493916209164) (lf 942183) (lf 942183)) (lf 9445872513900345000124)) (node (node (lf 1946378259) (lf 1080963977066709046) (lf 1946378259) (lf 1946378259)) (node (lf 33539064438813) (lf 9298023796645367906344) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175145189) (lf 8707773021182350671910) (lf 16175145189) (lf 16175145189)) (lf 3391773)) (node (node (lf 2214797329) (lf 7600761199080276983824) (lf 2214797329) (lf 2214797329)) (node (lf 15570878660) (lf 12482936890) (lf 15570878660) (lf 15570878660)) (node (lf 1974385) (lf 120960372670546) (lf 1974385) (lf 1974385)) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 160535408869380) (lf 8264916043329066860560) (lf 160535408869380) (lf 160535408869380)) (node (lf 15906463885) (lf 14362001492) (lf 15906463885) (lf 15906463885)) (node (lf 7718199347) (lf 107764756545596) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 878304191582781456) (lf 9597722763) (lf 9597722763)) (node (lf 4094009357) (lf 12214255640) (lf 4094009357) (lf 4094009357)) (node (lf 1108003719927611542) (lf 76974940848136) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410180968632)) (node (node (lf 3422724115) (lf 963877534184423468) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 1080949679992766492) (lf 1515577) (lf 1515577)) (node (lf 7047258181) (lf 120956211920916) (lf 7047258181) (lf 7047258181)) (lf 8658067569)) (node (node (lf 51131384569869) (lf 1135012670153392192) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401632412) (lf 11543412780) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16040943787) (lf 107763548586026) (lf 16040943787) (lf 16040943787)) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 9150404794865009737744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 136354475212896) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724918087124272316500) (lf 9003002007648207601732) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9887652997285959254020) (lf 113260637044760) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026049810471) (lf 1008911876090232856) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332555817045) (lf 127552476479496) (lf 53332555817045) (lf 53332555817045)) (lf 2072701)) (node (node (lf 10182728842672787832836) (lf 13087719478) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1116998273120780456) (lf 8855211866882985787432) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7047274567) (lf 9002956945263654748180) (lf 7047274567) (lf 7047274567)) (lf 17248952545)) (node (node (lf 103914386137229) (lf 136352529055828) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 16980484331) (lf 115461069619256) (lf 16980484331) (lf 16980484331)) (lf 3473719))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 127555698237606) (lf 9150548910053085855760) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361377491) (lf 9298239979323086733370) (lf 133605361377491) (lf 133605361377491)) (lf 7986798679)) (node (node (lf 11611119757) (lf 981891931620196380) (lf 11611119757) (lf 11611119757)) (node (lf 1466419) (lf 94568469331996) (lf 1466419) (lf 1466419)) (node (lf 15101304989) (lf 8117333081340843999244) (lf 15101304989) (lf 15101304989)) (lf 141304224719085)) (node (node (lf 14429642899) (lf 16107462768) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 7084369471799921393704) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196226605860044900) (lf 120957419880486) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244301)) (node (node (lf 1319067) (lf 1117024662070427760) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 136351119769646) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449731119) (lf 1605700) (lf 7449731119) (lf 7449731119)) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 3473791) (lf 22541666230281) (lf 22541666230281)) (node (lf 129205167038635) (lf 11274616856) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995510293) (lf 9298167932724164952142) (lf 51132995510293) (lf 51132995510293)) (lf 13872528070710259515448)) (node (node (lf 13892968591) (lf 107213658685480) (lf 13892968591) (lf 13892968591)) (node (lf 65424633258023) (lf 138548935098396) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990885) (lf 120955675049996) (lf 1990885) (lf 1990885)) (lf 1056891)) (node (node (lf 3959644179) (lf 927848738104918074) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311917) (lf 9150512894450206359592) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241449) (lf 134151559610406) (lf 15638241449) (lf 15638241449)) (lf 3440927)) (node (node (lf 6509830161) (lf 9150287701274697891856) (lf 6509830161) (lf 6509830161)) (node (lf 15570878600) (lf 138550948364346) (lf 15570878600) (lf 15570878600)) (node (lf 7584194665) (lf 1933420) (lf 7584194665) (lf 7584194665)) (lf 3244369)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 100065222246416) (lf 56628003282983) (lf 56628003282983)) (node (lf 15906611341) (lf 16643981396) (lf 15906611341) (lf 15906611341)) (node (lf 16443662515) (lf 120958896275516) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 981874338628845584) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 14362001432) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12765561280206010400794) (lf 91268592222216) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 8255332411)) (node (node (lf 10134659219) (lf 1008913530458210348) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 9298140883638609985564) (lf 31339772715033) (lf 31339772715033)) (node (lf 893029) (lf 7231925398996240449556) (lf 893029) (lf 893029)) (lf 8658034785)) (node (node (lf 85837127663781805736280076) (lf 1008919577168183374) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1441222253865304120) (lf 131952938975276) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 9224444023324234301610) (lf 101167015591986) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359023))) (node (node (node (lf 172037) (lf 3211631) (lf 172037) (lf 172037)) (node (lf 2751782921) (lf 864770298930003984) (lf 2751782921) (lf 2751782921)) (node (lf 130855776895118) (lf 138555109113976) (lf 130855776895118) (lf 130855776895118)) (node (lf 139104933028069) (lf 134153975529546) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940491) (lf 756694358065217564) (lf 9731940491) (lf 9731940491)) (node (lf 1360147563759878158) (lf 123151745450008) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 51133398294557) (lf 8117414143935113560072) (lf 51133398294557) (lf 51133398294557)) (lf 114852675792889672658419804)) (node (node (lf 10182981046451145187332) (lf 13087801408) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 136352328261800) (lf 783718699776720936) (lf 136352328261800) (lf 136352328261800)) (node (lf 16040927463) (lf 8560280123490093989908) (lf 16040927463) (lf 16040927463)) (lf 3162371)) (node (node (lf 6936696433977169445004) (lf 1080981571400237142) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 927836086876094508) (lf 1614019) (lf 1614019)) (node (lf 132507057823917) (lf 129754720993336) (lf 132507057823917) (lf 132507057823917)) (lf 3391803))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 127555698237576) (lf 9298140877041540218896) (lf 127555698237576) (lf 127555698237576)) (node (lf 1089990970954113218) (lf 981890277923520576) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16712130791)) (node (node (lf 5301739535) (lf 1134996726765027356) (lf 5301739535) (lf 5301739535)) (node (lf 1378164162030886930) (lf 7600842270470639566876) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1843297) (lf 107761535320076) (lf 1843297) (lf 1843297)) (lf 141304224653501)) (node (node (lf 963870385950048390) (lf 16644595832) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126003273486450858) (lf 9150404808059149271080) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 13282196226605860028456) (lf 7231970444888118886438) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3178773)) (node (node (lf 1269903) (lf 9663873040) (lf 1269903) (lf 1269903)) (node (lf 15503909063) (lf 1008901980485746734) (lf 15503909063) (lf 15503909063)) (node (lf 16175194319) (lf 134153572876356) (lf 16175194319) (lf 16175194319)) (lf 3293509))) (node (node (node (lf 9731907719) (lf 1335363) (lf 9731907719) (lf 9731907719)) (node (lf 6862972516324592599178) (lf 92364614205464) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544200348022960848916) (lf 1135026961187029076) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 136905775554793)) (node (node (lf 1140973577) (lf 1080956280485314600) (lf 1140973577) (lf 1140973577)) (node (lf 11437512781245968597014) (lf 8855274910680699322396) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1990887) (lf 7231871355800711905300) (lf 1990887) (lf 1990887)) (lf 1007727)) (node (node (lf 12550643867) (lf 1008908582051905594) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187741) (lf 1116985074618368040) (lf 106115557187741) (lf 106115557187741)) (node (lf 16712016041) (lf 103365502009386) (lf 16712016041) (lf 16712016041)) (lf 3178789)) (node (node (lf 15100813469) (lf 7084306408210998558736) (lf 15100813469) (lf 15100813469)) (node (lf 12175328513094792527882) (lf 119859653066816) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1153054011731837160) (lf 134155183489116) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 9150341744470226436112) (lf 1368227) (lf 1368227)) (node (lf 14698504331) (lf 13825114190) (lf 14698504331) (lf 14698504331)) (node (lf 140753663525096) (lf 8117414167024857743410) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11342585993) (lf 878297594512916496) (lf 11342585993) (lf 11342585993)) (node (lf 1417261) (lf 819749693805658136) (lf 1417261) (lf 1417261)) (node (lf 1540278906820018198) (lf 1135043453861691476) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 136905641238713)) (node (node (lf 720655664502898824) (lf 819749701120606252) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669479) (lf 9150449837458353291292) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925283) (lf 8117333085738890510356) (lf 1925283) (lf 1925283)) (lf 2105583)) (node (node (lf 14698111115) (lf 1135009371618508858) (lf 14698111115) (lf 14698111115)) (node (lf 106115557073053) (lf 9298167911833444024360) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315742763) (lf 1392682) (lf 7315742763) (lf 7315742763)) (lf 3326245))) (node (node (node (lf 1335443) (lf 3162467) (lf 1335443) (lf 1335443)) (node (lf 100616656707719) (lf 117657408552976) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062970471896088716) (lf 136353804124246) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16309182643) (lf 115461874925636) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 89620666875928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103365704237196) (lf 16912449560) (lf 103365704237196) (lf 103365704237196)) (node (lf 121510733373595) (lf 103363220307976) (lf 121510733373595) (lf 121510733373595)) (lf 16980598971)) (node (node (lf 14161207443) (lf 1135014320024813612) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 9298275991627431346204) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443580645) (lf 7748515297854340235284) (lf 16443580645) (lf 16443580645)) (lf 17249050873)) (node (node (lf 103914386186381) (lf 1135020368882270286) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197728441) (lf 819749695819005996) (lf 141300197728441) (lf 141300197728441)) (node (lf 68727060930605) (lf 127555295051826) (lf 68727060930605) (lf 68727060930605)) (lf 3522863))) (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (node (lf 7046766601) (lf 9150512881256066826256) (lf 7046766601) (lf 7046766601)) (node (lf 7583948817) (lf 9150512902146787754038) (lf 7583948817) (lf 7583948817)) (node (lf 138554908754148) (lf 9003002015344788996178) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 95117487743109) (lf 819744752848519196) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971407) (lf 92369446043676) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718556701) (lf 81373255860236) (lf 68725718556701) (lf 68725718556701)) (lf 114852675792886373586534460)) (node (node (lf 85771907383428) (lf 14362632278) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104750433446215706) (lf 113260972589096) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16040911015) (lf 8707628905994274553894) (lf 16040911015) (lf 16040911015)) (lf 3293443)) (node (node (lf 8117414157133615890572) (lf 1080983770423492698) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1459221260487139394) (lf 1116987273641623596) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906676909) (lf 115461338054716) (lf 15906676909) (lf 15906676909)) (lf 3375425))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 58827831894059) (lf 9298275985030361579536) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132995625029) (lf 9150666030031676768320) (lf 51132995625029) (lf 51132995625029)) (lf 16577781975)) (node (node (lf 9731956871) (lf 13087604776) (lf 9731956871) (lf 9731956871)) (node (lf 837769598262853778) (lf 113260167282716) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 17181712544) (lf 134149814779916) (lf 17181712544) (lf 17181712544)) (lf 139104127525053)) (node (node (lf 10330428900450345598984) (lf 107214598209590) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026797) (lf 8265006128515753967656) (lf 35738222026797) (lf 35738222026797)) (node (lf 136904835915945) (lf 107763280150566) (lf 136904835915945) (lf 136904835915945)) (lf 3490073)) (node (node (lf 2214830097) (lf 6346382602065745772560) (lf 2214830097) (lf 2214830097)) (node (lf 13356277897) (lf 131953610063926) (lf 13356277897) (lf 13356277897)) (node (lf 16040911023) (lf 1654858) (lf 16040911023) (lf 16040911023)) (lf 3260743)))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (node (lf 6778363945) (lf 774698306382430224) (lf 6778363945) (lf 6778363945)) (node (lf 13624713357) (lf 131955220676686) (lf 13624713357) (lf 13624713357)) (node (lf 7986896947) (lf 111063023042616) (lf 7986896947) (lf 7986896947))) (node (node (lf 5033271307) (lf 819744752043212816) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898317) (lf 1080958476085461016) (lf 33538124898317) (lf 33538124898317)) (node (lf 118211594469526) (lf 9298240000213807661152) (lf 118211594469526) (lf 118211594469526)) (lf 1153058410315284664)) (node (node (lf 87970662170760) (lf 94568939421740) (lf 87970662170760) (lf 87970662170760)) (node (lf 1107986675685277846) (lf 8855364982673246896156) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8929278100447367282850) (lf 107762072190996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 140754267586798)) (node (node (lf 33537050976269) (lf 1008911880586788928) (lf 33537050976269) (lf 33537050976269)) (node (lf 864795044787617948) (lf 102266124582956) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15906726091) (lf 134151828045866) (lf 15906726091) (lf 15906726091)) (lf 3424553))) (node (node (node (lf 872488965) (lf 3228009) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 136349106503696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7449731147) (lf 136354072559706) (lf 7449731147) (lf 7449731147)) (node (lf 68727597867093) (lf 129755526299716) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887580933094851559428) (lf 1335320) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129754989961356) (lf 1080963973643681816) (lf 129754989961356) (lf 129754989961356)) (node (lf 1126020867820175514) (lf 115457848393736) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 16846250171)) (node (node (lf 7748434236364146507923) (lf 1008913530592428078) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 7600833269868454576168) (lf 136901614297257) (lf 136901614297257)) (node (lf 16443547845) (lf 111060607123476) (lf 16443547845) (lf 16443547845)) (lf 17249018097)) (node (node (lf 103914654638221) (lf 123158389325908) (lf 103914654638221) (lf 103914654638221)) (node (lf 140750441906336) (lf 9297996777246626889772) (lf 140750441906336) (lf 140750441906336)) (node (lf 139104396091627) (lf 107764488110136) (lf 139104396091627) (lf 139104396091627)) (lf 3326259))) (node (node (node (lf 882786900221427845) (lf 3342709) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 128104447402121) (lf 1080943082922999824) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728595) (lf 9298023806540972556346) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 9003074078436385194076) (lf 8121147495) (lf 8121147495))) (node (node (lf 11611021453) (lf 89620667334684) (lf 11611021453) (lf 11611021453)) (node (lf 130853629149326) (lf 8264898035527627112476) (lf 130853629149326) (lf 130853629149326)) (node (lf 14832853149) (lf 91268860657676) (lf 14832853149) (lf 14832853149)) (lf 139105067180253)) (node (node (lf 5838675991) (lf 15033720928) (lf 5838675991) (lf 5838675991)) (node (lf 103916399583387) (lf 131952670539816) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076870068535266164902) (lf 107763280150566) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211529)) (node (node (lf 221207) (lf 1117015865977405536) (lf 221207) (lf 221207)) (node (lf 1876165) (lf 11677630510) (lf 1876165) (lf 1876165)) (node (lf 7584211023) (lf 129754989428796) (lf 7584211023) (lf 7584211023)) (lf 3506497))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 96218878664843) (lf 1008892084880637976) (lf 96218878664843) (lf 96218878664843)) (node (lf 46734814781461) (lf 1135020364117213262) (lf 46734814781461) (lf 46734814781461)) (lf 2039929)) (node (node (lf 13892706443) (lf 864783498371137576) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 123155772080156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 13060808272824844976194) (lf 107761535320076) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 9445872513899808129212)) (node (node (lf 1946378251) (lf 1135007172595253302) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860077) (lf 927833887852838952) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506789388457) (lf 115459861659686) (lf 132506789388457) (lf 132506789388457)) (lf 3490077)) (node (node (lf 4362346521) (lf 702640712344371216) (lf 4362346521) (lf 4362346521)) (node (lf 13289160840) (lf 123157785346106) (lf 13289160840) (lf 13289160840)) (node (lf 62129856946281) (lf 134154512400466) (lf 62129856946281) (lf 62129856946281)) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 160535408902148) (lf 8855211853688846254096) (lf 160535408902148) (lf 160535408902148)) (node (lf 15906611397) (lf 14630469716) (lf 15906611397) (lf 15906611397)) (node (lf 16577896691) (lf 108864268189756) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403029131) (lf 864780748316999696) (lf 10403029131) (lf 10403029131)) (node (lf 7315365933) (lf 12885426200) (lf 7315365933) (lf 7315365933)) (node (lf 51133398278219) (lf 81372987424776) (lf 51133398278219) (lf 51133398278219)) (lf 2056315)) (node (node (lf 5570207763) (lf 981879287706239020) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558569) (lf 1116978477548601372) (lf 35737953558569) (lf 35737953558569)) (node (lf 860261) (lf 127553281785876) (lf 860261) (lf 860261)) (lf 8658067553)) (node (node (lf 85835946946058649289785356) (lf 113260637093966) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135011022429847708) (lf 117659287601196) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16846250187) (lf 120957688315946) (lf 16846250187) (lf 16846250187)) (lf 3375405))) (node (node (node (lf 1409392645) (lf 3195245) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 9297978747454954586128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 138553498501216) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936101522781798484) (lf 8707908145663846449220) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9887652997286160605188) (lf 113262784528408) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 61026049777679) (lf 1080969471201902616) (lf 61026049777679) (lf 61026049777679)) (node (lf 68725987057755) (lf 129751499767816) (lf 68725987057755) (lf 68725987057755)) (lf 68727732084845)) (node (node (lf 10182981046451145187346) (lf 12483584058) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 136352328261814) (lf 9150359772062875484200) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047274535) (lf 120956211920916) (lf 7047274535) (lf 7047274535)) (lf 17248952513)) (node (node (lf 121506572181645) (lf 138549404860500) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 8855301941074556616748) (lf 581699) (lf 581699)) (node (lf 15906726061) (lf 1507384) (lf 15906726061) (lf 15906726061)) (lf 3506487))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 127554691580040) (lf 9298122862643030704144) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410953375891) (lf 8265069192104676802624) (lf 120410953375891) (lf 120410953375891)) (lf 7986798647)) (node (node (lf 6346382602072256233604) (lf 1008895937198424092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 63225878437907) (lf 7084324429206577840156) (lf 63225878437907) (lf 63225878437907)) (node (lf 139103322218653) (lf 97865930522636) (lf 139103322218653) (lf 139103322218653)) (lf 141304224719069)) (node (node (lf 12282159239) (lf 16107044931) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 7600878305864728363048) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282160193960349040680) (lf 127554489745446) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293453)) (node (node (lf 1319063) (lf 702640708586242064) (lf 1319063) (lf 1319063)) (node (lf 14430101703) (lf 7600923345159537033262) (lf 14430101703) (lf 14430101703)) (node (lf 110620845065368920025317422) (lf 120959433146436) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3195205))) (node (node (node (lf 9740061023700435124228) (lf 3506559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 819747494782369816) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 9150666037728258162766) (lf 64327672045589) (lf 64327672045589)) (lf 13872496543863466164280)) (node (node (lf 7600842263877932630150) (lf 963862690173468712) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258007) (lf 7084369465202851627036) (lf 65424633258007) (lf 65424633258007)) (node (lf 1876163) (lf 129751768203276) (lf 1876163) (lf 1876163)) (lf 1056887)) (node (node (lf 6107389979) (lf 102265520816186) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311901) (lf 981877083783987240) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712081641) (lf 8707854085975643488294) (lf 16712081641) (lf 16712081641)) (lf 3473695)) (node (node (lf 6510092321) (lf 6346436645261274316816) (lf 6510092321) (lf 6510092321)) (node (lf 15570862216) (lf 113262583201856) (lf 15570862216) (lf 15570862216)) (node (lf 13577380161132323242088) (lf 1998964) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3293521)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 10847144912192706764806) (lf 102264245534736) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 129757137682628) (lf 16912449620) (lf 129757137682628) (lf 129757137682628)) (node (lf 16577880275) (lf 127555966140476) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 1008895936393117712) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059277) (lf 14630469656) (lf 103915460059277) (lf 103915460059277)) (node (lf 12765696388745191374874) (lf 91268592222216) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 8255135803)) (node (node (lf 10403094675) (lf 1080971124496269356) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 8855446047466539712540) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852564549) (lf 7748434233061047418900) (lf 7852564549) (lf 7852564549)) (lf 8658034753)) (node (node (lf 85837127663780156267462668) (lf 1080977171206242382) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664571351072) (lf 136350985551916) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 1941613) (lf 103366038880306) (lf 1941613) (lf 1941613)) (lf 3408175))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 7046766631) (lf 8265006115321614434320) (lf 7046766631) (lf 7046766631)) (node (lf 130855776862350) (lf 7600923349557583544374) (lf 130855776862350) (lf 130855776862350)) (node (lf 1135043461982863588) (lf 120960372670546) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 95118293049483) (lf 774708756574732316) (lf 95118293049483) (lf 95118293049483)) (node (lf 1360147563759845390) (lf 138546787287064) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 68725718605853) (lf 107761266884616) (lf 68725718605853) (lf 68725718605853)) (lf 114852675792889672658419772)) (node (node (lf 85771907383428) (lf 13825761358) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 8855220874082240544808) (lf 1531963) (lf 1531963)) (node (lf 16577798375) (lf 8707854076080038838292) (lf 16577798375) (lf 16577798375)) (lf 3187075)) (node (node (lf 8117288054694580748428) (lf 1135024764781297750) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 8855364991469339918380) (lf 1630403) (lf 1630403)) (node (lf 16980517101) (lf 134152767569976) (lf 16980517101) (lf 16980517101)) (lf 3440955))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 9150593946049359642640) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 1008911876090396736) (lf 981902380672499858) (lf 981902380672499858)) (lf 16712130775)) (node (node (lf 5301723147) (lf 1135014318951071772) (lf 5301723147) (lf 5301723147)) (node (lf 102816619585683) (lf 783712102706954268) (lf 102816619585683) (lf 102816619585683)) (node (lf 1585337444088905760) (lf 1146892) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 141304224522429)) (node (node (lf 13745439023113) (lf 16912769148) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126003273486450842) (lf 837761895305265192) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 136905372803303) (lf 7453331373773036159014) (lf 136905372803303) (lf 136905372803303)) (lf 3277077)) (node (node (lf 1237135) (lf 819734300642705424) (lf 1237135) (lf 1237135)) (node (lf 14430036103) (lf 1135002771931168814) (lf 14430036103) (lf 14430036103)) (node (lf 16175194287) (lf 1622086) (lf 16175194287) (lf 16175194287)) (lf 3342661))) (node (node (node (lf 11342520455) (lf 89619861536784) (lf 11342520455) (lf 11342520455)) (node (lf 8633913991695816810658) (lf 1008898681950502936) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12544308438262509879316) (lf 1080987063388209236) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 136905775554745)) (node (node (lf 1140957193) (lf 1116985077504344104) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 9297996768450533867548) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892547) (lf 7748380189865518874644) (lf 1892547) (lf 1892547)) (lf 974959)) (node (node (lf 14698127515) (lf 1008913531397734458) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472891) (lf 1134999473396285480) (lf 139101174472891) (lf 139101174472891)) (node (lf 9150666052579048063144) (lf 107763548586026) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195173)) (node (node (lf 12953329809) (lf 7600815242275805528080) (lf 12953329809) (lf 12953329809)) (node (lf 14698537163) (lf 123158187999296) (lf 14698537163) (lf 14698537163)) (node (lf 1153054011731837160) (lf 129757942218856) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3490133))))) (node (node (node (node (node (lf 90119) (lf 3539287) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 9297915697060171284496) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 117661569302606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 9002956961756329164850) (lf 1990771) (lf 1990771))) (node (node (lf 756683911430455428) (lf 10939924496) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4094009387) (lf 864785690750451736) (lf 4094009387) (lf 4094009387)) (node (lf 1540295949585891350) (lf 8855446081551400173658) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 141303956185273)) (node (node (lf 720655664502898824) (lf 837764099630121004) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 9298023790048298139676) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990851) (lf 97866467393556) (lf 1990851) (lf 1990851)) (lf 2056439)) (node (node (lf 14698373275) (lf 927847087293972544) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472877) (lf 7084333445201925619756) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181262891) (lf 120957688315946) (lf 7181262891) (lf 7181262891)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 119856431841296) (lf 127005875314855) (lf 127005875314855)) (node (lf 129757137633420) (lf 138552827412566) (lf 129757137633420) (lf 129757137633420)) (node (lf 9224480056519836713138) (lf 8117513256112264724548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 92369915805720) (lf 1155085) (lf 1155085)) (node (lf 129754989961386) (lf 864791188308672536) (lf 129754989961386) (lf 129754989961386)) (node (lf 1126020867820241098) (lf 107761266884616) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 16846315739)) (node (node (lf 12013756563) (lf 11678277678) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 94569274638376) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638241477) (lf 107762072190996) (lf 15638241477) (lf 15638241477)) (lf 17249050865)) (node (node (lf 121506572230797) (lf 119857706909780) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115490054304) (lf 8264961094718503436332) (lf 106115490054304) (lf 106115490054304)) (node (lf 13429788193594314408036) (lf 129754318340146) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162419))) (node (node (node (lf 10000375941) (lf 3178869) (lf 10000375941) (lf 10000375941)) (node (lf 10920940896786378440712) (lf 9298086833846011674640) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7584096273) (lf 9150593966940080570422) (lf 7584096273) (lf 7584096273)) (node (lf 138555110105316) (lf 127558113624156) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9731940485) (lf 837759151358033948) (lf 9731940485) (lf 9731940485)) (node (lf 131403384938639) (lf 7084306414808068325404) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101305051) (lf 81373255860236) (lf 15101305051) (lf 15101305051)) (lf 139105067245805)) (node (node (lf 10470203524) (lf 14362894422) (lf 10470203524) (lf 10470203524)) (node (lf 103916399648939) (lf 11274977320) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781959) (lf 97867675353126) (lf 16577781959) (lf 16577781959)) (lf 3318163)) (node (node (lf 270363) (lf 1135026963804553306) (lf 270363) (lf 270363)) (node (lf 1459221259480481796) (lf 8265123224305089069100) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484269) (lf 1540156) (lf 16980484269) (lf 16980484269)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 10994736874783114616842) (lf 10469212184) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 64327672045651) (lf 9298239982621621616704) (lf 64327672045651) (lf 64327672045651)) (lf 16577781943)) (node (node (lf 11745239183) (lf 819747502097350696) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620322978) (lf 10469670940) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 843877) (lf 101164465455116) (lf 843877) (lf 843877)) (lf 9445872513900345131228)) (node (node (lf 10330428900450345582600) (lf 981884785264377910) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738222026781) (lf 8855301938875533361192) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257833) (lf 8707745999584586399782) (lf 15638257833) (lf 15638257833)) (lf 3522841)) (node (node (lf 4362346525) (lf 85771570872336) (lf 4362346525) (lf 4362346525)) (node (lf 15637995657) (lf 136351656640566) (lf 15637995657) (lf 15637995657)) (node (lf 16040714415) (lf 120959835799626) (lf 16040714415) (lf 16040714415)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 1138821) (lf 1138821)) (node (lf 160531650772996) (lf 7895981161854204739600) (lf 160531650772996) (lf 160531650772996)) (node (lf 15906611403) (lf 136353267253326) (lf 15906611403) (lf 15906611403)) (node (lf 8255332435) (lf 115461069619256) (lf 8255332435) (lf 8255332435))) (node (node (lf 2885804043) (lf 878301992559493136) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723179) (lf 1116987273641295896) (lf 59927477723179) (lf 59927477723179)) (node (lf 135254360342678) (lf 9298276029010826690656) (lf 135254360342678) (lf 135254360342678)) (lf 1121531563521933496)) (node (node (lf 87970662154376) (lf 107213927120940) (lf 87970662154376) (lf 87970662154376)) (node (lf 1107986675685179542) (lf 981870486714220572) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7315726437) (lf 115458653700116) (lf 7315726437) (lf 7315726437)) (lf 2105473)) (node (node (lf 51129237020685) (lf 1080969474624847936) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730668) (lf 105564659515436) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15906726059) (lf 8117414162626811232298) (lf 15906726059) (lf 15906726059)) (lf 3162411))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 138548129792016) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920480632667160590) (lf 138553095848026) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 112434676557187077582389332) (lf 134153572876356) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887652990688889487364) (lf 1597464) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 1116992771199516696) (lf 1433647) (lf 1433647)) (node (lf 1126020317460381850) (lf 1114120) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 16846119099)) (node (node (lf 1220629) (lf 1080971124630487086) (lf 1220629) (lf 1220629)) (node (lf 136902151184553) (lf 774711500521963560) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892455) (lf 115458653700116) (lf 1892455) (lf 1892455)) (lf 17249018081)) (node (node (lf 121506840682637) (lf 131952334995540) (lf 121506840682637) (lf 121506840682637)) (node (lf 140750441873568) (lf 7600923344060025405484) (lf 140750441873568) (lf 140750441873568)) (node (lf 16175177963) (lf 108863999754296) (lf 16175177963) (lf 16175177963)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3252619) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 1116971880478834704) (lf 128105521160329) (lf 128105521160329)) (node (lf 50033618231379) (lf 981886979388637242) (lf 50033618231379) (lf 50033618231379)) (lf 8121147479)) (node (node (lf 10537246853) (lf 107212853379100) (lf 10537246853) (lf 10537246853)) (node (lf 130853629116558) (lf 8855193845887406506012) (lf 130853629116558) (lf 130853629116558)) (node (lf 139103053766813) (lf 93467883945996) (lf 139103053766813) (lf 139103053766813)) (lf 139105067180221)) (node (node (lf 5838921751) (lf 15033172035) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 136350717116456) (lf 138001394393259) (lf 138001394393259)) (node (lf 1908841) (lf 115459861659686) (lf 1908841) (lf 1908841)) (lf 3293449)) (node (node (lf 221199) (lf 1135030262339436640) (lf 221199) (lf 221199)) (node (lf 1613957) (lf 123156980039726) (lf 1613957) (lf 1613957)) (node (lf 7584210991) (lf 134153036005436) (lf 7584210991) (lf 7584210991)) (lf 3522881))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 13745036271623) (lf 13745036271623)) (node (lf 129204361732267) (lf 1116978477548142616) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158293) (lf 8265123242996786741326) (lf 64327135158293) (lf 64327135158293)) (lf 66528306077753)) (node (node (lf 11745222791) (lf 927833893154439208) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 131951865233436) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 9002893890470824935436) (lf 1892581) (lf 1892581)) (lf 9335178535360133824700)) (node (node (lf 3959660571) (lf 864793393975787578) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 8265069178910537269288) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712016101) (lf 9002956955159259398182) (lf 16712016101) (lf 16712016101)) (lf 3522845)) (node (node (lf 6509830169) (lf 8264843985735028801552) (lf 6509830169) (lf 6509830169)) (node (lf 127556637982856) (lf 131953878499386) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584211053) (lf 1802332) (lf 7584211053) (lf 7584211053)) (lf 3490127)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 9150359758868735950864) (lf 1368103) (lf 1368103)) (node (lf 14832672909) (lf 15033172052) (lf 14832672909) (lf 14832672909)) (node (lf 16846332147) (lf 111063291478076) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476770955) (lf 927831143100301328) (lf 11476770955) (lf 11476770955)) (node (lf 7315234829) (lf 13825064984) (lf 7315234829) (lf 7315234829)) (node (lf 67626206978131) (lf 81372987424776) (lf 67626206978131) (lf 67626206978131)) (lf 8389615707)) (node (node (lf 3422740499) (lf 981891932693938220) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558553) (lf 1134992876326518812) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 129752305074196) (lf 7852630117) (lf 7852630117)) (lf 8658067521)) (node (node (lf 85837127537679366701088780) (lf 963883580894396494) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135012671898615964) (lf 119858310889516) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16846250155) (lf 129753781469226) (lf 16846250155) (lf 16846250155)) (lf 3391789))) (node (node (node (lf 106501) (lf 3244397) (lf 106501) (lf 106501)) (node (lf 1384489) (lf 9297996761853464100880) (lf 1384489) (lf 1384489)) (node (lf 130855776895174) (lf 136355548954736) (lf 130855776895174) (lf 130855776895174)) (node (lf 13724936103172250566740) (lf 9003074065242245660740) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 86321394720907) (lf 123156241842200) (lf 86321394720907) (lf 86321394720907)) (node (lf 1360112928808026126) (lf 1116998268757737496) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 53332555816989) (lf 134149546344456) (lf 53332555816989) (lf 53332555816989)) (lf 70926889558125)) (node (node (lf 10182981044251920580612) (lf 13087752250) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136351858475176) (lf 9297933724652820332584) (lf 136351858475176) (lf 136351858475176)) (node (lf 7986798631) (lf 127553281785876) (lf 7986798631) (lf 7986798631)) (lf 17248821441)) (node (node (lf 121508719730837) (lf 138551552344148) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 9150449846254446313516) (lf 614467) (lf 614467)) (node (lf 139104396091621) (lf 120958627840056) (lf 139104396091621) (lf 139104396091621)) (lf 3522871))) (node (node (node (lf 4765048839) (lf 3506553) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468488) (lf 8265123208911926280208) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092909203) (lf 8855365002464456196160) (lf 133605092909203) (lf 133605092909203)) (lf 7986667575)) (node (node (lf 1171471) (lf 1008913529384468508) (lf 1171471) (lf 1171471)) (node (lf 1378164162030911539) (lf 8264916049926136627228) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 16980353181) (lf 101164465455116) (lf 16980353181) (lf 16980353181)) (lf 141304224719037)) (node (node (lf 14429642887) (lf 16107724912) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 8264961092519480180776) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282196222757368004648) (lf 129753513033766) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326221)) (node (node (lf 1319055) (lf 756683904919994384) (lf 1319055) (lf 1319055)) (node (lf 15503843527) (lf 927837186387722286) (lf 15503843527) (lf 15503843527)) (node (lf 16175194347) (lf 127556503011396) (lf 16175194347) (lf 16175194347)) (lf 3227973))) (node (node (node (lf 9740061028098481635332) (lf 3539327) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129205167055019) (lf 864783491727163416) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135043605) (lf 9298239990318203011150) (lf 64327135043605) (lf 64327135043605)) (lf 13872528070710259417144)) (node (node (lf 1187857) (lf 981877088682983464) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 9150404801462079504412) (lf 65424633159703) (lf 65424633159703)) (node (lf 1876131) (lf 134149814779916) (lf 1876131) (lf 1876131)) (lf 1056879)) (node (node (lf 10537361555) (lf 107214866645050) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 1008898681950863400) (lf 68723570745373) (lf 68723570745373)) (node (lf 136905372803241) (lf 97867943788586) (lf 136905372803241) (lf 136905372803241)) (lf 3490079)) (node (node (lf 10805813393) (lf 92368640737296) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 12885590080) (lf 1663051) (lf 1663051)) (node (lf 132507192107241) (lf 127558113624156) (lf 132507192107241) (lf 132507192107241)) (lf 3277139)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 105562780467216) (lf 100617059377319) (lf 100617059377319)) (node (lf 120959836651660) (lf 119861129461846) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577880243) (lf 134153036005436) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 1080953530431176720) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884139) (lf 15033171992) (lf 130304812884139) (lf 130304812884139)) (node (lf 12765696388745191309338) (lf 93467615510536) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 16980599027)) (node (node (lf 12013707411) (lf 1116987276527599660) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 9150593952646429409308) (lf 66524279136281) (lf 66524279136281)) (node (lf 958565) (lf 9002812830075578630164) (lf 958565) (lf 958565)) (lf 8657969249)) (node (node (lf 85837127663781805736230924) (lf 1080977173353726030) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1441222253865304096) (lf 138550008840236) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 68727060930667) (lf 107764085456946) (lf 68727060930667) (lf 68727060930667)) (lf 3440943))) (node (node (node (lf 565253) (lf 3457393) (lf 565253) (lf 565253)) (node (lf 57727112241161) (lf 8855301925681393827856) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071970524325265550) (lf 8265006136212335362102) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1135043461982863588) (lf 127557442535506) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537246859) (lf 878296495806578716) (lf 10537246859) (lf 10537246859)) (node (lf 11142328842320922066958) (lf 1117015860944044056) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 68725987057749) (lf 115457848393736) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792889672658288700)) (node (node (lf 85771907383428) (lf 13826023502) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064487979) (lf 100066832859176) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257863) (lf 9003001981259928535060) (lf 15638257863) (lf 15638257863)) (lf 3219847)) (node (node (lf 8117414157133615939732) (lf 1008926174237950042) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 9298086849239174463532) (lf 1663171) (lf 1663171)) (node (lf 139104396091565) (lf 107764756545596) (lf 139104396091565) (lf 139104396091565)) (lf 3473723))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 9298167898639304491024) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089988771729391762) (lf 8855446067257749012544) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16712130743)) (node (node (lf 5301723143) (lf 774711505823563816) (lf 5301723143) (lf 5301723143)) (node (lf 133603213631667) (lf 100066027552796) (lf 133603213631667) (lf 133603213631667)) (node (lf 17181712604) (lf 120955675049996) (lf 17181712604) (lf 17181712604)) (lf 139104664527069)) (node (node (lf 31337759285257) (lf 16913031292) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126003273486385306) (lf 7600923341861002149928) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16175145191) (lf 8117414160427787976742) (lf 16175145191) (lf 16175145191)) (lf 3293461)) (node (node (lf 87971266216078) (lf 864770297587499024) (lf 87971266216078) (lf 87971266216078)) (node (lf 127008023109831) (lf 105565330604086) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943823) (lf 120959567364166) (lf 16040943823) (lf 16040943823)) (lf 3162439))) (node (node (node (lf 92918464454789) (lf 734172510832263184) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633859947400709554314) (lf 1080956277062172696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308438262509764628) (lf 1117015860944044116) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 136905775456441)) (node (node (lf 10035172900632860393480) (lf 1134999476013858856) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957911) (lf 864776895999770652) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892515) (lf 8117315071340380995604) (lf 1892515) (lf 1892515)) (lf 1720445434587955310)) (node (node (lf 12550627475) (lf 1080966176089964602) (lf 12550627475) (lf 12550627475)) (node (lf 103916399599773) (lf 8265123222106065813544) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925227) (lf 108863060230186) (lf 1925227) (lf 1925227)) (lf 3227941)) (node (node (lf 15100813457) (lf 756683907872915472) (lf 15100813457) (lf 15100813457)) (node (lf 15772278987) (lf 131954281152576) (lf 15772278987) (lf 15772278987)) (node (lf 132507124990184) (lf 134155988795496) (lf 132507124990184) (lf 132507124990184)) (lf 3359063))))) (node (node (node (node (node (lf 155659) (lf 3359067) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 94567664025616) (lf 1466531) (lf 1466531)) (node (lf 14832722117) (lf 119860592590926) (lf 14832722117) (lf 14832722117)) (node (lf 7852679251) (lf 120958225186866) (lf 7852679251) (lf 7852679251))) (node (node (lf 1138699) (lf 9664225296) (lf 1138699) (lf 1138699)) (node (lf 3020251149) (lf 927836086473162776) (lf 3020251149) (lf 3020251149)) (node (lf 1540295949585793046) (lf 9298167939321234718810) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 1153058410315284712)) (node (node (lf 79724123619464) (lf 878304193461829676) (lf 79724123619464) (lf 79724123619464)) (node (lf 828762948696850582) (lf 927827290783072284) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1990819) (lf 101165002326036) (lf 1990819) (lf 1990819)) (lf 2056431)) (node (node (lf 8043618171440365453450) (lf 105564055699520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 7600842279266732589100) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040960235) (lf 127554758180906) (lf 16040960235) (lf 16040960235)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 123154966773776) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 123159932829786) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 9002956971651933814852) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 94568939094040) (lf 24740957921293) (lf 24740957921293)) (node (lf 129753983303820) (lf 927841584031383576) (lf 129753983303820) (lf 129753983303820)) (node (lf 990912328639266970) (lf 108860778528776) (lf 990912328639266970) (lf 990912328639266970)) (lf 16846315707)) (node (node (lf 14161240211) (lf 13087653934) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719529) (lf 6715389554328785485864) (lf 106115288719529) (lf 106115288719529)) (node (lf 16443613413) (lf 8117450179329202356244) (lf 16443613413) (lf 16443613413)) (lf 17249050849)) (node (node (lf 88521223348365) (lf 119859854393428) (lf 88521223348365) (lf 88521223348365)) (node (lf 140750441906360) (lf 9150404810258172526636) (lf 140750441906360) (lf 140750441906360)) (node (lf 13429734148749317144620) (lf 134152364916786) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3227955))) (node (node (node (lf 13221601413) (lf 3277173) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 981863889644453904) (lf 101716168335497) (lf 101716168335497)) (node (lf 184725470298128) (lf 9150666024534118629430) (lf 184725470298128) (lf 184725470298128)) (node (lf 2023543) (lf 129757136912476) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 864780749122306076) (lf 95118293082253) (lf 95118293082253)) (node (lf 96218677297294) (lf 756690504942682140) (lf 96218677297294) (lf 96218677297294)) (node (lf 139103322218715) (lf 8117234002149041668108) (lf 139103322218715) (lf 139103322218715)) (lf 139105067245789)) (node (node (lf 1237015) (lf 14631067738) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 119858042454056) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577781927) (lf 101166210285606) (lf 16577781927) (lf 16577781927)) (lf 3326211)) (node (node (lf 270359) (lf 1135026965952036954) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 8855446056262632734764) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298240007368016167084) (lf 120958896275516) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380184383498) (lf 819740897712504856) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 51132995624981) (lf 1008919572671791182) (lf 51132995624981) (lf 51132995624981)) (lf 16577650871)) (node (node (lf 13892722831) (lf 878301994170105896) (lf 13892722831) (lf 13892722831)) (node (lf 1089971177395601554) (lf 117658213859356) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 942181) (lf 8117414146134136815628) (lf 942181) (lf 942181)) (lf 9445872513900345131196)) (node (node (lf 1269787) (lf 1008906383028650038) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 9150449844055423057960) (lf 68723839311931) (lf 68723839311931)) (node (lf 136905372803301) (lf 9002893904764476096550) (lf 136905372803301) (lf 136905372803301)) (lf 3375389)) (node (node (lf 6509830173) (lf 7084252365015470014480) (lf 6509830173) (lf 6509830173)) (node (lf 15637979273) (lf 105565599039546) (lf 15637979273) (lf 15637979273)) (node (lf 8855513644349823500462) (lf 1720402) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 1315106069726691332) (lf 8043555114444149587984) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 14832722061) (lf 138552290541646) (lf 14832722061) (lf 14832722061)) (node (lf 8255332403) (lf 134152767569976) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033517067) (lf 837759150552727568) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 11677319192) (lf 59926403964941) (lf 59926403964941)) (node (lf 135254360244374) (lf 5460866824533992112136) (lf 135254360244374) (lf 135254360244374)) (lf 1153058410315186360)) (node (node (lf 1204243) (lf 963864889196724268) (lf 1204243) (lf 1204243)) (node (lf 1107986125593821334) (lf 1008892084881096732) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852597349) (lf 1212436) (lf 7852597349) (lf 7852597349)) (lf 8658067577)) (node (node (lf 51131384569877) (lf 1116998271643877440) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 113261241024556) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040943819) (lf 8707709972986590625834) (lf 16040943819) (lf 16040943819)) (lf 3244331))) (node (node (node (lf 73733) (lf 3342697) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 7084369458605781860368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717255) (lf 131956428636256) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681428) (lf 8707854102468317904964) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9887652997286160605194) (lf 105564055535640) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 25841409253391) (lf 927847081589604376) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810525) (lf 120955406614536) (lf 1810525) (lf 1810525)) (lf 9298289549712696230074)) (node (node (lf 46731190542357) (lf 12215148598) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565532897448) (lf 8264916056523206393896) (lf 105565532897448) (lf 105565532897448)) (node (lf 7449944167) (lf 8117513229723985657876) (lf 7449944167) (lf 7449944167)) (lf 17249018049)) (node (node (lf 121508719763613) (lf 131954482479188) (lf 121508719763613) (lf 121508719763613)) (node (lf 1597507) (lf 864785692092792876) (lf 1597507) (lf 1597507)) (node (lf 132507057873069) (lf 111063023042616) (lf 132507057873069) (lf 132507057873069)) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 101166412513416) (lf 1134986279256752144) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020455122562727954) (lf 1008908577555513402) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8121147447)) (node (node (lf 11610988677) (lf 981874339434151964) (lf 11610988677) (lf 11610988677)) (node (lf 1071952929991475342) (lf 9297915703657241051164) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16980386013) (lf 6936741460621285212172) (lf 16980386013) (lf 16980386013)) (lf 139105067049149)) (node (node (lf 12282159251) (lf 15033983072) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393243) (lf 138549740404776) (lf 138001394393243) (lf 138001394393243)) (node (lf 66528037642281) (lf 1359910) (lf 66528037642281) (lf 66528037642281)) (lf 3178765)) (node (node (lf 1288047087359016974) (lf 1135030264486920288) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1630279) (lf 131953073193006) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 108864805060676) (lf 7449927727) (lf 7449927727)) (lf 3547567))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 13745036271621) (lf 13745036271621)) (node (lf 102815948431499) (lf 774711497837576216) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327672045637) (lf 9150593980134220103758) (lf 64327672045637) (lf 64327672045637)) (lf 13872528070710259515496)) (node (node (lf 13892706439) (lf 92369916166184) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 136349911810076) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925349) (lf 115458116829196) (lf 1925349) (lf 1925349)) (lf 9445872510601273245884)) (node (node (lf 6107144219) (lf 927843788759089210) (lf 6107144219) (lf 6107144219)) (node (lf 35738221912093) (lf 8855364989270316662824) (lf 35738221912093) (lf 35738221912093)) (node (lf 136904835899561) (lf 120957419880486) (lf 136904835899561) (lf 136904835899561)) (lf 3359007)) (node (node (lf 4362346513) (lf 8855139796094808195088) (lf 4362346513) (lf 4362346513)) (node (lf 127556637982856) (lf 136351925076026) (lf 127556637982856) (lf 127556637982856)) (node (lf 7584211049) (lf 1900648) (lf 7584211049) (lf 7584211049)) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 95667175669776) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906414733) (lf 16107044948) (lf 15906414733) (lf 15906414733)) (node (lf 16443662547) (lf 115461338054716) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 89619862028304) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723149) (lf 688152) (lf 59927477723149) (lf 59927477723149)) (node (lf 12765696388745191374922) (lf 8117233999950018412552) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 8389615675)) (node (node (lf 5570453523) (lf 1008900885470511148) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 8265123215508996046876) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693637) (lf 134150351650836) (lf 7315693637) (lf 7315693637)) (lf 8658034801)) (node (node (lf 85837127663781805736280084) (lf 981897979403911246) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 123156845821996) (lf 1581121) (lf 1581121)) (node (lf 15772246187) (lf 134151828045866) (lf 15772246187) (lf 15772246187)) (lf 3457325))) (node (node (node (lf 4630618117) (lf 3342701) (lf 4630618117) (lf 4630618117)) (node (lf 3825541159) (lf 7600923328666862616592) (lf 3825541159) (lf 3825541159)) (node (lf 113813011087502) (lf 138554572243056) (lf 113813011087502) (lf 113813011087502)) (node (lf 139104933028083) (lf 134153707094086) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95117487743115) (lf 138549404860440) (lf 95117487743115) (lf 95117487743115)) (node (lf 1360147563759878182) (lf 1117005965339246616) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 68725718605909) (lf 103363220307976) (lf 68725718605909) (lf 68725718605909)) (lf 68727329235005)) (node (node (lf 10182981046450943836164) (lf 12886237248) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1116998273120780456) (lf 95668786282536) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6912794663) (lf 129752305074196) (lf 6912794663) (lf 6912794663)) (lf 9482761497348356702400)) (node (node (lf 121508719730829) (lf 1080981569252753494) (lf 121508719730829) (lf 121508719730829)) (node (lf 680003) (lf 9298023798844391161900) (lf 680003) (lf 680003)) (node (lf 16175177957) (lf 127555697705016) (lf 16175177957) (lf 16175177957)) (lf 3359035))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 9150566924451595370512) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361344659) (lf 9150512907644345892928) (lf 133605361344659) (lf 133605361344659)) (lf 16712130803)) (node (node (lf 3154255887) (lf 1080953531236483100) (lf 3154255887) (lf 3154255887)) (node (lf 1378164161762451474) (lf 8855211860285916020764) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1135030266232520860) (lf 103363488743436) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224653533)) (node (node (lf 14429905047) (lf 16644333688) (lf 14429905047) (lf 14429905047)) (node (lf 846779546229620890) (lf 8855256902879259574312) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 13282196226605860044840) (lf 134151559610406) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3490065)) (node (node (lf 1269911) (lf 774698303697911824) (lf 1269911) (lf 1269911)) (node (lf 13893165191) (lf 8265069182209072152622) (lf 13893165191) (lf 13893165191)) (node (lf 16175194343) (lf 129755526299716) (lf 16175194343) (lf 16175194343)) (lf 3260741))) (node (node (node (lf 92918464454791) (lf 92369916026920) (lf 92918464454791) (lf 92918464454791)) (node (lf 129205167022219) (lf 927833887449874456) (lf 129205167022219) (lf 129205167022219)) (node (lf 12544308438262509879364) (lf 1008926169741606996) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 13872528070710125199416)) (node (node (lf 1140973581) (lf 1008898686447255592) (lf 1140973581) (lf 1140973581)) (node (lf 11437512781245968695318) (lf 7084387479601361141788) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1925351) (lf 91269397528596) (lf 1925351) (lf 1925351)) (lf 1007735)) (node (node (lf 10537361547) (lf 981886984287633466) (lf 10537361547) (lf 10537361547)) (node (lf 106115557187757) (lf 1080956277062533160) (lf 106115557187757) (lf 106115557187757)) (node (lf 16175145129) (lf 101166478721066) (lf 16175145129) (lf 16175145129)) (lf 3522847)) (node (node (lf 12953329821) (lf 6862945479326081286160) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 117660629778496) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 141303419347177) (lf 129757136912476) (lf 141303419347177) (lf 141303419347177)) (lf 3391829)))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 96218610196615) (lf 113259361976336) (lf 96218610196615) (lf 96218610196615)) (node (lf 129755929673868) (lf 123159664394326) (lf 129755929673868) (lf 129755929673868)) (node (lf 16846315731) (lf 108864805060676) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 1116982327450206224) (lf 13624369291) (lf 13624369291)) (node (lf 130303739125901) (lf 16107044888) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510733439179) (lf 97865662087176) (lf 121510733439179) (lf 121510733439179)) (lf 16980599019)) (node (node (lf 14161191059) (lf 1116999921515298860) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 9298167905236374257692) (lf 35737953443865) (lf 35737953443865)) (node (lf 827461) (lf 6936804515414115024916) (lf 827461) (lf 827461)) (lf 8657969217)) (node (node (lf 86322065875085) (lf 1117005968225271886) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441222253865271328) (lf 7084369473998944649260) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 68727060930661) (lf 1458226) (lf 68727060930661) (lf 68727060930661)) (lf 3457327))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 3825541129) (lf 9150449830861283524624) (lf 3825541129) (lf 3825541129)) (node (lf 7584096335) (lf 8855301946572114755638) (lf 7584096335) (lf 7584096335)) (node (lf 138555110105330) (lf 129756465823826) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 11610988683) (lf 10940022812) (lf 11610988683) (lf 11610988683)) (node (lf 96218744414351) (lf 1117024657037197336) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555767837) (lf 120955406614536) (lf 53332555767837) (lf 53332555767837)) (lf 114852675792889672121417788)) (node (node (lf 10470203538) (lf 1335380) (lf 10470203538) (lf 10470203538)) (node (lf 32439015923739) (lf 102265856147496) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257831) (lf 93469628776486) (lf 15638257831) (lf 15638257831)) (lf 3260675)) (node (node (lf 8117414157133615939724) (lf 1008926176385433690) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 1008900880974118956) (lf 1728707) (lf 1728707)) (node (lf 16175177901) (lf 108864268189756) (lf 16175177901) (lf 16175177901)) (lf 3506491))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 25841543503883) (lf 9150666003643397701648) (lf 25841543503883) (lf 25841543503883)) (node (lf 1089990970752647314) (lf 9150593972437638709312) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16577880279)) (node (node (lf 5301985295) (lf 878296496611885096) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 102265050841116) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101296800) (lf 127552744914956) (lf 15101296800) (lf 15101296800)) (lf 139104664527037)) (node (node (lf 10330320810210796666888) (lf 864791194952532022) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126002723126591642) (lf 864783493069537320) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 132506789404841) (lf 8707709970787567370278) (lf 132506789404841) (lf 132506789404841)) (lf 3326229)) (node (node (lf 1318945) (lf 1116971880478343184) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 12214501430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 127556637229126) (lf 16040943791) (lf 16040943791)) (lf 3211591))) (node (node (node (lf 9731907717) (lf 756694357259911184) (lf 9731907717) (lf 9731907717)) (node (lf 8633913990596238000266) (lf 1116985074618007576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 65426780905495) (lf 1135030259721961556) (lf 65426780905495) (lf 65426780905495)) (lf 141303956283625)) (node (node (lf 79724190736521) (lf 11544059948) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669491) (lf 8265006121918684200988) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990891) (lf 9002758786880050085908) (lf 1990891) (lf 1990891)) (lf 2105595)) (node (node (lf 14698111123) (lf 1080971125435793466) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021037) (lf 8855446054063609479208) (lf 139100906021037) (lf 139100906021037)) (node (lf 7449976939) (lf 111062083518506) (lf 7449976939) (lf 7449976939)) (lf 3260709)) (node (node (lf 15101075617) (lf 8264898028930557345808) (lf 15101075617) (lf 15101075617)) (node (lf 13893197963) (lf 136352327729216) (lf 13893197963) (lf 13893197963)) (node (lf 140753663541484) (lf 134156257230956) (lf 140753663541484) (lf 140753663541484)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p33797 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e27cfc631078e21263ec884899ff044409a4cf999f233fa3aec75d10913e762d585b50a150fbe02d83ee858b1c2c16281dc9f37019c2a483de9f3303b40748026878f0ec41e34f9789f6006c1174f958e42136a7c9cd111b8e062c66e4f898e4212fc0978a751dd63e227c8cb510bf13e361b28f8c9ac311a46924cfb88ea388a22ec3bf08b933e667c8cfb08ea358267cc46d08d233e27c7c36f1f1b12fc6204f8b81ca3a327c4c1e506ca3e1e0b681969c4b11b471241c78e323e0c2268807101221ac43088150ffe136c0e384849f0b1c6425f8a7503ce20840cb876d8f9e1db214bc197052e0652620c1f318813e0e0b9869b1f03113424d4f7f8d460d625a8c5d70baa142a552c81910a3214c4284a7583ce12fc26d4a73954a2d4453a831714e52d46191831d16a12a96192831b06422a927bec53f0af53dee02d8e4380820212718cd3d1c6211ac7214aad8e021c143724135876200ec09a8f29078d1176311845c94ff2ab453f40bb82ee02ec0dc4d6d8e4a16f43734d678cc6123a67fccff1ada11ac6b34deb9bb2345c2358dea88bb04a422e4f798e4a3b2c7b4850a98831c8426d8ed707392d9e0b7844d09312d661de85970a152ad627d801b04612ab6556831f062a2d62556cb670632310253fcaad14fe0c4c55a4f77823e117a7bac013003602127b9cf691ed53dc6020813d1edf005c0424f6d8e06161c3754f6b80b608c27b4c5470a861c2a7b3c26906b13d962358cba9ec70efc08f845c9ec31a8c1ad4ecb8e4a3b2a7afc72907513d761df845c8e9b20b4409874c9eb70efc1de86a1099212927acc2030a7e08b23a4c0d7057514d629a860b05e213ac10d874910493d5e0fa838109aa3d4a7aac6a306b93d4e0bc81be9ea3165c050827e9e9f07d406381089e9b07dc1d24f4b999a335c1468ce09e9314442aa4f4785923d162f185df0a153d0e04482669e831cc42714f3f8e6a0eb279ecca101f6335279dcf3b1e7a2f741918be49e7b0c5418e8bfe9e772a84548831715253ce638286ff0d1d3cde38886bc9e6b185430c835e8e8b0ed42c287451e613cce30a861906b13cc604782668fb3204c3ec475d90261d72797c5270dbe18f2796c6e10c7d3cae1d8818d07923b0c794c7db0ebf1f043af4f2783f21bfc26884e09e4b13dc27c86ae9e4713bc27886ae9ce315247384f218e0e0f4c21a4f1f8a4214fc7744f1d8e6a07fc1d44f1b8e6a138278cc7290dd53c5e39a81ff07553c562e680d705713c4e07281089e230e1c787c72907553c3638981f31e170dc41ce4f098e2a0e6a783c1fb07553c161d8851707893c0e3c687788eb304343ac4f019dd21c8c3854eff83fa3b9277ec7351df91e9633e86850e15043642c87a4820f04340ea81069dfb07fc2714efb81ce041277cc51d0a3238d277bc2391a951d2e3a587d29deb00c41e24ef38776018407883de9de30bec7384eef804e39e416f830a9ddb1f0c3ccc86b0f313bae40b876990c21da2774c69f0d3a142a773c1fb1dcb03940854ee38b1e179a117c203045d39c61018e709dc31cbc19483ac9dbf148c341857a9dbb0eec0fd810b00c2039c1ef4edb82de127276cc5cd042e0aea73fc0f11cfd3b5e3e5881d903e207276ac1fb02153b4e0f9839e9da3011474080269d9f1a6c0b983409d9b1aac765c5d50e153b26311812905cd3b1e07281fb02053b16309850b0387196432041c1838207440e14ec388ea044409b4ec18a26084275fc2391d7b083c75dc0731d731dec3a5c85b0e953ade2ed85fe87df019c1f746918d461c2a346c6910e021a3275ac7250dc900ae01580fb01593ace39d87d09d6300d414a82129d5f16042d34ead8b060a3c2d34eab81a6067c0d381dc9d530d2c0ee4ea7878a16a4752c7d5106b213441a4ea38356040406947418e82211c3194ea18cce055c18547e78fce21643e843c98a3600ec23a83c89d3f17dc2fa870a9d3b11b408981369d3714741094e998cce055c2464e9783ce073c26d876f10d620523adc1370efe20ec3ad474f8fce21643a74e958cf219fc3854e93829619340b186751d231d8c40f88549d1f17642ff4e8d8bb60b323d6c1490c9e0be433a87ad10d6213a0a2c6a1095104fe0a2800f027d3a2e04a80d29d1314fc124830100c608c2301ce81027517f62fe87030c053a1e2c085a89d0b142c2f386150e153a0e00187889d03046c08c81dc9cff179421c46ef8bca10f2376c6ed0dfe1bba731c2071cc51e2630482d68e931d243c448298f0e1f9640987e48fbb21643f3473b8e761f723fac7dd10b2209a3c6c8590f191e463c887e88fd71d043fa47df8a620f4239ec73d10511e4639e87de8e8b0fe43a287908f4f1f9c42c88308e8b1d143f5478590b21e123c7c7a7109a1e3a73ec11f028539ee0a88155004d39e60a9814f004d39de3508e7582f612a2739c5ff0a421802738c067046139be1fd84389cdb0de4735c1f7075519160e6869706861afc03ec7b710d6217203bc07700fa009a31fc64509e218fa734cccd052a3622733c203057e09e2732c29519c5398e08e861905cd39860e981d7037d397e101801b09f608ca72ec1d503b206fa72dc2fb0665396610184f905ba08ca72bc6ff02f20d6a72acdcb0be23722729c05f00c60772728c0450285323e0178039006a323a727c297051a3332726c1f30735) (ReplayFast.packedGroup 6 0xe4c26080a70d4e1c2c30e885b081a104466e485b887239fc0ec80eb04fa0d7a0b2cc390e6a1ccc7f58c3106c207ec1d683111f7e2e6c8238c0d02ca0de442d80c917de2f44083869701be09742e8806b05722a843ce879b03da1d843dc83430396058a0b2c7350e6607ec7df8c391fd630c40b28392a08f17640738e8f0212104421c416595de059457784c11bd941161448d3e82cb1ccc0fd83ad066a2a8426081e706221c4c4ac8957208a01ac26d8165103141160fd87331dce041c08580c5082a02e420c81db01c60fcc01385ff0aba0b6c384822f061d40de0fe8fe6a05f14fc1174feb8e6a1cc47f58fbd899e13720b2c7611f7a0592813c1f909a613827f5cefd1fd5401625784c5185630640b786950936065c23686bc9fd730e45ff87150e6a1cc45a68361207e2bbc0f28feb07393efe1bb85bf201e032c3ef8eb701c20a9c2ea82808e6f3efc07e4735986a1cd46189037204e1cd4618902f203e1cdc1c08bef071203240fa9004a04f407c39a8c31204e30d2821c17b09551cd639a903f89a240e60fc84de8e6b30d481787350e4e30e4381836115de2ffc0f2900d0f961f043b587c5108e40e48218a2b0886303426f81d5207e10e2821caef17fe079480687cb0f821dac3e28847207241060fe84dea07f0fd41fd8c2b207b05bc25d903b8d2a127281cc4af098a30ac60c816f0d2a126c0cb846d1e6d40de2228a2aa06b2bbc7f9903397fe0d84620501987f612aa7f5c7cb0ed62a8419c831f1fd64062818c1ff09c140be80f8fd1186230d4222843f14563034816c0c903ea401a815c3ff014540a61fd8e7ea04f07dc222843f14563034073902581920422322c6970d7e191442e87990571407e80f8aa0a0470fec810c1850d5a12aa80fcaef027e306480ec12f1a1d406e1e98436a0330d846da9017898a30ac60c816f202b04bc0cb501383fa138a808c15f0eca2042807c0cb021140360f2900b8e3e0e72804c0711541401e0738108a00b2ffc1b081f317361c841ce87c30f3230d408480d501ca2f442e6825d0571400e07282caa0031e5c3e44fff8e420e727feceeb03313fee2208445186a30347fcc5bb1d1d3fde0728fe09feb015c0424e6f81ce39ba7f9c4bf18313fc642486349fdf1dac0cc4fed8d4212aa421c7cd10853fae25784dc9fd307f42704fe7899e13823b1c7630f953f960b786951f01210640e88409fc703941348fe18bb60b2a7efc5e505953f762e882ba9fb71fac3eb4fd98d2a126a7ebc4db0d7e3f5642388169fa703240dd4fd183f2138a7e7c14b02c13f3602e83e89f9707dc1d64fc980ae01640ee4fc78a4215ea412c1cf10493f162ec843a9f7f07340cc4fb5802a02127bcc21717c93dce28d8f9e9e5714847be4f1f897a306277ac5d90bf13b2e1e9848e9d871a5476d4ebf8bb21802755c7131d4f130426d4ea38bb60b2274dc1290c460ba253fc5db0fbd29ce0058017028521d635e85150d7d21ce1018f7890e30114755486f87623a9a436c2031f69071e32681c690d7080c7b94861805e3afa42fc71909b51eb618e87ac90b707dc7df48598d3e3b2a3a2c08f0e89214e5398a7e909b080c78f483f87623bd240fc03b1e551f7e39985fe87670ecc3ef481380723a6a407c03f1d451f3e01d8ec287f30ed41fc43c587620f121e1c3b107850f461d983d08ee31f3c3b847cd8f9e1f323dac7cf0f691e8e3e787a28ecb1f3c3b241cf903e073a3fdc81f0ff51dae40f876a8fdb207c3f647c1903e203a3abc81f0ead1d8e40f876280131f0400447838f821e0a3aac7c10ea91eae3e087aa8e87204c3a147f390261fca3a9c8130ea520f641f883c8f3f20fc3cf4797907e1e5a3fcc8530ff120064298800908f218442f480990c220223fbc8610fed1ee643087b88f2b21843ca477790d61dda3a3c86b0e8d201e43588068ffb21ac3fe47b790d61eda41dc83b108d1fc642687f08ea321343a845d390b6174a3f7c85b0fdd13ae42c84ea8e73216439c46fd90e21bf2434c8750df920e643686fc904b21cc37e482390de1bf23bbc8690df9174e41c85d289d7208c2754775904a13aa0e7c775039d1dce3b981ce8ee31ddc0e7476f8ee2073a3a3c76f039d00263a380088e871d0c004473f8e7e002239cc73900110fde1da83f6889f0edc2274f9583e63e5279fc1ff1e7d3db63838f6c9ed7080c7b54b59840a2d627abc0c91ead3dde1df8f769de315247784ed38e423b4a798c5851e613e6e0fd8f1287930ec41e44eb18a323ac273bc4cd1ced09e6102827884fb081413e427b840a09ea202c3bd080911661df84588463080c118422d840608b2119c203046509fe102827e9ccf026473342e3840e0b8a173c20705cd11861df846088b70efc22d422b840608aa175c20705d50b9610382e485d3081c1744281840a0a021efc3bb07bd117e1df845e9cdf17647374f5187763e6a55ac2051ea114262848ab49e2307dc7884ec9840e3b22744c2031d113f0e291863c9f83176c3004fbf81923c4a3acc11105ae1d6409b4fbd825e30627ddc10b00be08ba7dcc1611f6f20643b0c8530ec13ed611582310a860b2a7d9c2c701da03940424fb180760f1a7d7c1371f5b3ca41e34fab8a4615ec7d4c4f90c791e2e429878a9007207c40147af90a61eba7d3c05f03b93e962ed85fa9f4701c46504fa182f2)) (q (ReplayFast.packedGroup 6 0x42a61eb8436a14f04740a050a589de13fc320508f84de423a851c3d70875428634f827ea13f202440b509d873a066484dc76b0f95426682883c6a12f1c942de8eb6a12b15dc2ec9062a1270354833c5bf05553de67bc8269075607440ea9066a123089c847c2db004d42363998f069ff305b47fc417582ea05dc013508b82fa07727fcc36d1ff13c3e0fd8f0ea11305ec0df508782f23d52842c52b0c81420e38087050dd520de3aa8836a10309746bc507f8cbe1c2a83ec6a706b641ee30e870aa0f307dc83bc733075541d62e882b8a0e71554838c73d0ef541be38182cca0d305e4834506d8b2a0a02835c3730e2a0e72132c36d04c93de613486ff0e060d740ec8f78a0d309a4833cf7920cb1c1c1ae505b82da3fe634b83429f6f1cc427048318b1a09ea39ac5db01ca180482d810a81ab20c47db8735106203548308c3084131c5482f40d59456110460680d51ff230e206ac0d50e6a15dc32985d920c620c4358838d02f2419410480d50e6a15dc2ec906317fe0d842598c40a0cb035439a85770bb2418c5ff8361095e3102831c7330c0141863988fd0a0bf0e7435f905d908e1f1282dc24b1d19416610e830d03b63a327fcc7350e4a3fe282bc0c917c9409e3939026a06b1d543ba50318d4240660bd90189f6f03245f280d497a33edc0b14aef8aee3bd2418c83115de2f4481b8c3097a320c406a8bd115de035421f8c0d0106039c08581fb20693fae16382cd0bbe09fa577c83101aa2bbc5e8cc350b763c7a577c83120ae30c45778bd1173628ac05381e306c2110c60684cf20622ffc1c58aa1201a1a8c60c87cb1fd604bc3b58c2b02de064a818c83120ae30c426787272061415e5158831088a30d47fdc7251ff5415628f9053807a0f0c10890518f061f6a5e8c83117a216f478f80d4a09f15dc7d250378e4e40da1cdc39b20931d8c0b14fbd9cf20c325e8cbd1202e03525e8c83117a23afe3938fbc97a330d45158445186120c675f8c3110620e541c99049186a1ccc06a8bd114561ccc0fd895912ae15dc04185fd0c02042c77381070b6e16b42eb80e101c60314285827d1fe6009a826c6ad09592f4606a844117a1412e2ed85770c01412606a8445145607ec21f8c0d208f020c3c5503381063b9a804c5b90a15030e06180b7004d20c681990091869194e2df85fc84cb1a5c0b684c10e26079c40a88170f6e1da442383430682065c0cc86bf0d7a21d404485830c1204442d388310f1a0434275826505ae194c2e78776a0673afc61880d5088a28ac80bc0cb17c940267a780d49fe71a9c7f9500581c6042a7f9c17d05c20d7a7f7c0e51ef309a41654ebf81aa3afc61a8f1f0b7e3bf41ca4ebf9d7e28ac7bc8c389fd70fec0c284aa9ef31c4457781e306c23bf45ff900d0f961f143e0876b108e4014550813f183204bc2618d109d7f07f475f8f4118693d3e2df8f1f8aee17f276dc405083d3afe0fe8c3915de03541b0871117ca032c5cd83950b463c6c25784c5154230ac0f08695202e1afc433c76d10cd2f96041810697a330342bb8ebe8f17039c085424582e61a6c1a140d58e6a03543928feb186216ec7fd8eb714562f441228aef07020e2426a80c917de3c7c5cd825d1cd109167f58c3106c23fcc5a68feb1862035439a87250b7617fc7f981e71d6e2f447478c0d01be17542e48361070a0dec5cd827b17de05b412e8e69057202947f787a082cb05cc24e40d5848a3fac618816517fe07cc61c83611ffe1f0c3cc878b071a05e406a8a2b088230345f284af096608225f2cfeb186205948194b4d98822ffa06acb4d12b2255c0fa80c9020e042406a81db01ca038407380e317a230342e882bb00fe085410b802706722f9416d83068f170d847f58c3102ca2ffc0f982451ffe1f0c3cc873518720df406885bf208e17f43818edb145611046068f4f0f1612bc259842107f630aa7a7c3e5086a10ec1fe83ff01e2216e14082a68f1705945ff824506c23fac61881f31ffe1f0c3cc8735187203442df8edb14560df45f78f4f195e1e2c42d4f4fa0122d3276dcf4f01ca2f44824878b84b60a9a39bc0e51e9d09167f58c3102ca30e45778395071e13041b08feb18622ffc0f98b4d1ffe1f0c3cc87cb0ed61f043ab8735048a28ac2208c0d0b7e17642fe85690aba402439b80a501ee0a9c3c5825b04d20f945e8843505720fd41fd86f91db630aa3c5ccb3067625644ab8c91054e03dc758825b04e209a41a287790a162f4464f810d0c0a0ad410b82d4848b0d847f58c3117fe07cc5a68fff0f861e643e3878b0e6a16fc06585fd020e153403590470e020a9c12d8269068a2f44824810903a62a8419c831f06163de4122504981aa039c15c85d11819411e39a85bf0bfe3adc74785c917a2303415380df04b60ae242dc4af10b53efe02d822e9e3f09ec13c8ab50b5a02f4210485b8d2e1c4c2658c2b02e60d0c3df881d09b5082661586ad2031059639a8feb186205945158441181a176461c87330e262d341b0895912ae3a3c73986010b3616fc2d6855d1736142c105820910b60de40fb8bef075a1a5c1888fbf1e3e15347f58c3108821c4c5a683610d7e218c3c5904700d60f9c1f282451ba6377402a8537078a3acc1e85047a01232ba7dfc6970b3612bc265840d0d7e30ac60c843510ca0f4c3e08f831845216e5cd8c3915de) (q (ReplayFast.packedGroup 6 0x42760f2909ca307045c8c151858a3e00f410950998a3e00f484c51838c22113a8c0c6dd22ff149c321517d8fb245ee28f803d078916a62c185a8a2f30d9c5c6513d8a4e44f28bbc7cd10ad1eae16c87758f561dd25d5c373175545d62cd82a4a2a313bc8b247a985ae45443d44075809e08e403a45318a6217c42a9517380e61d342a94267867a099a8b8c5310aa51e463c883f8a2df185c285516d80620f1c3a58072a2d70aac151858d050145068a0820ea2d30c741918b9ea25f44bc59e4cff88ea33fa3bdc03d0ef608428b3c66d01a9459627f863ca2c7002c00b81409e931b7c321477b8ef61cf47a4516185ca0b8c27c80170465457e04a8280a2bb0224056515b8b2e028414051598b0a0fe23f1c7eb0fc541ce28990731d81455e06f81ce93b7276c18b89dca2ab152403382329d73057475c51538ae61a1a8a7c51f007a453a84cd099042545463ec83c6a29f450410940b18f021d4c0584c638c2e18ea3c7c7510159099e000800304ce1e3c16c4c3f98c60c7461f4ba7976a0c545d3514d8c320b928a5c36517e1452641b80b0a28f0224058477d867a160c7a147518ea21df28a2c6830dbe18fa8a1c21122831e043ec83c4a27f1b7431f513d8c2e1b74321513b95c22b7c1b38af0a273025413c4f498a623d2289bc11f028144d61098631226720ec3bf51318c2e3dda897d12f06260c64549512f94e20c545a0512d80b608aa895c6970eed414601e83c320a2083a894c20504060b22893c455092141ee310907aa24b1a5c35f512380720832890c7311fd1447e16582cd04da0884285511d83fa3d0288dc1d50871446638087090bf5445e06481f5037d3ae6017823f0a3a01d603a8eb9042144560c286ad09513fee3898ffaa2271cb4345511181c2038c0134fe78e4e3f9a1a0c16d0d2e0d02887c1ff1e354436332830ea2170e0c1d5510983f643fe19690fea0b70dd412e905aa20f13040cc5105829619342425103887e2a1a880c4c116f543fe39783aca1fb32841218db69da302541028ed0a1f712ec25c8c7e9ffb079c0b784b51ffa136a87cc31d0292193c17c50f7852a335287acdf1052a336a879c2411bdd43c60ab849082c707b40b150ef8c9a19c2091c1270246077279bc695096e3cda876c17903b9428e07785d9214543ae0bc835ca1d305ec20084aaa1631bfc35386ab1ce6142a644ca3f0882315a639c4bd188131be13e85dd2161297e06481069487290c6448a5f088231ca521ca43088a110c6374a4394b610fc52148498bca03c421d462d8a360f14424862ca05705dc075902aa1cf335c1438d78a1cb0f8c1f08252848b0d8c12e8244a1c70f8c1f08258a1c306a474050df8686436c1ce4fff84ba0d8c34d81731ffe43761a190db8f721f1286cc0950f2d435e041810a8f2f163413e47938b9a0d8c12e82990f261e5c3cc87c9057207248054eed9dda0ae2843c381210d43560f98ffe82cb1a6c0b25031899240c237ac25d06c60a643c987970f321f2415c86f50739434e26a86eaa1a305e47b050cf8c321902611c1ef1e2a1c7c3cc87c3073d089e34d8c2281db03b411382cca19b00fc06950cb8a4e18f2864c04f04353de62f28f78a18f076c18750c58b2a09fa860c6950d7d42de38286610cce3d8c25450678296073a80fc157091d3fee26d8fd50d79191612e86449fbf3e641664fb7877e0ef42534f7981e20b32611c25d1e2a308c1a14c399cfe2ad451544038806060c2554c3587f61bfc3818c318956076421c4c2b8e021c0c5cd486790ce0662611c7b90f351dbe3b0876e983308bc1864c0d90ce1af25ffc04501a52fbe0ec84aa969b087416482c70e122d325cdc21d059a2d360ed830c82e305c41a04aa186ee3de2515c0f11fbd25663aa87da92af1cf43e940d581aa255c51540d592b2407c5a68c351f6e30c406a81f1088230342ec8ffb187230648338bef03aa07dc811843b17fe2a8461583d306e212cc6118b9b029603447ca81c1103204b43b0815f212703ec6784ffba03e2d3461a8fb71ff630c2833d01f169a30d44ac80d518322fbc7a980d117360dc483c8bfe983330d480f8b4d1f6e30c42208c0d0bb225641b5836717362ffc2df87de92b330644abd01f03ea2d3406a895912ae0324082c1c11cba06fc86081049833407c5a68c351f6e30c45158c191ff630e260cd01f169a30d47db8c31145607c48338bff1ffe1f2c40e8c19097a3e52833d01f216e30d27dbc1f91f6d30d661a9067212628aa861c0c91df5424e8498c0d203e07d45a680d512b2255c0648efb038206fc860c04100f205d2849d01f03ea2d3421f84df1861419e5a6901f088a40e4618500fa0920e7a5a6d01f01aa134426a8c3118722d3484980c9201e30d48468bff06e2419a807d01f019207d406a843f181a039c77d807f201e2e6c1b58bef02f206e485ece810281424e5a6901f09aa30e42688c311456111461a90bd17fe0dc48498b9aa17f01047e48026a127407c0689092a17b407c2688c311456111461a90b781aa41e25a6d01f09a230c42578b4d203e134461884d51872132c6158695095e035485b9079186942ee02090b99f92021285bc1f70e26111421f8a2b181a039c8078b9b1542168c0f68fd6a16b3f5426d50b383b2042a833d067173542c62cb8438a15f148c32050ad8e4e1372855c5bd0bfd) (ReplayFast.packedGroup 6 0x489a96bc1d7061d0bde0a482f6a5ab12ac252817f1eb94b4e1b78aeca5a3193424352cf843a0cca17cc7af05f145c694381dc80e7014403991709daf011476b52cd818a39e2965c64f063a19d2964c3d30bcd1dbe3b78160a58f04940ee52c5830a05f422f52c382ae0c32960c03d04214afe428866ea57b1c1c38192bb87021baa8a0c03d22814ae60e9848ea56f06dc90452b5824a4a4a959c1e506e63c22958c12308bd457621f8b2e8ea300d48ae8751041d4abe0b788672181067694a84aa8337066c0e2819ca3bb477488347438396065a23dc44b08f505ae0b58742a55b11d484c52ab9ea23bcc16352a9895a135a953cc0b14523c4e2208c2e9c9b3c4c72652a582fa01da951c0d513b20c7450c4a0181aa2f8c18e8a9e93f728044fd8b65887e27fa5abca7d16ca0c545ab4e4d9c9a04221cdc1eb07354a36049928ca54306dc20d529f8866106a94ece9b061d4a6e26486e4a53306141af529780ce08ba945c06325154a0e027803098bb03a49414c5598aa110462e528783b24a1c1635295830a05ec1c95293868e0ba293fc7070e0649fa412c64f02922092948ce8903b94a3e02d8059061d037600580dca51b068c0695277808a49da945c30104614a2618b8a828f53182408887a8a50f0d2c04e8feaa50b0d2c13f5283812a0b1a940c37b05d149fe26786e49daf06c4301410383b6040a726c0e70bcd1d367ca8ed71c9901ce3a68072a4fb07ec1d6527b825e2e4293ccb9d01aa18ac5c85277836204ec3a5c01d01a502ce0648394815f0874186400181660004057403180621d2a5ddc44117751d2e039874b107d49d607282c6a4e70b042f3527181ca49be0fa810a8e7f022c39f526d82420b9a935c6091ee549a6304811105b1255e4ab83c4a4cf14cc2a9526596d20dd4562526383ea040a930c1110f11497e59a8ac106e62ca292ec09d04f91eae160827a876f0edc3d551898c22462288fcf45223d42c638390b0a123081c8484eef8a0a3bba921c65f248547de01a91f68d6f119c35b50538a22414a92dc0370789467e387919ea0a3147c828477b8a221dea883c1e7220d48c629c9230a437079c90d51ff896a47fa92cc03904213ec62888fb08efb0a343be50fb896a43ea834c37d20d13f9625c8fe496cf12e45b347ad8e321eb292bc733075948ae0a9922aa24f197c893434186da0d02874c4cb21d141ae0f2906aa033132c80c4f1b83f63c6a726c7211c99436614f90d8a4ab039c7e2525383a207640845251a4a2494c4c1836511b1494e1b38373118949464b6899106da231a927c207040a49361c68395249705e41af47eb88da1faa924c51b078d491e7f58278a48b06d40a152438a0e141473d802707b6123a920c4b11f2904160fa8104a47f0ffc0758436a03f199c80f523d8a7214ec385510b83ee442a17bc64f05ed48ee04a8091059548e62fe9237882e041a91ac1d703a606ea919c58f080948c62c385210a1548be3848155091e48b603081dca457088c1865229995a03ec66d5227828206ea912c1110eb5488e2208b96a44341ec174521f81ce077290ec1eb02c1486e25a84da93a707940f781eb13a5486625f8d32a42f2b845fa9215825e2a4a909c36515d548461c28f0ea41f1774285520d898a0fec61a84e103a2075425587070871482e04a827ea4131c0c38386e4a40f1c8c343520583fa0422861c1f52185480e0fb83a8a3ff05bc8ff520183ce065a8ffc1e7033147f618b831515791fae01c87eaa3f718648c751f98c3218f23adc0390eb608428fbc2950a1947d65b58b75087e2dda8d2d1a5161d31a63fe884e949731a463d844114951f963f28780a3e706c45ff51f1836204fa35bc18f0d6e1faa09ac03b078e1f44086811105ae43e409a51efa26608428f6c0c9027d3e7e01e8f9ea3d7011485351e9848e3daa8f3c09504f93d262938f48a28700f48a151e585f60b928f1d18d07d14786173835e8f57045c30887aa989b124c62651df898231da8eec76d10d1476e00e800d0281476617d822a90c3013c43051d78b760e528eac11d0275474e21483d08aa315443e951d180823dbc0a051cf8b1a09fa8e6c58509d5472e59491c983e61c841cf8ed71f291cfe1da9183022e1cfa8e3c58d0b8d30b625e8c2ca38b144c01a8212a307124c8c145518e7a15428e1c11d05d11f8e30c87e2a38319bc74ec85110450f4602a853707a11fae303875d1d391cfe3f5873ea37f06d409f51bd864a3a4a8ddc1b70dcd1f5e3a087d690df145c43751b98142165c20251b7823a46d630c82e881bb005406940db81b6037439c51b3a0ba1aea8d8c04902811d763ae8632a35f186432151ad8a3604d283ac0df20e946ae2dd85fa9ddb037c2e88eeca353417435e51a78e261b0a8d2cb1509662c328d1c6ad030a0d7282fc7150d2a417a8d0c20304a1467e25e862b10be2a94338519d8e561a3a348c7250d21255e4ab8552a3371cb47f451998d421292298c27d09ee08ba286c50d0a6241c6838820ea32f0e241555195811602b23f1c34505d1113e045858107f10ece22787e307653d0e2c1828f1e85464e17d8230a3231a8c373518f85f60b9a04fc09f01420d72878c66721e146361ef805d07e509be137818106ad462608b82d92312084a7edcfdb078d462e28e860904220b5c8c4c10d0ef1461e83587470f85)))) (q (q (ReplayFast.packedGroup 6 0x150c116484390864f22939c54324e54f0628980511d7545765948a6f06462cca6cad15d165533ce6ca828719e545660a584829087210c9e04ff1811e4562564c4b1159126b67f883c4935326b44c9843f13514ffe5e08bbf087e2ee29fec20505494fee11f8c98a7f311a47b953f7882a1b929fac51d1bfd38ce28985190a3e38ca9f9c543045d4fc66ff84751a2949ae01e926aa7df14cc11d9072a7db147428f8dd890df00f443753d984724f62319c6090c654fae6c182891be14fa66f984751a1d4f9e0228e7ca7c74f9c9f18cb0a7cf090c11c8d52a7cb09046584cfb9bd611b467d53e3848608ec64c46078c0e18ca1fcc7e707f14f86659828919394f7e65682391a9d4f761218ebaa7b7361c1428dc8a3fb0d948fe4aa7862e2a9a9ecc04f1d7539a61448e68a7af0b049bf4ebb805e3aec1084ee3885e3b8a9ccc20727314f5601d84751ee54ae631192b8a72f43d48c54eb9995a376c6f98db31a1e014475c4d899b124e5a9e9cd87051237ea9e8c2891af54f3e1448d7c9b130a4c1428d88a79b16442f34aff8516393c6c44a6b94d62bfa9cbcd790512372a5d3cba715094a263db8244a3fb05b484e4c3b863a30ea536cba725122a32533ca6714d92bfe9cb8afe99d333a41438d8ea2ef1c6c8bb839e9a5f048c22d4a678646299a622c1f3116b07ac45a4aa9a3fa31141918aa89a4f34bc2348d26a797376c6f7877b1ba14a0e28f92828ea3336c6f78d830a261d429e4c71f073d462e5178dd09ac304448c54d0d9ac234329e3c1eb02bd4f166d98def0cda37ca90cc12f24314f0e41e85f2a7831c7c2f953bf87f610da9dec71f0be6210c80552cd81724b323a8c2870ea14d167bf93451ec14dc69b88e44a7770eec1dc83ea94d74e5c0f581e514d52bd605282a294db2bd418a8a6c988b47f462252c98a824b229dcc57704ad4e8e2c88281274602640ee53b78c5612f47fd53b5899e10928bbd1770ce54ece2df9390a06b0814151464b9d3643c210dc05504351926324864b2069405626190149d4f1c3c753407d80fa3fe2630c71b18c1279e12c830104a51e1e0f581e113cd05ae0b58786a7334e9c0134fa7a7323e9c11952b98252117a8a0c0d5143a0c8c4ec4a31a572138a517c51f2281276e51889db06460c745174a31947e277c18a8a30a76328b41b989e4a75f0a941d5809503a2311a9d6c2fd06bd4eae1eb8068a7530eb40e9830c94cf29a418b8a66998b00d46624c618e1e3182949c709061e07749d39292a16b130485a53a782424b1a952c1812549401e0fe9006a74b0c2c123830ea74702749ca53a1807a00e4692533787764cda9cfc54107bd4e7630c82e6a66f0ef499b939b81ce10da75ec02f2315311e383829b06b64e52559c02f1d792aae5558317156530fe6238c3ea733018c9c4539783e6079c0f68a68a72b1644140538d803a0ba2081c1d302053126276938c96033194580836d18914e4e9158eeea687074c9a14aff9562078457f5391840a0a9a9c7c0cb020d4e3627785e68063145c018538b95da0d945f6533789f64cda9c4c7070e064dea9c3c093012207729c2c04701a545c616082c322e14e0e9b493051d514e06092834705c54dfe2c8827ca6fb02740ee537b9ed208ca9bcc1d9095142ce0e890b2a6ef00940118ff316a14dd60ab931b061d4dce00e813ca6e319b4724536f840a081c4c4929912d94db62699120a683074c9a041618646058203ec07d224949fe2dd927ea6d7051c1874e97896a05bc74b53698b2209ea9b3cac326cb04bc5a25363872a0d6a9b0c7070e061b9c20c86e89f0b04bc7c2535f87760ee41f4535d820e4d6e20b83f2a6b307fc7a05357817204229aac203049d4d4e20c85fca6a313e427f85e682c304bc0f5837309863c243e387cb0ec21dac0b0534f83a61232488c3bf077643c4488534d8c323d829a5c4d50b7648229a4cad106ca2e2a439c7070e122d444398205040e4cca9a3c30b0612054c117525d86b249741ad5345830209f29a1c1db02154d060ed8108a67f1c1c38482dd26674ccc187533d83a20eaa99dc1491f714ce62dd85fca66f14042f353358e0e1c0c869533383ae0d7a998c3d309114cbe0f6919ea65b161c2e3532b8406081c18447438b22479a0b0c74302c14ca642e86bca64f3f9434a9325901220e2991c08304b1483e2f0920ea6431c3c3158670a63f07fc87f531d81063bfa8b4c3bf077612225d3d169174d4c6e10383bf0c46142a98cc5790d1d4c5e45388a90a154c5648e891f0a15246648b89190a153ee60f6812f1f7229d2989c3df00ca0c3a988c69b02e6126a93dc205040649d2379d27b150119de30b86408ce719dc3798672a61f05ec22f530d86ce1a5c31586bca61703cc0ee5309899212aa983c52907e54b6624792d909114c1604c827ca607052c1cd53018c562d1285ad0b522494bfe5c6832315014bf60f08e92a5f715a497852f98ad217f27ddcfbf1f75066e097819aa5ef133482152f5868a09ea979c01d002e03ca978c5b70bf94bbe0ab830ea5db078438784c1234f42d48d352eb829a1212974cc5d1fd54b9e576812f182d4b9638187090d0d49ee93d8ad0a5c7087412852e183da07a44ff52df80ba10da812c1f520494b7626284dca5b711342424c4786460c54623474d89820dcc3a652d982a2117a913c01d02ee) (ReplayFast.packedGroup 6 0x53fe1368f46a95352a47a854fd84623d6402f82caa9f714ac32154f98c2e127c22f54f7843a0b320ccc16d06da0662957c4bb255d192e3258ea0a8ff09e4075947ea9eb13bc27f864290b7003401f885aa9e71ac41c654f18c2e190aa77c29121311df63be878d0ef23ac2a76c0e5204953ae7fc816d0f7e1dac08480a5220d0bae83d82eaa9d3039490294e78e62448420c85fea9cb04fca0254e38e4a15dc2fd486783ee219aa70c1570cce3a84187821d0671537e868835b0d4e190aa6ecd771b320cf46d44abf987e2afaa43c041290d536e0a4877088fb136c23e87f78fee205aa6cc71502de12ec84e54d78cc2535619c830ca1bb0d94806816d21b9534e20092d4a9a31ccc1d354cf8d463c62a66c3852901532ea178fc6a9931ccc93e54c7a8023d6430054c589da13e432154a38e5e528aa61c279298302649be54bf846e08e465053fba7f6351aa5ec3292977197434742d7822e0b5aa5cc70922860c32a5bc5630ade142aa5ac95901554a2620e943f08492e9e94487c294db29b45d354b389ee13bc2bd54b188520fe2a57c4fb09e615eaa56c4fd09ea15eaa55c5a31c5550e61029438a9533a6473854a78aea1cac195868ea58f053c96394158cba0c2a8f7c72b0bfd29b61cb8a6c9c5734dc715846b1c7d469e18982171a8d3816a0a8cc3031e335a1fcc3f922f5181e28e91ef0c0d347638991a69a37381468e84691a35381623a846b1c093fee26081e71ff547ae2589241213e3e0a7a9d0d102f23d4c8f581bc9013196c24447ff90121ffa2f1c5e30e154b765a88600a1af07ec86b44c78e4e131c26e41838e5a4b720bfc18302fd025e01f809690cf0e0c83b46bd90ce1af2a52c1fb07492fbe1ea8beea9470ca490154a1830a413422e86ad06b5527e35690189d97196c765549d83aa138aa4dc4f50a0e18ea606c4c3181a4052a4cc3d3292552461de94908fe30ef429387f0a8b31c0c3809458a92f15cc300417f82fe009aa4ac1d9086212b2a49c48b0912076c384843a9df707d477d534fa836196c9a7549187fa142a5f7c435086e1c1c5f7504d830a4132352c6a50d52142aa47c5d908715236073843aa9170044011813ca6e700349b954898a76197c28547f18b16142a3f0c7f10fc11fa63f787e885ab182416a4097812e009aa43c11f004d521639884dca9071fc441542d78c220b5aa15c4d52855520639483a6981311142218c08a8ff4da48ad8438a08f07ec823547d8c6e18e4907547b8cba1c2a804c5af201146f60f48071237951e62ed81388acf159c2ad850aa8ef394c11954759e06084a862c34d2189519e2ed8e8d28ce0b22a39d07b05c944d628e9134a8e32574a368940a5234a44746546f802a03a41188e8ca8db18ac06a546b8c3e186c38554698d0642baa33c0e904fd519629f82308fab1fc43ea54638c2a184c385546183c60dd40538198a43b1a8c1af4fdd8d2a12dc35c476383de3c2a306c72b1d6d125606f8fdc87671c840f9839f0f8e21443268675289e052c3b183230c9a1c840f9843f0bde47241cf87c70f861d844008777243a4b44882860d092a044c02883b28ec70c8c3b1545f8cb2195c2855451863e5142a2ec64d0ce9516e32d945987a63b2c0ed843aa8af15cc8ce474fa32a1d3c22754558bb2514e3988600a8a301c43b1c1630ec63b4aa27c14b0c9a1c6c1cf87c70ec22004428921d220a11b433852d182964b42a26c72f24f951262b09448a8971a8434e8705240e18e496c83d91dd151262b68ee8a88f1c8c372544587a62122a21c637240d510632d848ea81f1cb426e540da81a0904a07543f8b161012a1ec5450e1550ee89480271f32016c166543984060b3aa1bc1ef0739459629391650b8d50d630b8458a8672fd45c8836317d150c69f48dd0a80b50146e98df908ea3442a17c4ed09ee171aa06d40d1b6d45e65c59179173950b66e98de908d63442a15c38928531714376542783c60dd405392aea84b16242e354238e0e1bfc2fd54218e0e1bfc2af85faa83f15742b48ee8a53b055c80f8e99252e4a72a0ec0d10381437e10b8d488f371c1c37f85fe8ad7159c2ad8ee883930ce418541c586c6097438f85cd038a0ae40e481cd21bd07163cd87990f721f0c1a181c52015157e2af856b1dd13bb677690d4a8371cb427141398aea04ce3958600800704e40018132a833305c51084431805505e29084f70b121e942bd5415831a0644684540b8776502a590c36716413196160914296fb1c743898c6495972df45c184bb15952b2625f8ac8a827337c1438d868fd714743f54fff83e63ffa0e3c4b1038d49ce2c89272a7cf06cc9f34c618e3231823c3c1e90f0d0bde18e82f68f5716443d554118e5a404a97bc6a125ed4b0e33392c2a52f152494b512782a2449a874c6a921d143461c090d0a81f08dc6a9540d8476351aa05c5410a1520ce2d287ef1065414e6db90531a8d33a66678ce89c9f08ec6aa49b99372270c22689ae999f393c14a8289199d4dd69ba8e988a7314e42f352fd87a6407a829c23b20a531666f7823b1a9d2bf662d8afd096a31628a1c05b27e537ae28f91429b2b36545984d0d8a9e4bf24d6c51b007611d44d64cfb99f634346f5540999be08ec6655407a8063722a02d4051a2e11bc685540588e611c46ec540384763522679ce6919e52af61908abca803)) (q (ReplayFast.packedGroup 6 0xbb41778d4f04961422763c3b91ba139a632e830895971a3406a49b585d2367a3f3c42924b61f9c22743c38fae0f0a4d5c17906ad269e2498463077a0efc4d3933d1f6e55f425289b503a21bfc27089aa91a3141427986431541084e8a58aca8287084c0a188d107122402468c50509e6190c81f895d1282253c55084bd1cd256120a1c505004a13cc009814311a2190c49acaa1128123461098013004a050c48089411fd61b8455047d987720eec34183e884270ee41098e1122f61f6c3c183b9230a3842109cec711a2141401284f30772004c1df8901126a3d6c2e289491282050c9d08aa11c56190428c958b042625143c0844d0fb245ec711493591820ef41df895d06da0dcc49a8939209a3bf426b491f923e24f2468cec707720ef41df890111823fac4ae836d06e624d449c904d221e23447144feb87720ef42e2841a9d8f0ee41de8feb1d8e453c7104feb87720efc8a78e229d8f141401284f300263b1c26a89410c863b5e0a08aa09d8f0ee41de957d1d8e124c48a80d108393b1e1dc8e29a29e38a2734c02500264912686c72f074d169e32e94a6851f145c14785a71d4a20fa606c7050dfe1a2a10dc53704352a861dc83bf19f5272638286e6938f1c942dd8eb6934700841dc8013077a110447889a31e9e16ec20d841f09aa034a4d8c8f107720eec49e84411112020c2bb83ec935f166c734491f87760ef49cd464586d6191248dc4c103ce1c4c7f2909f09b523c61dd83bd2afd22a6892959b1fd622a449c48df81960a8a46dc5db29d122a607281fb11522a8446d8f1707561c0c801825b1182257449a894f06da53aa46dc8a903f6006c27d88db21fe3b84118927505363e6a46dc0d506c222a455088c112ba24d445686970e1e05b40f0895d28e230344a048a9a06622a2468c8d1138e236a454d5391152400c46f891b0036039416684fb04624a547cd80a503f623c4399925720ee3adc8318303069a3a7a48dc1fb01ca3aa478b48f1877e0ef482689c9118225744808949129e0dd47fe48df83f613ec07288a9059a4a2c00d8231252a495ca57935e915303940fd80130e060eac454860322e21c240fd80250036237c770916902b1237e279850507720efc31e8cfb128122a60fd87030756176c279932d077e0394282801b07720b1c454890111be21b494a863d295e3b5c67d93d311e226bc2a789b091bf07ec381927d01ca567a454c0e5058e1c0c93e83110bb613cc99684fb1d8e33cc035824723d222f448888df1236248c94a87111152343448f553983f60084280839304fe54e41d54febab36449449c8f5b1e1e0dec010921101ca3fac394927d03f6009427d818703ba4a2cacfc2470215567604183ecab3753b489255998886255272bc3791cad565e0698cf2ab2b0c0c11855938882253a892d1251271036606c893cab231c2416451259112562477e894f088224f2825c733209527464ae89490e22168c1ba92ae9397168c89249c99392272c38e89d093931c5c38c89c8ab1f07dc1c38f5e939f14142798642938f271c4e7499d888211144ce558d8dfe0eaa4e3c4b5138d4cf61de83bf233126fe6ba828719a52356394837b267a3d82468c8d1097613044df48d191aa12cc46849abab1a130c26089aaab1b233425e88d4ab17196c8b455898bca0eec1de80f10879561e2b983ecab0b0ee41df95839c7638a42348e48ab030ee41df942caaff176421a557d82f63eda377c0f10ddd395e72b8e6aaaf746d474d8125028955e619483a6aaef13b427c855b1f214ca634a8fe50e1e18ac4039328aaeb187c22c55739ce23de28a5c37322752b2e8a5913a95932b2456555718dae1b2c385556f853a0e5294ac1fb1dc11f563ea84469e4b51ac22f434fa52a0d3c792556d837205e48b5556b86ce44928b7c3bb07b245bca8555698b0e1624385416382920c740b15567a70e4c2aab2c3d926eb199c9ba4b7f96fe3a62ab1c52729e155862e185b30a15557e15f908b239d4c6e1c782a2a5cf3d14285858d05952dfe98d94e0959b4b9c54f4a7d96fe2ddc53e92191599557616f8624aab705d40fa81dd021202d473c55598e461a3a628c49f09ad2c862c3858d20052c0673f94a895f32c045908af906e63142590c36516412eee0d990389427284c5dd8bc6aaaf43141d1870aaaab30e4a54555396de11045bf5551a5de553e0948e98aa9b1b84212554b8e5a3f42aa4cbe3153e0c545fe554782a2542aaa2c38f0555550e34787230c85550630b845eaa7f1c24381868eaa7b18dc31c850aaa770e0c7a654bd8e5e52f2a9cc703200554de32d86670669464626b842499eb1ca48c84cef99de11a467a553584fa09e42ca835aaa67151432d83dea6af07ec9ab553187be13dc202552f80820502a96c65d061d54ae39592dcaa53413426b551b8b1a546a67fc51b19fd53fe27f94fe88ab0eec1ec8151091a11542855527806e5496288853312ad548e3928600aa43185c3f8551f85560254152551d8e021c24300551ba39e09ec04c82ccaa3348eca1d55178b1a0a7c2e35515807611c47d755139d363a82a88c5d9273d543e07282ccaa1b039ca47550b8cb61232a84c5bb0bfd541e3158e0eaa0b135421255038b1a0a7c90555018e5615cc7e04fad8b761c947d24f4b9f5a000a57fc36115fe3d2a670c29305223382977c66725dd) (q (ReplayFast.packedGroup 6 0x3e4a1ddc36d18010ee60f381e503c628ea0a1c207040a1ab41af40d98bb21caca4b402589821afa010cc1b06e62b9200dcb75158e2d7c3a68b7a8027057465640098286002411a93bb01b236cc126876c80134eec7ba8021004a1a8c00983bd003603646d984fb128219ac0048d9f232649d47ab83451b8a0dbc460401381b236cc00985e9277625041dc83bb1eea4cdc3d283e8877b00949dd893906f63c3c7ba4025928219ac0048505004a26d2010c9410cd6002414180130bd213cc01085010b8e4fac13f8df11b3e0a4c1a28dc48027004c4a0866b0a0a009400482e71b3d004e4a083bd0fb2004a3b1c72b22a5004e0098025028224d21dfc29b21890ef606c89410cd600247008505004a0ba43b183bb077e43c406c8e0d077a41344dc476392821974a2b45a78b7e0a921d7c6551c710366456894101b250441d780d9129e1d8c2d389548ec70eec1de843f273624f22d3c94107720eecac343af81b20c444a0944d12720c7c04188e281b30364141814281b3036418880210a0209fc9dd8f75075e22a45a6831512610ebe4a093bb01b20c4401085a712721cbc1d683a7101e0084280827f075d1746053825d1999169e4a093bb1eea15e42d380d90042140413f83110a0a13cc27d83bf04a2397c32e82b90ec617444838911123224348f58f8d122a22f4abe8e77095e248c1b38c408edb250433583b907764f2a2e8cf750ba224a412e89748ba31db444885d112f51db612e88830ba224aa3b1c9410cd60ee41dd8d7d1af61dec6c345d187760ef41df8445088217444ce892d12fe10dc21a8fff03b21c1c25689c28ba323c44d1897106ce31ca2d3c311046a0c7c7ba88a91f2e134ea5f93fa83f31f747f8413d8e0e1ba206cc13d062a24c409e831f01b2238c44489011281036609e831f06221db406c89410cba238c82c959881b31db406c813d063e0c440fc42b98e5a4c620fcc941124e238c0fc871f0b4e25520fcc94103d60efc1de904d077643c42e8894502961e844a4865d057205bc460877320ea1e643e18441286e253c1b081f90ec6134c7a9477384b6421cac987639282273c88942b98ba207ac3a387730f861e7ca1b82b906c2096c7aa895d0ec6050a3d0c16703ae1dcc0ff879f042a0aea3b6c0d9027a0c443b68927127a0eec1df90f1128a052c4a088cd03b607fc10a83bf077a41344a481eb0776239c3d081cf02de230421a88f10e0625542228fd1129d239e1dd83bd0576172421a48cd877a0eec21b488d82de461a3b6d589127903663b6958901b204f418a831f12822334473888d120315e471b48cd928204f418f876d0622238c10e857904a11db63b680d7124d1db6444892701be247a09ec311128224e4397813d074d07fe32e830c827b0c4449c89410e5e1db409e88cd077e0ef4826893906223b5c4a0872f0eda04f41bb81ff1201258e38984da83ff0efc1de904d077643c44a089391dae1cbc454895d1292249c4a2814b075a07fc0fd894f11121c4c06b8e96920323044b183191202238c0ff81fb129e26c4444844512a924060f0831112820c6447189012212495c4448955014e27423b6c379240504f61888ed712720efc1de904d077604f4878895d118225244a281e102de3f9448d8811129e1db478e8361202904f628283111dae13cc3218025002604f4454801b077213ec1df82e7046633e449882ef1182346c0978d189daf3fac49c49419282141401284f30026190476b4feb86f65202242c44d090a072c7ec4fb18c9e3ec27edc6a306fe35b2338c64f062e19c27eac7050dd13ec618e932e9f0f19349928f829d8f07ac9e44e39889a4baa71bc3b90776567270ec71306e23e547ea90c09c2f1ca493e4e0f86f226aa704cd77051236e24d8c9b1129d365e19280d49ae335dc1438cd49a570394a7b4cef86421d32675c36d1f0d2a869408f5e934f0dcca6c48d1945e36aa459c2ab054e0ddc14046318e5e39aa284c65d0d15065e0f2816f032d11a6053909c875f050c16ccd83050e336a08bc03d0a3e22ca004c00912820094009814107720efc4d3958108ce11c4711400991a2050c1df8009052200d4763851f1a562a848df8e1708d23872004c3bf11a235c4284814305064eec0108501075e0ee427d83bb077a33ac0048e1f1c42388c71681170a3a18c4422810d05ae0b64176833b23d209fc6b18d910a6e4732004c51f007a0022675c0250772004c1df8aa1027a06cc6778cea80130efc6b8850902860a0c9dd80210a020ebc1dc84fb07760ef46958e1f1c42388c71681170c622114425810d05ae0b64176833b23d209fc6b180091b2134ae1df8d71078e1f443ed810d1a5535c630886091c8134ae284814305064eec0108501075e13ec1dd83bd077e3dcc71c8e411c6e045c16b82d905da0cec8f4827f1ae2365c004c055011e0022284c50907720efc7048e0d1c1e00f430893f891a314246d980250026050468783bf1a561b8406a88d10d06379c9dd83b909f60eec6e88ddb1bde1dec7d88c590fa247a408682ed05ad34ae0a18dc505260a446f8841919b5269e1dc83bd077e34946958d2d134e34ca459cfdb2305142628488b31f6f08dc6a748b38a1208d41dd83bd1f2e5624454831f1bc6376c21488b29eb7147c96045099d8e4eec1dd83bf1bce376c28f877b258237bc3bc810d05ae) (ReplayFast.packedGroup 6 0x37c029850505ee242449088dd1176241438a83670d76220423fc1ef08fe50da35dc20311ba13d427e9061120e501a06fc50505ee037c484892111ba241448b871506ce07cc86a847f8f961f0c157c89b040e080c1028d491af2366c10b82b1055e0cfc481912b039e191c9b540df8a0a11fc06f453591fa0d9c474447f85ee10b6460925081bf014c17b80df1182231a06fc05301be230446c40df80a61c5421687c5108e037c81a80d111a612f4465442d873a435445a40df8e2a014c282820501be45d435f434181a2231206fc2050d2e231406882a280a71414029816d1265014e17b878d00a61f2c835893680a71dac17b8505031249443c6805311fe081406f898b15ea441a06fc8ff126622dc260894a80a71e3417b8505031249440298909120a0794835816d0f961f0c3db8ff911ba080c6a4889b040e080c10b82af12064bbc4879067114d014e3c682f70a0a0624928889b1186250402993fd0b36371c25d80df12ee25b44be920d03ca17349de896f0886153c447919b1301037e26189870976130c0b6859b1136079483587cb0f861f243db883d1ff210b4158834101be48344e0442d8406356c20490991ab10d063f687151136081c101821705620abc06f896913364bbc8ab842d136e11fc89540df8e2a080ca0185f280a7226c43b88eb11d223e438a81e520d61a5c0b685cd21ba22dc3e587c30f8a098c25d87ed0f321edc42388f5068248349fe88ed0b36037c8ab842d092a4ef435d912b00a6143c29a4941840a4ff420c82a2920f50442bd48c385ee062492888c312da23a483587cb0f8223344a08ec3098a25da466c4c312e5230e17b88c31292233448384c3130d241e47589071281252617b81e1115d25061018d5d224208e44a28cb8920f05b40cc8767100e40ec2628988918722dc261893e916f41ac3e288470e2a05b4102956b129242723c6c2f70a0a0624928892113061e3410282a51b8e10346e0478d82da0bdc4c881e51136081c10184af0f1a25ac97789bb1186273425a90d5138a1f2c48389a122ae052c45b490787f63852461c2070406137c0e9830f0e0213723c6c8fd1136080c86f450592b6081c102835702f222fc44d82f7040e08141ab81790a0a241c3da88c3042e050c1b98909131212ec4a082a304061e3420c8d508f1b0cec10182051a8635cc2078d691e621e343bc8415230a35924a0c2f706e62424102917484cf184413391889187257c1b988c2920f23ac1b988b88a0b0bdc44d89070a0a085c4aa88dc920f081c102835702f20d6434987b50286257c48189651186079425d89408a0b080c10382051a820d5c0bc83590d26050c19d82f70a0a241c4aac207040a0d5c0bc814311d623d445c871503ca23c24a0d4d912920822483c2f70676050c103820506ae05e41018d4102ce226c48388c7119e1c5418983990f961f0c3e08799092a24e43a2903a927312dc4654907840608146a0833b120e357c49c8d5d081a104c6ad8d591e623c0c8c24939840e08141ab81d106b21bfc0a184af098212ec27089bc920f080c17b833b0286081c10283590d260d5c0bc8d4122ea141648488dd122622ec18984bb03ca5364282905f006a1474a3a8f429117081c10189408f6b081c101820506b20d5c38292d685ef13d428182f7211a1bc42e388ff0dfb08146c442f792b60bdc48389750dfa25a44458f17088a259a37ec97520f2169c461893912050bde17b94d112a23c744aa42f792b6241c44d832d12f61734388888501aa22ac06b864f03d225c4499869713321bf4434879f0f6a3c5419f82f69333226c2e680d703d220924b8c207040a0d644b8835692ff11144a5497b92a241e42d388bf11fe24e61ba893892eb081c101832706120c1c38081d3075125c63498167104925761968d0c920f241c2d389511e2e25564a584451109253e0fb90889293166c05282a892830ca4734490791c223fc4a0895b06ea22fc10382051c1e241a4a2c019002202124a0c019040600446a48085127b08e465145a7840a169a49cc283003e004483c892581a62402473c0a511cd243647f893306d222fa483c8ff12660dac4ad489d8506007c10280112b2d226e492890724f6226c4868441126a2272486c90d04060814751899a920f241c4a54935840608147514931a43a0e2a44dc907124a24344988895912a226a498c907124a2434496c44508862662495c893111e0d9443e4895887e2252494c207040a492a493c3671209248e49188bb06ca2412491c36306de231248fc90913220dac4b64915913a224c43e88a1112e227c447900d09864174986490b934a232c48589871366029ca6c491186ce50da486c0f10bca50e23ffc7ff1f05241e49291290406081416381d50e06138a480c20521cd23c610282a50546166c05292ae91cf166c9c848e3818e4eca46fc5731de9233605290349183034481a48bd840e08141be89aa915b08142e282a48de3081446f46c38e22272a0c2c35703a256341ac4143830a050a360c6c30de21b02454c2db06bd224628f93d8911314fc1258f6a91070d6c1ab859523cd1f76a2e8c6925a11f6654f85a315451e862ed94b88ef714cc289823b0aa91dce60a844514411db632c854a8a0b1c548d483988a03002435386ab0acd13ee45f894b096a251a279c4b9098612fc64343bd9c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x24918492580124442491c009223d247e0048ed0922300247a2490d801242c2483c0092121240e00490be81870024061490180123e7247ec00916a123d60048f46909b002442648f180123c02476c0091d8923a60048ee891cb002474248e3801239e246fc0091cf501de0048076804f0024013450b8012142a46ed25301452366004807f2a32042246bc037296a0f1a469c20318b1233601c86092269231639588de89fb226c1568207040613f410288c4919724bc18c88aa918b0c1c9a381d70e0a0d7a23fc0c908fe230e10282d891830cdc4298d70893b127420f48b789524a2245ac94b0966251a457c7070c0122b610382032a591fb60f387ec91531c54488411788c6045a3f3c5170fcd084e1cb82128f6b45c43da478d812a1e323c2c5070f09229e92780248dfb141c37e48a382fa22a2447c72f2af122062ed94f690ff1a84984487783de4f2242ec65728851c863908b7c877f02541df483d80120ab444d8f988fdb1c4c85a47c9872e299a3dec1e120291ed62c893828f1b311c3a147858cc24e4a37ec6611ddd1bd612193c08de3078475346c38a863e9a2d3c5bb276914d607793aa8a0b28ac955449d884a132c202447f91c623fa154c0250712081c86882f705510e662b990ae85ef226c499825d11fd0aa611a80190406081400882a91a7e0bce11c808519390aa6012838726da40b401283611136252c49b8eed1275009644d8205004a0bcc84082f6844f05cc113407d9b86118c6de402580fa0aa406482a900fa009426a9253222d0bc6073843885530bc4154839906c6169c47f4399873224da154c207040a00947bf82f1055224142dd8d8886830a1466642a980fa06241038205004a3dfc2de834105510e660128f1100f90bc603e8025204e0bc2179c207040a00947bf893285e3252c442844512a1097e0f793bc80fb22fc179807d040e08140128f7f003e0044178825f110224ac492425f84be40dc012407d84be3c5c1cc80f5040e08140128f7f003e004417980d308fe0bcc03e88ff01ea007c008828301a6078c44d80d7040a029c66786f488ff2404482407d81ea0bcc1038205004a3dfc4b6801f0022034c03e890887330bc41cc836506d20bcc4844399840e08140128f7f05e225b4179892285e33c5c12fc25f004a17149fe825f91fe0bc41038205004a3dfc44d825d12f2081c10280251efe226c12e825f04c224341028d89040e00947bf89010822105c2dd8dc11b7a25f421f83f885e30bc417bc2f311fd0bd62a691bc85e722b401242f18506081c10280251efe243423f407d86d22402012c01f0022009414182f305ea249417a807d095e0bc44ad802511360e6489082f704ba233446242f789ea140c01282830b8e0bd417882f312b60bdc1028d8f0b4625f446b898d1ff2436c835439985ea01f4178895b004a226c1cc88c5098225e223fc2051af10bd644d802505ea0e6612e820505e635e217ac02505e2256c03e828309ea140c1cc85c720c225e425e897280fb009410286fd05ee0bc417a896d00fa0bcc4ad8dc709a2132c4bc897703e6417a17ac2f3004a226c10282f480fb0bc417980251136081403e9081118901f603e82f105e6256c01282f7113611fc4b6825d02da416c3df87bd0f6e1dac3cf885d28c21b0c449898d1cde41d44c2447f804a226c4ad906b0f861edc82d82f1126501f617882f312b6009417b889b093a01f417b802512b60bcc178849d1136081423f896d05eb09746c682f508320e6224ec89b118e233c462869504ba09140b981c50f7e1ef43db88d70f821e7c3e1849d20ea014c1fa950d119101f64c489770e2a097403e829523f911fe0b782f312b6009438a81e5213a0a5482f42f18a6a081c10283590dfe0d5c0bc814312b60bc42578fe90a0a130423f42f1840e08141ab8179004a0bd405282f112b61c540b383590d260bcc84e86f10dfb166c6c446f1841207ac4514535804a081c102835702f20bcc141801f00222492282c8cf0966234a23fc4bb13790bc617a82f107331bf401242f1840e08141ab8179014a0bdc463895b0286262425d87b512be07440b383590dfe1a4c179889b040610642708e031b1a35744c582f105621c4c8ee42f585e6240401242f392b6009414182f7040e08141b88375123e26ac46342ef8d261a5434b936e81bf0bd40e740538e2a50dc835887c804b23fc06f802511820e644ad402580a6037c01291a1040a0a9481a8203049e105c11a82f31b5235246de82ef230a1de43c2821b07ca36fa012c95b206a034438a8311040a0a942cd9035073222fc0f292b311e21f144238947028624cc34b80251296032c2df920d110a2544221893a87330dcc45f42f3840e366a157c5792341037e17b893680a70bdc49b80530de20bcc28282f70a0e13d4281820309fa248448280df0e2a352411b83990f961f0c15781eb262d014e17980530a0a0bdc29a8921120a220406f871508fd14d617b90350a6a03449284535840a0a9481a82031a9235e4a0382390b0a023c651841707ca36f4a588dbe85e7141444d82070406081447e88dd11d214d438a86f110fe35246bc8d9b01ae07bc48882b1067e1f2c3e181cf2256051c1798647061e239235dcc45131607b4457442d8192032c45d40df924e2422029c50500a60bdc2168205206a0a942088dc080a7) (ReplayFast.packedGroup 6 0x6449782171a7e0bdc14482870286355466589470b8e106406990611aa212cc4a54019840e080c977805311fe037c44d8885046a141c10380230032080c1028011010a22ac0388c9f193a326410582f704ba098410c83b702861184655405381fa256c44280df046a081c00c82030022014c06c892f25de222c4a180d5010a22ac38782f527c5036606f889b110a08d400c82030022085c04288ab00e23262029c0fd12b6037c44d888501ae08d4029802506c2080c49b81ef0e2a50dc3e587c30f3205cc499811505da469c76c833101b2254208ac0fd12b6037c44d888501ae08d4103801904060044497811503260ac48958647061e051c0e7808511560cfc0388c9e8327037c11a8019040a004417941158406081c497879912b621e444d80d70a0e13d41028d3f1a8a1d24131833f0b9e1d1c0a38115115a035431e8d570c121e24314877482e7050c45e894710f622fa0b3c1731175056e2e693bc81fb03f40b3815b1109059e0128389117d056e06f80fd00a6009445f8387055224dc4a8871f02cd03f6029888502b603f412f895082b7037c44d888510f206240128207003e080c102801101a623fc44e80a70ba21b7c1058ccd1996334c6718261042e0864304877505a9037e44280df11c2014c012801f040a00440ad88ff12b6064c49b837b070e0bdc45f80d3014e33320c9c1670e3e1c6c4a880d50bb215d4a914167872e23fc0128361040e0814a1b87cb0f861dac3db8193117e0e2c0538143243a251c0b381d123fe11a44a584af0e4e13820c9c8ff113600941c08933048a40c44a3415b81be256c157895101fb00941c28937071222fc2e28361201a1f2c3ab876b06fe24cc0b681ef1136035c9c880a5039e064c07e815b11550abe029825f8e4a16f47474173804a23fc1c1893681bf2214470825f1e9e0abc12f80530506226c06b8427004a0d844a889370b9a1c440f7900b0f961f0c3e687c10f323c543a482ef06fa24cc34b86bf040e080c0b98777039e037c3238147061e24ba177c6b1004a0e3c45f833b02861d1481e8946855f097c470889b01ae00941b0838306ee22641578951117e24cc06a85cd0e22078c34b8b7d129626f449f425f91c2014c01283611136097c44c82ef06f2254447f8933044e1afe2228947241a252a177c8990d6200944a888ff072622fc38885a3028627444a3425f84be0bbc35f870d028622d2386d4f300491afe470825f00a61afc38684cb07f605ec80c84a70a0e008c7908f5c8e1b24dc4a381ef004a0d8482f859b112e2bba35fc0250d620e52177c5e900a6109c0128361003e0044830920d01a60bbc48488bb122607bc38a839d134e12ec34a87cb0f8a08243e08847207a21d43d342efa41a41842ec802506c21afc17788c71312078c053816f097651843b38807207a0fd4338898f0e1e1af431589868d7f0094358839106c2081c10281ef0e2a0e743e288470e1a233c3c984690d7e059c349835e8d7f26bc35f47938d6200941b084c312151c360f78715004a0d84386905f13a224e2386c205135d097e3588053004a0d8444d820709ea140c10285c711fe33cc44e80a5036206dc0c488a1241a3f44793870d125222c42e685a310fa369468a8df70f26097c08889770a2612dc3ad48b1804a0d8444d898d138225f40f78ba7073922864bf8950913f1c94a844899a12a014a44bc7330dfe1c9445347a7889e1e9c75740df81be21a244ac6a12535224e32d868a855f0cb4157487d92da2422338c72d293a10e2029c88500a600941038023040a00443388951127611044a59061115604ec45f893f025e21f47a7839516ca0e2a43ec945125a238243dc4bb004a0d844d388e720bd19c6442805312a224ec22093591295014e44a867100a63afc4504053804a0d8477e8893112e22c444f872d2a96137443d887d00a612bc262812f0f9622643b58196916319ac77e862b116240fc43e48b1912617a438886b1004a0d840c4906b122a1f140a188471e6e2262338c4431d7e268438886711dfa2612338c02506c207bca1b87c70f9621443b588b11d7e268401283610ce2267c3968fd109ba264c46484af098a04bc0cb89968ce3264c19182070406513c31589950ce24bbc4b04b7d8d2e05b479f931f064e22ac06a8825125d2d9690e81d11fcd24b60388c92912b24b444a496d804a0d8444d88931312089c4b649c5899605ec4e24b518a46190a57ac5210b8d0196032922c94cf15b42b0850a93a312eca1349cf920606ea4e6c1750375272e050859704f927160fa8fd2938703bc01349bd83e24eda4ddc6e10c2e4b147b049b988862d924dbc489203e197c17349b5a22a103c82645598e121c0c3444557809244da272c55909ca155a4d9c54128791ffe3ff83ae80130024a9549b180124b9a4d5c0092ab52696004953c93470024ab0499d801255da4cdc0091fbd266600494fe93230024a43498b801252da04bc009012d1a9600486a493070024a44498180123e420bfc00902fd25ee00492dc92f30024a1d4975801250820bac00902e9157e004855e92e70024a2449718012512a2b5c0090ad525be004945e92d700247de4969801251f24b3c009283d159e004856692cb0024804495f80124e624aac00925992526004908e92830024952492b8012483a439c00910e504160048104924f)) (q (ReplayFast.packedGroup 6 0x4a3410c4f038e5e21ea780c5c10b6235f248ac1fb01fe255405c80c9122a0772281c50309ea171a748d0d901723a42777c34d04f53bb61ff84389dd30e4c0fd92f10172031485988af20c6042c1af937701c6081c0134ed78506475a457c6ff115d3b46a898e98938b27143574915922a0e4a762c32704b13b0e729822a9d6342cc7294eaf83ea06ea753c70506920c3a74bcf6928ed3a4645180268db71b3c36d4e7b83aa39ea742d2d508b139ee98284f728ed39e62ed82ad113639be2d587250b6a1b34732cd7d0e15397e16482cb00be383a41fc015107d392e0608c869c730cbca9f4e378e4651ea717c28307293876156889b0e160b346be8547046138562ed82ad11361cac4b7870a9c1f3da411840df9d92037a6a2cd451c95383623888ba9c0b22ec23a8e308b131624701c6a70a1520fe005883e9a4741fc331850a94c72a7452dc31d17c1295e2598e1c94a328744ec8315143127c627f827e923729444f88a6314ae246c52d4c3d987a348c62f4e0198723d42158c2b1096212cc5274d8f8c3249322acc9a50ab1361e7f9835f0d5a1162665ca41087e2922641cccb198131460918f5c8db71b6c3854b2398a2107a589cc7d190613045894b1d964612f458e4d7d8cca19842854d738d4a35a60bf84aa9acb1c8c156889b0cf6178c4d245938b261c2a6afcebf0729357633d86810e15356e39183949ab303140134d4588ea11cc7174d438b8234c26a0d51b059134f62c6850a9a6f1b8c1ca4d31855a226c2c682c1199934a62e0850a86970d2c04e91ce9a4f1b3436c870a9a470c745584d1b9396107a3aece1908e2348209bc75d026d2506012894106b934664b7868899f307548374883812a220c13c40938126034a669c0250e4a259c3734ccf8a8e5652666cc450b8d332e0ae8d36997341ec18295690a1532ae0ee88e328ed327639186e6990f08c40ba88e303b920fe00b89788a2f145c3ea883e837b07640ea81bc98f71c1437f868898df114c26b4c69804a03944d885db1fee42cc83e950297ff4b4c5fe420d81ca03040bc90d121da241c72988df041926d61248f7c80c702540318bfe8ee71dcc60b41218bb648ec01f8979004a540caaf817d11c60484444835b0dfe180248fc0950b2e2ad44da840490e349941b78371159d1f863f0844680c7025443881a700c6247a0acc15903b9319e170850a988f031420b89071ce20fb2622c96f11e1310e3689462921b00944864c3fa8c6142a5d3c2471f7d255e288895696fb144c2a9917d1059274629080250aba1ccc2fa89d096db07ec0844b6585f64552577c04f0a6645ca4e0c03f00b6479c04a84f7138209e2486c90d06b92afe2bc932295574674346852712dd274683e850a93830094013823302fa0b6c4414567823a009a241c5b70b5a159c00444819032205440088070902120c37b81cb093526f602b92de936f14aca7849af9442276409789e4934323a4372499f8d4a250a13bc2db04ee009a4cbce651bfd26560bf84a893271b3491e498f817e108405082a6894b1a94252498d8e021c242ff420d82420562058c0b10419262661f8aab157d261e62b8315188526169e78de092ff36141448df692fb147492c4977a1ee36e24a3c28319e6251c55a496d91be122a4b0c58d1115256e01a9194929702e401346478baa191a4a3d1152371251683d82e68e7f00d439f49438b26101249dc4010b3124e635284aa926f1a840c345018a021c2a1dbc581076d1d1e0458746926700cc3a7c4290e9d24be5ce8ad1171a2e5c6778b24925b0424929812b124924a60c0891582fa009a489c14f0255242e0fa90ec83d301c40f4831f209221da473cb590b1a107a467c2730302419416548c98c56130c36048c78252188c8c748bf80b201e402b88708f9f11d43e78f29249105462468151028122f60208602917722ec45e8d3108de348a45ec46308ca34a245dcd271a7922d6351837b0dd122c694b915506563a82455c5d9087239fc98248a181e23f120b1c71925963a440b1489d86060c049be955691331a5c1b68ffa912f37f41218cb491170a7497a488585824e5243ec1dd02ea180a426c521109a509243dc65b0d1d21e62578c3490eb2fec1bd8bea90c708fc9f246bd82da1a5c35e47a7864247223c9c96f0d151e3e0cf86028f1339fc637477784061b1436885b11ed2142a30dc4f90c360c3c9d28fbe8eeb3acc8e943b386460eca125c05b049640ba3b3c78f23891d5e2228b6c83f307e43bc47479d6200d43c7471b87d614f42bd470d89e215ea35fc02f20e501d601780748c8f16b42ff463389f21902314c3830671174614a8a2e890b149c24245cf803a09fa19ec53d07bd04ee020813a84cf0cf41334575831a5452242c58d0dbe0a742e34469806a44d2230cb95172e12cc5ce433f8a3a18ca122c24518cd0cc625884b709722c7c2dd8b1a85ef147c7d742f58966304a179c51b1f3d0bbe25b8c2685ab1a0c31f42b1948e12f452c42af8c4a142a154c7252155098e43287c110c6200424242618b5a16dc285425f8b6217044b7425d801a3ed2122c441088631ea10cc03f2171082e399946a83270c44a64885282e74dd408ad297203d03f614d81ab1d15037e4db815109150366291868323f1014e2218f128033004410282030a06007c27a889b01be03f44ad805311fe) (q (ReplayFast.packedGroup 6 0x2bbc3958fc10b5a0a0c812930501920b626eecd511b0a37940478ddc9daf1c4c7eb474da1f61d3463c4b19897a2c625aac72b2a3a1a3a004c72b2a3a00242938688832729ec5b1831516a905667e4815881672bbc28b8283032616ec05990631dce041c3a18d8a8167145c2dd828301663b5a567c4bf097a2b3a774cee9066213cc58b4ee998fe38bc63b4ed78326041a431c86321f938be25984bb06622c3a6c5c0c91dd1040e4aa81029a7f1ccc19a927c92bf257c06a4c4b9b260a1c678495f864a0c8454943c38a3e0f0a0c9c19315de427c4af8c4b20c62c162ed914292bf145c0c980b9019203fc080803f15de547445785bb213e0a0c7c590d9160a1ccc93e807912be0cd49998392960b145c0c980c91dad064e9a08aef0a2e16ec84f85e901ea064c20483e305b2439c5828c651117418cab74193a6822bbca8e92f1213e01fc0c9888b0bb6450ca6a830f16da081c49282df11f9222e0c9807f26822bbca8e88af213e418ca6a83391115338e67182871b15222e10185170b5a16ec141830b1a7e08a44458395071a3cdc812419395de427c2f481931c5e176c8a183351ded3d1622a89249def33546db8dab281a549c6a34e2fa13e4d0428b85bb15de418c4608b052add34fe28b85bb213e0a0c7df94ed07292bbe2b98aee8a0325bc2804aef95de032428b8ca715de261469f909f1dce0a0c2fb817324f934fe064909f0a2e17dc2fa803f050607ec93e8fd3066a05cc8948914994f2bbc625c0c91895329677b8ca498df35dc6a38daf011e36b2577c51705064d045778f9b03f63d1416c49c5a44241ec08e89c495df261457782d8989726147174b7199b20a1c6bd4aefa6822bbc582c517050607d4a768f4495df55bc28b49858b76145e28b85fc92f312c458c4957807a14cc11d895680e7144c0178072847b08f457747e994ee2dc41918b5c8fc313b47d44073848601ca251c4050946109228bc5730a2d1f563ea8f048f2310a422387e91fe1145e6f887e1213e145c94b8eb70e4a0f94859879b24e23fdc7738e710ad215741418791156a2d6416e93628f231f8484f8517252e3adc39283e524e242fc2ed923b11b6019c1f082030aba54341ef94a9018a106c63780268a2f4fac28c87e1217e0a0c04a93d70a2e447492a85e901ea17fc0648725081610546f18ddb1bda1604214879107ee12cc87d8b088a2f0a0c3f090bf012a4f5c92a85690aba145c4e5891f23722d64062845712f20faa28bc0f50bd20a4c3f08985160a145c14190bf019202549eb85ff0e4a1f7c1ca45179b7e370428b8dbc87ef111c3f483f6960b32a46538c4b1949261614190bf012a4f5c3ef82030aba427c08080ff049620fc86f898d1c96482c42c83911b891f861448b0507c242fc2f480f521ee34fc4c287e1081635fa87bcb0507c2263414990bf1f160a0c2f480f523ce1d0c4e588590fbe02cc6df8dc10fc23522873cd4f1bb61f846f14b05960a0a246c147e1a3a610a43f04b05a17e439c14982831f161d0c3ef91e701ea263442c8d4f160a02cc6de50e7a17e0a0c7c58743040a025489c8cad21bf1f7c85f909f007e040407f8079004e05f40ee88e321bb0cdc860c8531b6520ce0fd8fba811f161404747919066111a047c08f08521e448e94c4b88521f548bd4b05809e08e40184afb8b2a09ea57bcc4b15f62bdc1b58b049983142c6be907b268d145e2148516957b08fc660444f8852113c3f4844695632af455850bf8ae60a0c0838cf3040a335c9a0909f217e01e403f90c10e021ccc39294d50496039486dc9ab0729430675b85ff04961c242ea92f5061d42fe141810719e622247c589cb1f3d33a66d482931b712bfe57f8ce8a16b4f446eb509d9b92328c121909c8cd337241218ca28a7714ec33450b1813a09fc13e817d0bb625e2855d46f04f52bee1b1837115f5312e1b7837506d2312a84fc0830aee48e4041857707e542766e48ca31b7e144c0178072a12b352465192831b7942462bb825896fb0a4c6f849c196fa36f2090c1211381423e6f58dbc9b970a146bb4341a1ce0a441a04ce19b520a4466a45b58b5616d44748e6499af338466b82951b9542262c294b0a10337ac6e8507f9bd636aa839c30b20ca1c043848e72a0df14649fa4fdf82023f7a833d38723e541966be830a9e2700fc7da8f12a0bb0274942505baaae003400a801d28ca266a824c27f28ce14fca374f13901e3c4a76dc4c51db540ee20f8425206b13148dc503384ea0d1480acd7d061d402627f88e6a00b07dc92b4ffd8b32142a7d3cfa7049d264e4c994ca9ff7490c22a91268d571aac3538a669ff325cca234feb8a423ca24c9c9931f8d3b7e91e8ede9fa701e480241738bea17dc29084190822105c2dd864707263f4c810855d018a0cd40fd8173027e3fac07f80791a5e245467d893e9fd73b741f54fe78fbe0ce27efc0ff1d0201da7e9c5231f7b518c31e4faf99f62a5a7d3c53f28ed3e7e1f3841e9f3b0b041274f999fe6009a7cbc7090e061a2a170c2e1004d3e4e35386ab13153e46aa78ea09eeb48244784ecd8a7a359a701c70b1d9a380a7a3c6a706bd3c9e3828f269d533aa4a614f458f2e0d2c07081dc9e8725bc3434f3791462492798c6df0a4e3ca6ab485c69ddf16547774f278b3235f2356c6ad25313c8639285fa9e3b09743cb4f13807e) (ReplayFast.packedGroup 6 0x10b223fcde31bb61e446c143318e1208d4a6a41c98ad2142a0b9d11d00f2027c2ed823522861c1c3818709092a05cc846927d03f6072407f874306620e4c99f929303ae4eb2198c47f1b1907260b9809f092a01fc03c85db046a450c2eb85d50e124d045b6830f01c2081c01382df25f6142a0b9c167092a02cc0b99341066225520b9c09f0bb608d48a1870902ce1254a6b830f040e4bec47e409f82ce08d404f81c9020e539c28081070e66423493e8ee702e61f7a280c167039208d408380b3085b032449743319212248448e891719de10b2060c0b50182009a0e4c09f0a0208d40b384950662092ca7687df0f3626340728ff704060f9c03f86bb0202255446c81dd024a072235dd253083e2ad41ca8d728663027c280824b01ca3fdc29f8203046a059c24a85210bee2c8465c8d7d1c06540c9a08b6d0661140611a81671f6e36cc7f38167013e3edc6d98f8b046a140484686bb02e703240b946bb892a059c04f85f7016644741f2901f1f6e1404846855d0ad201ac2a693410c8e1aec385830f1d4e27141c946bb8cc235f498a93171232248448781ed0e263a4a280c09f07ca17a407a85010822439a280c09f0bee02cc0b3911d092a0f9480f8fb70aba15a4035854d046a4d04a6b864704c24c5498b86bb121e31847494105a4720fb204fc235013e059c83180b30aa60ce487e409f813e13dca29906311a608d40b3849500f201fc2808c59020a040407f895501720774013812506630ce483941058a9217f427c80b302ce154c45785e9268204141f484130812359c96a8330820b04141f4450180fe01e404f84f720c6234ca8e88af02ce125411a88a70452140204fd45320c6234c45785fd092a08d403f88db1f7e3fdc59090b1111635cca8182351f7e3fdc2fe8495115e01fc59090b11ae62ad404f80b311a601e407289ab02ce154c2f492f1120a104c49c8331866237b2482c41d161a0fa204fd50d1872027c483835a911701fc03c8fbf01ca26ac2fe888b1fed236e11a816720c60ce4a0648a7a9aa076c86d47b39f6e36ca3d8c39512160e320b3c5730bfa16ec0b347ad91a626920b3c5730bfa54040b384948a03229c1ca838d13564c1479b41678e5615cc30085d90cba08d43b1956318b252a48a183f082c7166c0b3826104163ebc67d8bc302c62e8a24ac235092a140469f460da132374224ac4950a02311c0598a85173e2ed42a680b30c1a44745d8460d82c608e43d64495846a140469f849482cf24840b387ed120912562808c47046a02cc5428b9f066e2ed4306940d176e08547388bab21f2495456987b30f622eb440e879f0de212545d888db170914062b982350a023162634c6a3239d311e11a8397188e0cdc0598a831b65183639282351f5a531ca0645018e56080ca638ff70bb618345908fc11ce614048244c478e560e5c11a85732a02531c197940c975707d47e994ed04552a0e18f831315052ea61b68ba8964f518c857436586ca2eaa58ac37315a12a3638386ea94df052c80749858c320c3a1ced1b3073924be49780d4926324c41ca490d82060c322a9c553176a0c7c546455386420c945424517965229bc18a8b26890708fc11b8c9a82433da41164115822a4bba059c5170b76145c2a98121216617dc2908483016642342ae8c6921b2243458a8517090602cc2a98521024217dc2ae8c6921b2427c2f480f51af2261465183e1252e425411c8d488243154c0908ff70496120c28b803f0166423401280790aba0f9420889c1019202e41308f9915ed27066bc8d491b7e023c6e045538aa6120c0598517213e0a0c45790b31382163486c920b012a3e2c623835a9383154c85988af090602cc846909f0bd203d47fb93db06ba270458ac0c915ed2706651909d0a2600bc94b823d1a91154e2a98121890604040598517050643640908f8a8aa701e424188af01fe00fc059908d004a145c84f8ff70aa627044368e9113562bda4e0c5531fee01e424188af007e02cc8468517213e0324012887115ee5034748832e8aa702cc9ed8ff70906145c84f85e901ea35e42a99297130b10446df87911b81154e05985130906145c2f48d49280e14cc2a988270e7626146df841123a637024c2c0b30bd20f8c4e04483820e261458a851701660d042c6908d004a0a0c92984830a4217dc2fa855d0a16334483e8af68907494c9a08b150a2e02cc1a0858d211a427c14188af2a3a33444388af706b6120c63286010e563ba419b885319c13ba617d895f19c1120e059908d004a145c84f940d1c5e120ca6a83369c5f0b741974d7386b609cc4834cd1a9da4c148124b1581663712586c5491ea252a4285845109ad2bf611582db004d1d361ec83db1ae50cc61988ee915fa1d3458a8e2f16192c66148828519a10cc619884f316323ba27ebd101158d3d160eb80a311c53796570837115e10da61b48ae0820b009420981049b1b02d40608aee95bf0d8c1b78ade9b170d740be894506b1339e6c6828719cd2bbe471802703ba049418740b395de02cc84f8ca791a62382496d4e511df234c47740b38a2e16ec059872b194e07ec5778517050616b47e0892d0216041c9828d8a925b329c0598aef1bca1cac28b84832a3a418c2db85ad03f601fc09f8f4507d21a1c20b95630c324d044964f4580fe01e4a888f4526ae3fea6f2c5170166)))) (q (q (ReplayFast.packedGroup 6 0x642ae80b30bea14842b983e504d23f1445081db04961aec19a416382c62efa134c09f07ca02cc2fa85f7035a09a401f8411010a191c02d883f23ce023a134c09f07ce0f942ae80b30bea14842fb81ad04ba006413483ad03a2074c0ea8fc504c2191c105907b20e62224746827d0b4e0b6453d88e68b4f10344cf88b684d3027c1f3855d0ae602cc2fa85f7035a00644608f411fa2074c2d382610c8e51aca31907b1ee241cc67d8853072a09a2460c09f07ce0f942ae8573016617d429085f7035a097400c82610c8e23046238c6704fa3304429808898cf20fca359463010a0104630ccfb18bf300c60a84411441311e2fb85210bea027c00c855d04c2230412e899f188d313e41f8e1d28d64de2623c5731d3e198486048c1813e0f9c1f2855d0ae600648518fc5114202149828cc10082518c460860c835b16fc05941a5835a069410c4c3d91fa152a047cddb1b06378c0478d4e978704ec08d90ba96bf257c5af4a3f864a28fa044ccd51b5636b46bb8daf01124222134cda919aa53bc6d540b381661c942fe826907ce1e6c04f825d1786433478990d297871c942ff8e8f083e1094264923296fb2df46e247e799b637446f88ddb0fce378a5dacdd7052a336224ecd15052a330a059c5fd04d20f9c04f80b3007e021400a805900ae016c8668e8d093a23369f58552893b44e44e590ed035a106a059c5fd07ce17a4059849c8aa7453c6e842758aa64572059c5fd04d20f9c68d85fd04d209d466b83e707ca15a42ae85730f36027c2ed8a7f114220fc042800d119a13fc13f8baf1c5e02cc1ad4baf820a36ca466c019119909d62fe83e70bd209d424eccdb1ba237c46c1851f22f63a9475642758bfa09a41f38d1b0bfa09a41f383e514fe22841c6839504ea09cc24e4b89812a0a6c8af88db804e216e0be88da84d317f404f826905522c142ea90970ae6263442d803f010a01645c482a5070a535486e4b89813e00642fe8569055223f42ea90970ae626343cd829b22be35b430c830f11aa437242dc2a705560dfc42d8fb52729239e6c88e211ac6023c70f48cd91ce142a134c5fd0ae6233419a85fd04d2092c14183e71563374453dc7b3145d23362fe826904960a0c1f38569131a027c00c88cd0e661f7c47e93a914f60a94153933f074200fc10c808503b21e3c00b928f236a183253dc5d5013e29ec83b82ab03a21e3416e915e94f70ddc1d0885b121642e2466c5fd04d215cc19c85fd04960f9c2b4855d131a027c184830d03ae074c10c90b9054e2e24804885a84d317f41f383e5013e176c53f88a1107e021401f82ab054e09a4136800d093a0e3a306d4310c19128e6ec8d9d119a342a059c4a3083d027e04f85bf016617f2480ca9d063e2d22059c57301652376185932b11c5229e5588a7a8167027c06580b2913f419410183068ca7009c49288dc8167229c480909f01664d04329898d061e2c147f3830a8ca7227c3294bab88ce38347134ba3a13236aa329c09f0196194a5c4c2a7068a0aaa329c6532992240484f80b3013e4d04083898d0bfa0c34582824b05523f8c39b954496bf2de45af832314f1194e480809f01660bec7c5909f06721ccc0fd8f0706ee027c32982a6970b08a47464b8186420c7c55b4ab195620c7c1928c5e94f72d8c5c0832314f52c5647e947a92d74cac4b540b3a13e02ca586d15b26352b4ea35848c95532aa461e49c597f62a7418a8be0925f0dfc14048db804a24bc1ae40b3914e236ca6480b3113e214a329d341274617fa059c6531112236c05983e70f6623420c0c01d030247824cec72b0d1124665fd921317d5236e48c88da8deb386c65b86f51c2524f663f8c4f06ce316a497c27118ce0d6a1ddc3bb17cd2486a3584a4923b455412949198ca609344534917804a15ac3418d6c921f1c944ce85fb0baa2694972490b813a0a02484ccaf0472354222ac02308a9241e7188e051c4a22ea482c09f01964eca480c5bf013d236e44f8334914f4e3c04f46538ca6027a44fc09f113b15cc329486f8cb6556204fc86f013d041697f80d4813f0414991809e911715cc2fe47a19a461c2a39ac05b1d6104163d081050e6607ec7e9888b048e09247628735216622bc74b488b83f6423439987a10406222c6678ff70bb603947e0889d20b5222e7dd902f115e3da2082c7a1020a091c124923907e504163d083390e5615cca808601252e450c08247a18f4221be2bb809e90672e7458a8b8c8f431e84129809e8fdb0db43f647a18106027e04f80b316491e4639286ea8d7717dc2d682611afa41ec1874501927a352224ac5db280110b64b78f430d8a1c2a198c34905c905ce5d18baf234e2e220b3ce53045d027e04f823502ce227c05985db0bae05cc4198553067236ca0b9c5010ad212540b3809f02e6041c9a1889f0bae17543848331061e07ec1038fd3270e142c16f8d5882e7027c21681730bb61d0c05986b10a0217d41f38d831be237442c1886e8a034ce404f442d913e027a0b9c09f046a12540b3807f268205cc7cd8b6d113e1c242ea85d722860c3c103892505be240497c850a82e7227c19c87a0813f027c2ed85d702ce125411a817326861404198842d03fa3eea280c5db020e1d0c9a185d70e1208d484681fb10663f4c18793e3040e15a447e933f05be03041c9442d82e6041c0598167046a) (ReplayFast.packedGroup 6 0xce49e28c4712be2de2338ccf70a4e393c39684dd227a1b749a7942f265a19c48c64e4f9c9e42b48b24cf79dfa33dc726d2e50e5a1a346d2947b065d33de77e8b8b867211a69e280d4846f474472683e901663a94141918b1c9a006405983e9083a474475285b3050617147588469227a299c30a86831d2a1dcc6e0823719ee31945c544699c9a0fa400c80b323a23a942d982830b8a3ac42348a669d631c34865860c86370c6c5484ea5883a3a943654e1f9c3e282a752c521083a3a7c33c867f0dba3ca2520c44514811b2ea658fc70d961b5c91e4e4d9c9a0174042804107ca02cc75282831d6239fc94b8c59231511a6302866b286211a2758c0190b8616cc4b785c5083a3a4489e94a91d561a048bf84f90c2a478c9ba848d065e075c88592a89d4b10740598ea50a4e1b74756d4f50b8d3aae3ab94a928193a9602e8085008202cc74f4a13942630245034e9fa8621dca726ce4d0b8a18fc02e808500823a46141860c9c9b02cc20e8e4f00ba021402083e504ba393473d8e7f0f2e169a73dc0b31ad939361f280b3252e393473f8e73a78a290a727c6dd22c9393619a82ed00ba0214020841d252e3bc473f94a9227a1542718c65d2ad1389e27b8b211f7d1ba639186e89c4b335c15582749c4355cc4244adf8e3e2b7a5dacccf18ca1c2a541ca2b156a1bba28bca830a2d2cc65d98a8b063e2cc2274cdb91b6e13a46d44b9f9b7233546db91f71b592d5e1f2948c950b17c41208b5695072a0c5cf831915092be67e6808489d317c457c43c7a8622c2c1e384a3a132128a1e3d431093a265c5da93d509d20f1a6d2c7050dfe1a1a4d6c5f11c9d0f1e24e8bb5007612744cb8bb5078e3dcc4d686090b46369270fcbbf088a2f0270ec92516d9386e12e808500ae491a709ccdb1be237bc6ed8c5923ed383638487070c4a24aa702cb2f13e611145984dd99d660f425e3cbb323922f1a6a6c9cb19e5352e87a85528e1b13e43864b5388c6390253bca7716a60c545ae4cf799ee352c2358d4c9b8336ac683846b1b61364639683e90cf255a45334d8d8e5a01741f2953f0d1e1374a99840d0ce135e66f98dd108de37b26b9c5610cd600641418d7188d218144d1442d8e4610b2234d14f19b211a46ec4d6d98b21d5a6b3cd270681356627885c6963710e4a99423b84763752585cdd51bfa49ac6d149fb83b224e24f7c7f1083926e658589ef08822c6a3abc9fb2aa627ec4dc87569a7f24ac21d4d2392220b32019ccd90066342a68dd14f1b7908ee11d8d4a9787453c6ea4b8b85b2154a436c05b225a039443648e78826137241fd14f1b55045674c92b902291ea60078f6e8aa34fb42a84767a52e1524282463b9bde336c2a9803508121d9c0458de28523336c1488dc48aa337cc6cf8d0f1ba250c401c87a8878f14442a883c688a32f0c0d090ba84d32efc5058441177102ce0598269081218ea134c45102c6547445780b3035a16b42db809f04ba17a447387970bb63854746883f20c6076c04294d5008609a2473c4510c760f8c0474269866e09a2460cad1173a0db45c5463b82c611442f488c088a3058c05981ad013e09747bd805b0c7602143cb91cf057e010c473840d08a23f141ea8e7104c20b7466d8def1bda367c6878dd10a26346a228c0b311ce027c02d80850086058c12e943f08a20fa268dc1110ae9239e04f805b010a010c0b188af2a3a2c14385872b04ba06b4059863b0f2e0afc83185ad0b6e10e447383e884ef081413b48bf802a22fa3bbc5c10eed1afe12186be95bf0c8c9814263896e098a446c1e5111926c668089b0933707aca27499995be4d223e7c2bf1cf5188e01d87ce8c37188c30d4975a252266a4b8c4ef133124d649a8974924725cc4b848f59a02248a310cd0111e90cc63108330919f079c75540e981d2233a45ac7291169345638c8a7484c32414130434b853a0d2a482c9050031340693d801899df020403d80830032009a668d16f28810a3e2c1828e998305e4a6f4cb987023d4a65bc09f1c99326e25c93289913559480f4c678cce4a72627c587282d252610389488c77027c02d8085079a058c31d8a2b12174a5c1f4463b8166242c206809f00b602141e6802902c62c14300872b20c6514c7bd85bb035a097497d88af0c76313c6338fe103b2318c45b4c679f5208ba627c2750672311e6838dab255a36ea31dc341188e3f8411784f9072a062431d895716e2501428f809f067235c44538deb1e960c7c1928c88988f07640ea81bb0729114604f80190a923d44a54845104c1242e582890b086a2dfe73f929694f70e541a049579a020a1c661490b813e016c04283cd02c62c14300872b20c602cc2d692fb07d24a5c473c5491ea22dfc73848c19bde37444ab8d4e8b4f0b64306426990a63bda0b1c0b3035a027c12e80190a4217d42b9855d04d2058c01f8f13219a021483c805900b61aec19b416384d2027c1f383e50aba15cc05985f50bee06b412e801904c216ec32383391dfa082c0b1841d0b4e09f412582d91143453c47345a7a8c60f9c12e883f010a010467d85a7239e0b645c845a79cda54a20b1c8a1013e00642ae80b304c217d42fb81ad0a4215cc1f382690c8e0ce4a31820b1dfa0e5c2dd854d04ba01ac206943f133e169c62791151cea3a7c0e8890b1ee2198483b8cfb05b20d840b148a1813e)) (q (ReplayFast.packedGroup 6 0x9c139899f0802299c22b955c8953021c11bc3e706721a0c342808901661ea4a978e9f09ba103411b43ff85063532139c943246651ea043c3390112021c39684dd080e0ce4043832f1c9a1cb426e808928221ea4a7c8e9904ba0064aa591d101660fa402e8a1f085e0f54a3187f1078d021e19c832f0cba0224043804304e6234c8e8934100f20ffc2958681027e54bc4d5902d003a0474072830f1f7e13dc27c8f69080a1a8432143ff81120ce48e892530aae0cbc1f1865d1b4a4b94903948d0812101c09f952f095200748dc82a70ee909ce043827324a602242038eaf016610241e3cdef1a1e37c41cdc5f1159909ce021808500b6316211dcc1115ca305460b8a9717ea052c38e836f073502b691f890a806700cc01d80371985021e1e3807f26820fa402e8339065e197404480b3010e54bc08e811f027e0c3c81694a8810f0cbc19c9341115a494c07a83e90cba02b434082731c6610941ff940904760c3c01b83c50fb61d5404386190d020fa401382db2aa2287c1fd842f07aa0ff46ae87ad1e46142a1ffc425268222b49298ef1252e03944d587e7003a0ffca7c94a88fcf22b4013812b093e50d41e98b23128648cc71b4273915a19742c5840d0a4e33447578985061e09cc30c87f1281626cc21694250fce2c3475382a2930b15247a887f1085e518a056c32f05da31647788550810f021c0508cf301590f1e1f4805d011202cc0428041130a0f1c62c4a1f87d254c48f184a113650f1e21284af07d20ce433583110a923bc494b893307f610c42178a2b07fa0f1c3408d5d0f5a518c26b86af20d20d3466b8bc3178e273e2f88df0930b0fa419c8c59081a00642a48933085e256c3f8868128c5256ea02877292b339fc4994949816624ce9538c09143e10fc513477b8ef6144c838491396922d0c21f8b4a9217300c60a843f182d1fd62f1928b05891cf619f8d9889d3257c5388b4102130c8c06a40ab9b56341c6dd92ad05060e5467040898e7a3e7c39e80890212504477e833920261c9c380920501ca038492981fd1f9240fc9a080b301560f8c02184e90fea50341868853173d1fd6101912d15fa0c2a274c339071e3894274473d8212022480987271dfa504481f80b30e7a0f9c38694cb21960a0c09f8b5e8e7b02240849041082602cc08480892822404c39e82831dfa0ce438093410fea5034186885311a11fd60448109240a0394485473d9dfa0ce472784688ca738dc197427381ca2c84a878d2312de194a084c2730cd602ac1f183e701121cf408445118d923692084c0ab07c60f9c139810910ba1c8c288866b08421fd431d820300b60f2c7b487471f7e177c28547f58d8e36923a3d47b1c1d0426288808902120a0c07a8df119b61d1c6f1410984e602ac1f183e70cd618ec04480ab07c6144407a805b02120384072853119e6336c6f18ddb1be200d43a74109a68203d408487b103ea335c09f8d0f19b6378c6ed89331be11446044827301560f8c1f3866b0a221cf67cd94bd225a18ee6f18d4f1bde376c8e987f50ef514462888283015602241f380f50c75144628880ab0a5202249a0827307c64e6c1f380b30e7a252448992e5265a1b7c62c82911b29252601288ad0a061b7c197868c922702ac1f183e704e602cc04485290a221cf43b68ccd0b1a03d462c87508eeb07d475789cf222e0474926473d8406389c8a1842d0b8d1446055852907ce09cc04493411a020394590896f0a22543c6918653a5ca261471c4511815614a40598089164209cc1f38d010a22171c20980e5021207d4021925300b604fc39e8c6525ca38e44888653136e1864489473d827e400c7f7829d077a44ec6e2451190ba244421640ab815614443ba4555827e50c2288c3e5015609cc3358dd119b6353c6f780370a6614441e287d30e7a31642aa4193aa9229dc21f81928fcf0a744a4938d22d516161ba836f18010fe638482f12a6502ae139808901ea02cc6e88cdb1bc600dc04580ab049614fc1f28ddb0fce45ec21485210fb60fe43aa8585015a360c1418d308157374466d803700b637bc28883c50fb61d5405680ab0506062487a82d9052212146d2868d176a1cbc6ad46cb9a4e3c3a139c08904e60f8c9cd83e70166376c6f18429168637bc06a854f181509ce04480f50166107c20e82730d960a0c6e88cdb1bc645ec4ac895a84e709cc6e88c591bd509ce1f4805b0406022473892970a9201fc7cd8e7f231a0ce4a548f9129c2009c32982731d351dd66e88ddb1bc6353c3ba917a80a72a5402989d89ae310dc21a884903aa076c9d14089803202241f38043010a35c477e8d8d0e5a39342958ebf29ea190c4b7861928c64a3c71c48e78e5a239a6c6cefd06723afc31f84689ae302240218085137a016c1f38e7a8113022420f46718b2a16446ae460da73e1774a054237a1ea1832044c019016608dc33883e90a42022414191d119ee506c2b081d31ae2364434184ff0c32227c4448ab09ae319ac1418019286235c267bc5211dfa1c343208b5f867250c45af8c46811319c41f48521046e3bf40598cf70e5a552c75f91c7284a4cb41ca947b0f4a0d0428b808899ef3afca654671846e3bf4059805d07ca0214020867105062de467b941b0e5a074c26e913d0dba4d3c6c6867b065e45fc27c8619231a2dfc1874cf7a27e10725bcce4d2862) (q (ReplayFast.packedGroup 6 0x171c5be85529167001c01f894a9143109c07f8101007e080c738886d004e36b40918429123e36ba43ec5f11b711fc604f92c3135623ec47c88a511e62b7c47547e7807e067c0d390b8822f22844e08ddd050a35ec6bf8d81022e35d23bac203060221f2357c907117611cc5d546898e5a52ea2d3c6a324790c6e192831a8b1f149cab486c50b8d15d69e28aca8aab1b2432144a390da49d224fcb8d15020c7c5924405a74e4e7211bcacd1a1d02ce679834519ad02b62938eac81131a0c055401b8e461a22003c00707c60f9c00d8405094602b40448237291a54fc27440ad9e7e50442744089894610149a0800707ce006c04480b3015a3e6ca52849f081233cc15390f31b2902b61f380b309d202b402d83cb2a7e1a3479c87470e46190c27c8619282a3daa251c01b1b651016003804307c60f9c3f38088874b1b7ca4042d79b2e2a02120c5c5054e0aac1bf915a8327109c424948d22860902056c19309d1001e003801b01120b5c11b8019015a0f94424824b074a1cbc2b683a7075a127c0e881d503ee10ec4958f9712d23cd42638392874b006c00382d7015a0f94424824b080a02cc386823707ca21243d4825d00320224493843b03b207541d28903093e3cbc2d340ad87d2006c0568457a1e636ca16bc0071dfa006c05982d724a65134a52927d03f62db437f8fc901c2128ca56870d08ae26442aa44a3800e0b5c00d80891f36529424f80f507d24a5ca06875085af0b5c00340ab8e1a42ba003c007015615d49a09253243e07d480380f5003602242c786af07fa0fec21284a3084e0fa43ba83d50fe2081445688cb0ea11fc64d284d68eeb36ac66a8db91b6e00dc2f887d4800f022405585752682494c90f81f501ea04fc00347378a4e1b7c31b802514ce24ac21646af8d1a3e5c5ab45759a9602ac2c7941100f24d0407a801b011202cc2c58db3081a1abc29085610eea19fc33c80070aea080c4618ab08aeb269447285c70e6e04fa003c40d1a1e336c6e88ded0a3e11c40c688d7000e15d23bac0b31af2242a357c3e90d1a54ccaac86af1ea2064ea0681ff03251abeab1950a8b1f006c25044a387ca21241258405a1ea2ac2055cd4b080a006c05580890b160064290842701660f94424824b048213a42b084a3134a171c263c2831561128e21380b307ca2124125824109d215842908089081a162c00c8f971af235cc66642419b5636b46a38dd922f502ae044801b080a103405983e900ba0f5404280410156162c00c84a10d1a149c4d285c705062f0c41f8241027512862748db2880b10143d4825d0036022405984a11292474475f84c7084a19ac3968edb098a40d42c794f504e633cca1889450945131e274870d12ee42bc62344a1880a097404480b30b1650fc290840d1292474426384dd0b8e1cb41418cf6880b097400d808901660fa402e80850082101449984251d7e3b6c81a94f519e62de2202c40d080a02ae26e903f1d7e1cb4274863f0155101600c87571d5650342a495210d1a39ca014c3612779006e00d86af1f3600a439781fb07562db4194912d1dfa038403c8089016610141f183e70ee9127e4e5837722b510169a09253243e127c341867d0ada15842c98cb7080a1e9425086a51af226a224fc3e92a661a1c2c984050f5a3d242128a1f093e542a3d6d35128c5164e2c785928d5f006c77e86ae8eab2c444f58445161d1abe01480b323a21d5400d802906522524710912d01121abc1f187758812384a357d1d1003600a419489490f520064397808901660fa421783d5128a0ff41fd8e9f0eea3574a3187ad0d5e1fc472b91908eab1a0c043c3e71d3d01fe1c1894e80530cd400d80b3005252b41f283e70e1a3bf40439253268201e403f8f9b03f62db470e824b243e038422b8991023a0c3c3808705075615568df88b688af42bc228d4311215021e059801b1dfa1c342288087215e3a7a228c01b05af02cc77e8932846f039c5b6413b93ea2d2c2228b48810f1ea4020813b010a07dc02b845108761c0c7354029811200a404380ad87c64202043c3e91bde336c6ed84091be243d401a850c805302b40438089015a006c19a82ed00ba0f8c1ea843116da006404280290082374462c851f078a3bc43e88d9f0aa2043416b8d4b2a42379a056c01b011202cc05683e9008610246f78c591be243d402d85f1010a3e6c5b68fbf01c213dc4598b98815b3bf44a48f9b252e3162043c3e91092010c62c805b22865234042401b865e0ce40439341115a01fc03c801b0ada0f9432e80ac810f08dc00dc45726820ce43aa8089065e021c456801b0d021dd41f4948d109210248a18e128037115c19c875506220cbc043902d282219749729207291a0f8c2aa801a8eab0ce422b9411010e02cc489445786720224059845723a2552c39684dd081a0f1a22bc08906720cbc04380b304ba115c00c87550d021dd41f480430fcf1024042805b1c251dd61f1842f07aa518c3f893968eab4b943aa83e90876010c7fa4755816601741f18085008250c4254cb7516ee11144fe44578eae1cb426e84c504e5021e19c80870ada0f94197865d09524d0403c807f115a02b6056948d109248fc495824b004e0b7e16f830e815b02cc0448339065e4d04456941100fe01e41f283e70d061a1422b801d01c226ac09d94310159115e2b0856d0cba) (ReplayFast.packedGroup 6 0x142c47289a51fe6064c1c68d890a2d05f600e8561248e1aac0be8e9506b616444d2839480b3015c06080790cfe1a0c1d68679000e0f9c01f808500b2016c18681a58f660e6a03cc0070432015c060866b07ce00fc0d2807907ee02e401393a7024633ec6e88df31bce367c30882f2834b001c02b80c12836058c1f3825d219a1f9c74f4117a08a3552060c057000e058c1f283e7007e52cc38681170202097404290cd0fce016c0fb81a523ce42bca188339018213a42088236834b001c01f81170202021402d825d219a015c0b181a50f5207540e994ad0e1a0f941f38fb310920b343848927091e106c7ae891e822f015c0b1870d215e001c01f805707ca058ca56831b0172086403c802702464e9c17b94b307ce08ec8f388cd0822106408b94b30a42264c36c85c68477001c02b8163043200fca56831b00f202e40138e81274e0f9c1f2812312da33ec06482f70e1a01ac7d9884925d20b3448f817d209a1c0c383892720260d6c20d84d723ea154c1bd895f04750c6e02b800702c61c341f3803f04ba1ea48668f1321721f9c0d293ed02f6117c6e88d0f1be637146f38ded007a1ada17bc00700ae058c10c94ad07ce00fc02d8889010a0bb44aa80b903ba009c08d81250aa108de7048ba28433076407f821881830ce42748c6e80af08dc1f18057000e030433582f6846f0c6c00380cb000e0c6c1f4807900ae04041e183f70e5e0eaca0880ff018200fc05c80c9046e009c27a850711de50c44698643114a23dc45c86e1243108dea26872f0756027c9d382370cf63cc41e342378e5e027c33594310d0e08dc1fc8b45161610444d644698cba2bba1e1c057000e030433583c307c60bda1fbc0ff02021b2a1e1c3c300ae0c6c00380ff020201e4060803f281a02e41fb88e1004d0fde963839a87870c6c00380cb00ae0c6c00380ff020201e4060803f065e197406480b915de08141038025115a0e2c1ca81d724390ede0d581a303b90e6e897907e8677097400390cd0e5e07dc78983aa8637001c01f80850182017402b866b07d20bde205863a8183015c003803f00b6021408080c10e5e3b841d5886b077e21b2060c007007e016c04280cb01810abe5809296835b545c6938f608183015c003803f00b6021404f80c107d206b4346953f1e7214ac3a38723055e21b48e38db31bde2a146f842af80ae016c0d68007007e021407f810104064b1c4a541ad800e00fc02d808500ae030407f8101065e0fa404f820313561dd420b83c6818303fc080805b007e39c494b80c10602053ca9f88d881834a5c101938703ba009c0be81272aa9015e06081ad000e015c07a83e305ed06b610181ad000e015c0808079055e0eb470b870106363dac27684f90c7a11a218dc00701fe040401f80b9004e4e9c46e42af800e015c07f810100f203041f1803f055e0cd20d6c00700ae03041f181ad01ea0bde20584171bde37c42f890e6835b001c02b80cb04060ce4003805701fe040403c80c1007e06b4429886d1ed636dc04a84f70a5a144c013841704fe102c09193a71b720cec6d78db1076e36620d6c339000e015c07f810100f203041f1803f203e02e437e8c5103590abe1018301270e07740138127035b03d42058415082e37bc6f88ddb1bc6379c6f685f10b0210a424983f680af03041578efd000e00fc042805b00ae06b420589bd1ad9015e003803f010a015c02d805904ba0f8c86681f7081643b470d808e855f0ce425040c38e123c9a060c4fd055e01e406080070196030c063c0d50636035459e831d14e1030e19a927d0e06001c70b80ff020236ac06488bd194e030c45981231b82414a061cdab007a03fc04f80f51ce244b47b5843b247650bc4508db90faa20fc2d18c0e818313a400384fd01fe040403c809f055e0cd46db8dab01820a0c06388bd1a0e0e6c01280c30246370484c40c189d2001c27e82af066a36dc07f810100f2027c01f83c31b52230c0128dab007a06240ba80c103ba043c08c81231a0e370417b43c3855e0cd4274800709fa36ac03c80b901920e541c586a3078650346f543c3800e36ac8bd87d30fde36dc07a820311420f0c43e8446916f0ba49a89220855f0abc00380cb09f90e6e150839b1b711fc65308c8b088231d227ec007007e2be2157c2af000e00fc45b807909fa49f470b94a50e024cac48a44fd800e03fc01f806b117e080c01284fd281a0d843f8838a917f001c2748db701fe027c01f89ab117e36a4461c0d51b5637ac41f854f17fd22fe00380ff020200fc4d5838b01722554845802687871ac46d586d90dc61b7ca728dbb0786414c3028e271ed234a245bc2af000e00fc12e8085219a22dc02d88bf034a13a46838db51b5611c482942af8672001c45b8079020203fc15786cb9d0222f40d8802501810abe19c88b7013e0abc365820501aa23fc47089510a9e4f4a365c0250a061b8c36f8f1112590abe0038339116e03fc0808079013e00fc4d582af1e1e0eac3808703078e03fc080809f007e50bc05c8955004e2bbc0ee8e271f7e05f413f9002855f0ce445b8079000e00fc07f89ab0202027c1d188c3029e048c9d38915078e3c04ab486cb0b821b3436f830f0a860aba461c339116e22ee03c88b2916f001c01f801904ba1ea40428f13219a238c02b8e6b03ee3c4483c90ed0e024a3c17484ff09e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19ba18bc0d517ea0c5c5ef45d19b7236ac2e88cd490f323a4373483f9e7a27d23a5c00f0e95127e212849f083d18469828ea8868f047491040c7818e0fca183c347060d031e2bb80c70b7e01d2063c573018d0c861908610818f21e412784e9018e0a3e141883e818f15dc063887909d1031e06387310bd22224747903b1b560a3c6dc481b903617fa450c55f1d692226063873109a617fc75b87431b563824517487d91fa17fa43ccf3f018d002600485fc90db005c07993a68d7f14cc35f439d8e2a0e72427ca8917620c545d247ed93fe278450287ed13ed0a2e66a8d77051636a2147cca119aa0a3c6bb481b9d1e48ca3e4d3b114390c7605387c915e629a418e8b02901f076c7a24297964a0a5c5a747f18d460e2a3f7c43108351f9e06a8bfb06462a723eccb7513fa11045b54375909e19ba14bc3751585031e1f980c70aee16fc14b40c7a772031c2fe474f9cd20c4a37cd0511b551bc6766850b13062b4a344d46b08b10c86190831f147d0c864ee832113bd145e5c08aae818f15cc03a8db309d254ec399855d0ad2027c00c898d14fe1f7c47e80c7252e3d64117934714e6186475c40c789d24ea4063404b819e012a189c313225d127e1fd84d680eb01d424f829711ce1f6203ac6f900ea0a5c3ec8f3f0d12145c6d94187802e061a03ac49f052e01d4a0d81d503a63bf42b99411281e552c1f086f9079a105420386f10e9e2cc428b941523aa004c543844313ad1d3e6dc8ca11b5a33546d78f3d005e1d3a03ac6f9052e127c77e83e10fce18d42698b29166614942bd903f1d7e2b043f08b2d166a18ac0b08dff196a355c28c80748fcf0a5c77e86f90bd2521413a8db91b5a10542038cd51e7a113c6d7449f852e3cfc37c849f107e1be614b87d90fce239c1f987d9052e1f9ca0880190ae61be4a07954b0fde3cfc69b83408fdf1064a0747e796fa0a5c79f87d92a96357a3ecc2971e7e12823eac7270dc613723d4c41329091e3e7b481668eeb372c6d4475d882a0fca39dd3a705cd1be6290858d238e25bc391868b0b1e48f44d246f1886e0f8420f46cb8e1648f42f3426584ca233a009cdb30026343a35bca8922062a2a31ec0c5129518ee91e850a8c6b14947be462f9afa0c32308c9d514060c8c4fc45818a7e53f20c3c015030e394a076c0ed004d15469a38f588a5b16c428544fd8a4615ea157c2af07e113d694b83ea89cf0f34062804a896b380494b44938c6a139c317448396fe3d421e1c40b08690a5e2518a71052e027c1e18db309d2365c39989f5002648a46879277074d0a5e1e1829705ae36ca14bc3c309ea13f46d98863018e13a406a8a9f0e2e2a7438684831efa14842918525157a1f64394958f092622545328a9b03ce12d40b7921b102e1da414b812d08b23eba27ec4f50786365c6d944f5878636cc5a484f509d213f41b0948089fb13a4ac78b4901aa2b0c5388b45027e3e14097816d1a420dec59f44f594e22d2c5a780d509ea2b0c21f84451686430c4fa44f58b4607b438c84c10de20dd49768ed7103619b437c93c289273a847c882e9250233d21e1c4a3164a124ca9f83c309261a343138f392a7e128c5a48a71169607b46d984f5168244bc71b947b169e168c1b88a571a3a2d1c2578c35122513d6538953f0d1a1cbca3184f5169e563c5a28ac3027e486409786e1230234841498c8289eb168c27a836106ea0c6c56144f583da189c68e84bd1689131ea7d83f2878747bca2b86590785124e251856d0ae615842638db316922384249867909ea23c44b4891289eb15b42b984930cfe19e45a58b4f1e5213d2249cb4b181a3e5c249912f168238dca3d8b4f0b460dc452b843f18822d1c43c8b42892730345a5871d14e207b4470872f0d1625bc249958f158616c4a2386e7095e0d841bd84db167e205c0b6876926ca4802249c8e10e5e1a2c4b78657169629c45a785a3087e2d0c2498c83168a04fc25e831b036a391a249cb4b11c2162c249844513e913d62d18df0898f2c94251c4a31b650c4e2638a9306262a42263c31f06322f72251c23f1959124e49582f087f315b41e343f79ca640ba1e3c67f0cf223c4a318b5085af0b5c59243c38cae09821cdc0e526090cee9d382e886371cbc90142f7925610d2179c4f3097a25e211dcbeb06ce30ca11bc02117e908666928d2d08c634ca0ffc75d1c2106962338e22832713fc6ac417d86d63b5a0b1c7f102c629742218c7082c710fc2228a4480f324f403c8a4a81831cec1e840b78a42158466640858b9a172c56c4079887e290202cc6d10d8a399202bc16f0931007e1ea9490800f001c00f80570196006202bc007003e032c02b805900f21a0c003803f010a016c1f384c7003d01e602c805702c602aa02cc007007e01e4080808500b2069c53940878e06137203cc007003e01e401f821900b23a043c7890280f302dc12e405980ae007c1f38e90803f015c003816307ce00fc0608059040a080c00f8025101e01e4043867f0d0619e41d6896b1e6236cc9f58516810f50c449f4079804a06c4a45405980ae030400383e7007e01640e98101010a0cec02d80790d0607fc0d24079800e016408080c104ba4334aa587e700ae058c043405980ae03042b0856d000e058c1f283e7043201e433f86830cf20eb402c88bb274e4b1c44480c902fa128c04784110b26) (ReplayFast.packedGroup 6 0x2b5e4dc8e5d087240e449940b1831240e456b8ce50162382a558cb33147902c604580b0880740843508403239d004e0098a96814310641488ab101423bf458c40a1882612bc2cd80a1207e1314267813f28620082050c0a108322cf61488b1881431064209840d0032170c3f28b5300f6020459e903f027e03549e283e5014250c4a0c40a19cfe028421a4b3d8fca0a0c209823516792d4e20c87e50506104c11a9229228223425a8c80f0c5d2cf656b88d0966b0c8c61d4b3387ae2a42479c1d703b623ca4dcc13d265923fe46184c302c5230e4dc88c3088a26e447f88c296630b346a081d91ec109162228244816300d40584b23a85e064c4d849899552276c2228988837f05d40df4b21973a2b442608b96963f0d0458c4b1d8b162bd258ccb99140e11145cb4b1789d21f22589c0550b8a507458987c99e7a26bc3e48d1e962703548a08af90886173a56bc0d50fce45042228af895ab2b5456b844513c52c462c69345106126664cc8a0a85d70bac38549999772110c5e0412585ce0b940928f5486d326645f3836917190b0e1619304961b400414c4b0b9632339a584c4f90cc24d1a547ca8f01a902ee05d956c96070fa41f9805d1c852c064318f7d09a51c6e38d83f28a6b01ec11181530a6916262c4835c84ab15941128254951f2f241918a8e95fb2b841918a6495f32ff41918a9e87b30f642444af3831a1d52577c3d50bc210d2569ccf11a66062c4de417782ee028a490c4f91241294e17f956880ab294c5698a4500aa104c56fca590ee52b662bc83e313212b4e558940e95830ef44de4ab18826291252ccd0f1be611cc6f643bb9ce21bbc1dd484383de210a198c33127023a5a529c7e50671257e73f929712bd28d64838a33925610e24d5c435086e017c9c44959a1ca023a043c08708691f96522895921ca102402a8283046a1f924acca45082e01541238c8f04920ccc72d82ed12b11f966878ddb1a9e378c89187e523a525666f78cad048637cc6878d611b3d1ffe0168d608edb2f9c5fc8bdd0ffe2fda3a8d093195d11b66998e4908da38ea02aca450812012402a80190ea204fc81f83390cfa0cbc0a0891f002e25648174751948a14a402a84090b6601243a8801912de001c1978557055e247a3a8c33900ab16cc5228055003214a41248049156215e4199473f946a294c51987ff14b10156522804900aa14a414e85b3082e006439f824707c62ac419992e51b4a25bc3b68ac08e7f08d4914875080ab29140248557214e16cc52284170812104c2948019027e01240a08e5d23b61cfc12983e300a91cfe12383f10a92142c39f8f511cfe10e48b5870710b50ac615889aa8e7f197c0a840559be6367c6a78ddb1bda379c66d8de300aa119439f4acf89ba33e426f4acb849a001a560cac113452b260d481a11f912b06020952f226e2af608e8624956335f448f434985fe0d243854a91920e10ea545d0511ba92a266f58d0a950f084c68d4a8582fe12b253bc26b107928f601389071dd910f621e8a3c81431c1c2f082a3014210dc6b8885b120d020e041800691af1c9c7f446a79592235a0c3c187045d046e08d81c0830b06141ae86a705cd2986732833294bb23844844a5791c237b2524cf79126528ee8ad8d70887b10f451d406180c203ca522c2830aa51aae355835a948335e43b94a3f850628de11a918a91b741ec8638438814300948ad80a111b5287e36286d11dbd27de28e886093d73a2416283f693d34f7c8c549df87d63fec28249d791c224b24e1c439126526f657589e5088a2bb24d9cacf11ad26b64d68b4891c30d64470483d907a0b1a4d5c9ab149126b65a28b4f260212f46fc49ab94ba12dc52a49a996262c7425f84c319192476193891c933f13440e0411b8282046c0df4993a85a118e6f384631ba12646129832b22a926165a58b4113ea308c59b4983a0a237424bcc7ad0c8125b6181833292bf10dc21a80ef27e525569f1813a92a3394c180930a929f0cbc3b3830e929708cc195822e9293405419941b983b207540dc42dfab220b7a1f7c3ef046524fe129832b28ed24f61298338926f4b3c129492d9bea090c657491fa3b60504471811d061d0b7e31082c703b60b7c41e435585fa0bfc1aa870a83f307e4107443d887e111451b43bba52e08aca00805f0879084e10983bb22750f761ee901e922b110c62948fb91f61c2a483c0eb138504f6381813c92071c047ea48ff887e27a245fc8bf091923ee7b485e691ef23941f948f38146237a477d23d1f8d0d560ee8355067523ae471830e91cf1a84aba48e59f8e14f41f548bd917a560a17ac2f51835238660a8ae50982171460d48bd91c211bc45e48e196a638b246cc4b11859235e7eb8b748c3f1c0445f423b84762fea1abd1a325720d5a1acc359097e12f42e28af086b32bac26185c518650d5e1ac83570c3e4b12469c17b094d233658f84b7162d232e20e842f251100865fa8ae51836304c0f2802120bd20a641482e526a251ca414c35d1b1607649a8873a843720a410d48c3937227b42218b08917f1c1438487a0917b119471148bb9366142a45cc4371265173e06a8a9506462fca28bcb8118ae0c9428b4353845a3da4351822d04563b0c7b48015002e24da175c59506a6173c17544ad8d4a12b2459c1b51559229600a91ce84af095c03a48898e32)) (q (ReplayFast.packedGroup 6 0x3cfc0ef8fc71e56239429e8409011d077e14e85f70bea077c7a08fd103a20e3c83d8f4684d708dc29082130b7e2c043f28fab117108de003821300f20a8414e8019046e0e0c1c485b30b8609ac1f989b708120f341578b51062636ca135c26b04261a32135c079046e0e0c1098863054213a441f42378b8a084c03c88630542006411b82b9071e16cc2e1896f166a1a341f989b70826445409f826a857308dc109807910c60a842cd801906ee3cfc39783ad03a216cc2e18d19298a558c55e87ed0ea20a064d98b48846f084c03c8863054208dc2748f3d13c228144ea8a0313f205844fe423784263cfc43185bf027508ce79a838e842701e42df8213046609bc02a8383046d09be3418faa846f29142df80790812001c15080551dfa104c09f826f06520a0411b80551dfa001c52e4281877624ca137c079148a16fc11983e108120a74795808e846716fc52280790426102400382a1053a006411983830c520154197867b136e3a641e683f11e92203c30c894e846716fc522807904261024294800705420064209813f046618fc4db8681298a129415784dd27c609ae47086a70ea108ce52285bf082608cc02a4237a4522382119d10f000e275c09d4213870a1b7c02a41df8e6216e44b2855d12f501e62e28078817726944b785e280f316fc03c82130176102473f8413281e24ca05dca3f03bd01e605d81df00f20bd400c82130af209641288081046608944d191db0f0908ce2bc825900f60944a628232842718fc17a40bb83be01e417a8527003202ec20489b729ea18fc8bf94c511da105c2098d0d0af2185430c84a505720a8c12c823719de09bc57e40bb83be01e417a8527050653d431f917f298a34342bc861904b2094404083ef113e1e140e980bf04de02ec54341df83be01e42df82f50a4e006400394f52ac618fc8bf94c511da343430c82130812104c20b83cd094a39fc151826b11ba0c4c79e8281027e0504aa58017056208c44848756850350743e4421385ea45fc0ef8619298a18fc2df800700f2149c1418019042604fc06882a3050239a416083c707e50a0631f813f2a963434a6283130502002c1188a488503001c0a080170462134c468421385ea53d400c852711da53148bf800703be012c109829f017e277a109c0070b7e0bd4025917f0c2a077c30c8f6700f218fc68694f50032149c47682a304d6237418982131c42267c4994213842636a211bc01d10b60a020efc0790b7e0bd4003863f22fe53146868619161208b418984d31b52261c4c2825b1e6501e62df82f50a4e189c00c8a45078210244db84170c7e45fca628413079a1854252940f15820cb41518b5f21ca08dc0968141027e216c08d8d7103be01e211dc1bf1b8d01e66e2823b037e1c8423e8078846f50746e2823706b237b25afc6810d06091ca3183f1058226425a7d229056237b257ed41d077a084c0588dc695830bd42df8a45082e104c31f86830d0245fc20482a3158218fca078955800e2552560c95f24e6518a520c24907e11ae638786b8935b3a6498944ad8fc2318c25642f58b7e0bd24d5d51120c516be57e80d485eb16bc17a48b9935a03522d7c5bf0b5e291402a8529082e102478b872f07560a8c0ea858d13560f8445c49ab80323d0a2d7cb4f003216bc4d5940f12b6105c0e08ac093572d3c00c85af0d1a30342908561281e16cc4d1896f135629025a7c0190b5e16cc34685c3081a00642bc896f2226001c09d893312be134a2d7c5b90b5e15cc4b7899c967b0cf41f54b358e5a1a3a55ec40d095a135a47fc8ff048926ae0248557157a05024c3cb3f169e0d9c5a048d98a261d6a177c5790d1906fe0df88d905de30ca142cb35130d099e14282668ddf1bbc4d54b179a02348a0c8c45d0321266e191899a962703bc8544663817a40aa1ecc66307b121ee396887a8e2b1c547854ad786f633d23e7c1d90f9d25c6680897095ab020c9c742c38b220b0a2b3c2070acd2b4e1028d3c91f3006404f88f893ff07d472549e3840a2e2235dc9050d7526c61018c86933313c47fd420d816a08322dac7250b692336102903285e7080c6554191824e361a058d1a505e62332050c0a1000e02c420b88f68163028400382f513fe104c1e680b11dfa064414892291422278c50584bf1bd902c617a89ff082614a44dc80a108120f340038075066e02c426e903f1d7e137c380942f0326532c8e381d303aa26c41f883410872266494b8a5923aa0c3a058c0b11cba0a4452bc439142527fe050800711ed1c6e19c807485eb028400385c305ea105c38d48e193fa27844ff921913a90bd605085c305ea238477e80070fca295a470c2f50b8a02840038055027e2c5a17ac2f5079a028400385c30fca17140c88055160248a419089fd140a541c50147e588261c6a17ac0a1000e170c38d41bf85ea30520c8c1f7023502c61488ad519b637140c88dec814302c45a98409082e14a4050813f037e26e459e8ebf09be471c0ea8341087229644cc41bf96a602c409f8409082e02840df8efd09ba137c3f2870303aa10e406a93c507ce2c4a0dfcb53016204fc20b80a111c22b4c70c40b196a6105c05084090a522b5c00c8b53079a105c05081c10282005c0df81f7081208d414187e501612d5e1b78b9096a708d48404b339dfa1dca525cf791395091652582451995) (q (ReplayFast.packedGroup 6 0x25e24a7c247000d245638582ff28e523de01a820e80c70afc03148e3853a238c37188f70bca1d0c20e48f7853a39fc2c693050871238e2c688ab238d169e28585a72415224626a81c08fff104c4dc42439b46090c64f47ed83b21a1237ac30304591bc6648824319bd16267298cce8a3f4fc46eb44fb86061bc2229cbad087e2eca228c4d50dd90e3e4c38a9d03d62fea0a1cbe5019204fc0a143878b2a09f2198c2fb126108ee385830326f5050e0a1823b06622f942908249046a027c06580c90832105c4dc90b32a1e43642b28589071e0c9c787819305ca4fb4a02826b211e0e1c0c78a88871f03d41c78e9b0d5e50cc6de8d491122328a1c7c7ed211d0cc611d8143049203d45be8df3195a27dc6a7414397ca0e3c0a1823b206e2b54124809f0ae215948238331082a1142198c09f06f63b9c89c934321663c4481b83310d9a16c420884170956179c1f58edd094613ec6f6433181723c4481b83a3112a2454372894f11d20f8427d8ddc82872f941c781fb15aa08ec05c80c501920e4c2b290471fa60cc420784151dfa0fac76e84d70286114c8264331813e3c6c198438f847615e411a851f17ca105ca18838e8a3f2f9411d93430dea2b5412482350a3e15942b880c90492102c20a8aad24120ccc47b838b061e1bfc16e8207068a3ff228fc0f50a3e267a37ac0c915aa0e522c0c8e3066508ee08380c904761ffc37a89b30b011ffe37a80cb0ffe08ea4d9c417082a1bb23ffc25321663c3c72d83331ec20da43ff46f58dea08ec065910907161a8c3918581135b105c9fb46f5819608ec04f8253216640dc4d6838b0666396c90e821d060602549eb89cb0db60bc4198ca59121508ee11d833101961bd40fd832707563b9c76a825321661bfc8b087cf06b91bd60658331047612d41299343118e396ca8592e507e603d420582f11ea21bd2198c23b01960e5412982fb03f63b9c198423b935a032c4d984b50ffe0ccca088da507e642cc2058415095608ea4d9c0cb072a26b6773891d07e11ffe17682351b36328c68487ff1b991d763ae8106934750bc8e385888a83150481044a38db21b34251499f9bd6358c9ec8cba8a831504771498783da07cc549498585f61cea04ec2fd013a0772198c3a306612596575812f1539256672a8acd1a111ade04f86b6929f07ec1d19387243e245420d494397522eda48ac89512861b92229c453004d23de199838b072a3a9c37246e78e061c1c37348e5a862236e20a8a5882e705cc59648d1aa861a3245cc52b0d0219c461f485b8ac24f343d248438b8a0904211483f8dbe4592419cfa704b1147e28f8ef88fdb1fb425a47f188224d8421c47ed9efe0da23f2cb4118822d222c4c0250b111f5e37287f10dd918ce27686328fab009447486e8813b02741a889f10675124630f84908f932e3c5cb843f17311bc6939870a8d774ba489c46a79c121be234bcb11238d12d625a88328a37146c3eb458f8e0a1bfc2c742679b2638647038e471c76160c133468583b604ac483462984e20a92125c24b09e9178e4b394228b871ed467945b98a3e144c6ea40dfa03e037a150d16505411616588834085430a8405045818af20fca0becb5302f90a863ea82a08a5b08747bc44b58b0a3792251c5b10f4110f64e6839488530f4c17b43ef9bd633621e3c43d18aa111448a420986e208221c7d0551ba10e1e82a8dd284d7415468592251b3905f60be826b0622153434185730cfa1a141c7801912e60e1c2cd870b0b920fbc6bc83c687df05f413586850cfa0e3c1f784d5027d0fbe0be826b0ae60e1c34180190cfa1a141c789730a9a166c18894310e1617241e3cbf51442210c60b438782fa006413586830cfa1a141c789730ae63afc74f813f070e1354374438f8ae6148402a8f2886b355a445d42f593ea2d0c2208b4880f3217490386590b8201e215ccb8d23922e5a157ca1d2392289a0bec00702f90a8677e903f072905f647b817d0bea09ae00383f282fb05f400c826b0c7d05f62dd817c84d71c94300855d0b6a0cd2105d5110c0105f6003817c83f32b8c575844113c9077e91489f282fb00641f985210aba17dc2fa833502fa07e40ab86ba82fb0ce419a805507e617d42fb855d0a42166c00c81df04d616b41308d7d1cca082c83d8e030d4a0e4c83083eb135a236c20688bd02f909ae19a85f50bee157429083031c0609aa0efc33506720fcc2fa855d0a4241dc0e986bb06720fcc83b81d10bee01542fa81df13a209ae25a83ea82fb4f7c0be41f98a424a2c37881df8b1a55a4181858082fb2dd45bd8b7309662a5c5ad8b75165a2dec970869702f904e633285e280f3006429640558b8a077c0fc8579148a0154871953f082604e4a078409086a24ca02aca4503be07e403c829d065a16fc02a868104d6104c51584dd126509ae0ef81f900f229142048579053a2b641f88247011d08de4e98a6884672a9c55741f98c7e0a0c03c82a103be08d4119823721c6102414e8d8319b637cc6f18ddb0a3a00d421481f8846f28fc0ef42338c7e2914204807903be0a744ac85bf00aa3bf403c81df053a091c12483f1123a084e515893283bf171400382370a42084c03c829d0032077c2b0826b1e7e506caa581d10b66268c4b78233222509ae11b81df04d615cc09d426b8426128a0efc237042601e414e801904d6) (ReplayFast.packedGroup 6 0xf249ea86b50d661f443e9862319fe0784086926902da4984304811108ea00ec1d880db0686160c275804d10ae14bc412404d809a023439c40db8c9e0524088803b07621eec3df87b90f5e21440e78839026a4b2c06d852f0bd615fc15985d28eb318243ac4857a9b6215c9654ba388da11cc2338e40973f17dc099451b8a3649223ced297205e0fb217cc2f90f390aee2e682ba973b142c47495690dd5133626692b89713075c0e981db274e0bf47aa82e28f6313fc3d84aab81da3c72502c5f7155508360fa820c93a327447dd4929804a24a24ffc20514090e7e0f5839e93e312e44f849eb85060da2201c5c50805278e04183f283db12f40f649458e1225124eec32b000d26661bd94ce81db027c076493f927e09624c8c20313fd258e12489ea816f15cc05b491f93c6479a48ec91d04b10046008891e91c7264412c48799ace33ca3d8c50713310836101820c8807132420146ab804a1aaa259c02510f10166293805887a31a5425984968437086c1e8407f8996034403f44a3899e50a2242c3fb05e10b8677a85d9164d0b0604f82ab01da0a8a0f6c1ed12c50a7ea60827c83cb012473e41ad83c2078c0f289dc81db020c24280ed0b1a2b541cd8ed50216074c3d885c103ea0e2c14f81ad0582233214fc58d15aa0e6c76a829f172601d41278ad50b1a0e6c76a829f172601d41028ad501da16341cd8ed50216074c3d885c10582128c10f8be5082e104447189b681db2e247878b890b8212142c68ad5073603b414f8205172601d408581d1049e087c1108ad317ca540c04a80c505c23d825c9c143065d03b65c4810b03a203b408341ad859a08a410e8d310e3503b61028f010b820a7c86c9503012a03149b081ad05b603b25c4cad50b1a2bd498391c6962f020c77f481f8832008a308c529103d121686c8106853b163414e8610853f020c5c486d10d8a2c5c14f84850a4e163410285c5247a142c4d2870d188618647ce8b109713149c56a91c6962f149c58b9517020d2c5e14f84851e1e1b4436286830a4e16341028a1f247a09242858be50c32184c05c80c5125f23ac199429f8a4e0a7c8e38485040a24bc08390d92a0642cc9a68910925f0a7c29391c70da21b14621870b15a615141f8429f853e041a322c0e5162d179e38886448b0f161c2f341bd855624bc15341b9837a10640dc486182f60fec5f789388ef3149c02a85c6841f09140b184bd096e0ac4636844319090306017820f10c21de422180c097031e9403a448f8382123a5bfc1d903aa06ea4e6d11b13992de60e08ad08923237c2484b6d8b6e30f4130448b8e0e39d491943099ea20c22032c02700ca237c917848a96bf0f1c0b1837114252d460d986ec967b420c4c388f08d3312ac7bb42d3882e05f214accdd052a37da0b8c69905a605c259acad500a917d638187090bea3faa06fc0df08b9274607289d0965b1cc47e04b019a1e11c46f6436b86d630045ce836317e10dae358917906d60dc45f34afd80322ac43ab46878e561a1c32c8657223216dc56943b381320eca218c43107d1022e045914895d7026416183870f492b6621a82c3086d2b0620985fc957b4a8420f4aaf82860ce2544c72915112a9e0a18258951b3c3c19c4a8983f60ea2054c0a927dd0d5683d835480d703545cb806b172524a64948f548c8b17342d186448deb1c143808f690de9251638082ff1289142639783290a11120622684b109023e5234dc69b1f0d24860a581e1097227c409790108bef15dc04f8a8902fa0f9c2ae85f70bea148400c85bb0826102420b8261290a24845a74a89813e01544ef4a878ae60ce2534c61f0911297652c8c5e901f203c061830c8063013c07a80309493149ca12932d1aba4592223d483088d1d4e32e801a80571d4c0154a3f9ca6519201bc03b006e3322518ca9701aa0c8c5fa4a0592224e52501c6e71e4127e601287230ac615bc43c49c98e0227224d9c025136527de02a82aa93e71714068919693af1a8c95d49a189ee13bc85289a09317482c4eb426ba80a09aa47dc6c9214a23ea34ec6e50a9e1a7c34e898a93af41740dd483794561f765c88a211796304c113cc17044e2fa233ad1311eee1a74372446f820a11ba2d4c251000d153e63d86e487674314161870a85af451c41b85a880d72a044eb8b9905ae111421f8a07171e039c035854f07662c9486b8b8c80d7039c32681ed0e323a4c3ee867500d60f3c42a90c3277e2074568921b17290b5e4eb8b990cd60b5c0828445087e281c8238b8e93af027c50384d908822e3c2ec8b9715021c644eb90630bb22e5c38c8a8113ae548c5ce864d03da4bfc8cf8b9093af027c503854d0aee46f4592473b8e663e92247c341077a2b42245c48f09161c0438284ab1e490d561aa873a8c77096403a45ab8e4a148c36285ab0bea310c31d49d593aa275a4f8c16f1f01207e6da8d0719aa36ac6cc881f1b752786313868c826f18240888136873f0c7c1cf49df800e01d24ebc3d328b2527421d48238c9a1a5422691051002208a4eac3d30e061c2451849d385de01d2352c3fb083a30c457783cb0d49008e5f2802293a3001c08549b7967a0fca011c007020d0046008802302811b2e99583090c32142a2c9c5930d9526ce4b98c9c933f313c57a474f8e9e13a2237cdab1b6a36ec2379050930f1c0c54649799892)))) (q (q (ReplayFast.packedGroup 6 0x1c7c8fa80e5204a2b1c5ba902924362dca089cb7514f207ac04f8b770e3e1ac438a843f0afe2daa05ac02d00ee2c5c59c40779722027c0e3802d022610ac275807717b2242c55c831f1d8e1f143ca8c7f0b460dc40728083109239fc2f283d507ae0fd42428b0f1df6029405a89910532096c167448595720c7c76387cb0f8231fc81e848518ed01de27581c7005a2e44089842b00ee1c7c2c187cb103a15f42d2857f119e2f6a2d2c1c7022615f45c884eb0b061f2c40e843f119e31aa2bec1130b4a174c072857c8ba710fc5ea45a589d6044c0418b91005a071c07385a524de2b6a2d2c583085601dc38f857e8b071c7c1cf8f0d157515fe3e5881d09b603948129029016115f621f9025160d13ae01684eb0afa020c44d89731702071c2158bcb013e1794485457d89d6071c44d802d0856027c5e5890b109239fc2f283d507fa31141e589e28acb020c52f44eb838e0e5c01680830e35139e039810a8857020c1cb94110e35044e04f8c1681b3020c273407783e607ac55c402d838e226c5e59017005a036403b81130492278a089c07701b20884295811309d6244428588b92149044e295807701b2087411083970226400c45c83328227186430a84ff00ee036410e8397013e1c0c2f29273066602ec056924d1b122e4206cc07701060e5ca8785df04a6148c34190cf2686252203bcdb30622083410e842a805b008c44d81c71796405c04194ed027e01dc98e809f005a242c0a19445145639fc61c845d08160d146848da91b9a36f46e18ca302260362016c077263a050c2b2821d0afa28ac73f80ed081608346cc8dbb1a0e32846d58111005915f604f890a8acb050c215420d8aca2a5a0fac4d5241101de1b080770afa07d203bc397286615fc1b080e900ee07d65c88371183501de0fa80e5041a434493193a700ed15fe5ab8ae48afb0394a8782c701da1b9a2acc5591889159618a8bde88570394a87842b058d071e0e38bca880f020c04f8e170e52050c593904712f10b867298e0e838f2fd40fd80831dc902ae1f385251d7e1a0c1f080ab038e101c1708cd719e61b841a18677128e1082170c1070d06189c2a683112452282c50a867310a2284440c8d14838f062420986df027e0ef2055c1c70b8a1b7c14880aa838f101c87a80ab85c21494055856507ce041c00c88e90d06433c1f08ad109aa434408380190cee42945348e752452282c50a8a0d141e071c504440787ce02ac083801904921a0c29290cf079a0aac1c290a511da1b844c7892e85c30f9c08386830a4a0f8475f84070dbe1b8433b842108fe0b844f9922913d90b8608382e088ff0a0c6798343128d101e20385c5020e48a41488a10880f041c1558cd705c348a450840ab8d06149486783e107ce0b8405586e1080e1b1c3698edf0bd242942be85db055649749b4922908fd0b862dd8a1e81571a0c29283e7084215fc36a80ab0cee15f404f82e10bb6251c1209229140d15fe34189870afb02ac3928b268a97420c2a58b9c88db2ad4210431d94da0c744ed42118e4e49fca84402f994236ec017851d0c0e08446d8877f1d9220ec39e4465974611b468b84651a591546a6090c48a6704dc121453196d62ddc22189fc8a5f24dc12c451b827e3422279c6fd0a1502c605890fb09e6477c63c44fb916e007443642279796089c510436595ee2b441b2894289d7244480140f3a2c603cc85e44759fbe001a224cedf0d9209ba16dc00d05b510ae0418f9c87db015415242db803a29da007c00f05b623721e4cb91172e12fc2588ad11cee2e521daca4d1902111463e43b1825612aca1a401f803e28ca1c3c5210cfe19e42b19569134a3ca21a1c84913962b62183c02300a90b5e04192368567020c1f1817c84ef2a8c1b98a64847b00d428c82d681c7075c18340e185ba299a016c475005a03646dc4073813e01cc14193eb0736039407f80e701c20e1c1598277013e039407380ff05064fac1cd80e1070e01cc159824903b61f3c071941505da08d427f8205018a249408790af1be632b475e8d9e81c7039414193eb073603843e7827901c608f213bc4ff04ee093a159c4ef09ee15ec42d807484ef2bac8578142847b031413b4073847a038407280ff01c60a0c9f583b1073615f44e5827904b6039c04f80f500e632cc6588ca9052617c41da8ca3068a0f2464f825319322cec5b7853324ce41d42158827105a20ac3d184eb0fe620d4307860b089216943898868847b14642898dfa80e70a0c9f5839b09ee03fc07280e103aa07641a18073047a01440278de11aaa27441e48259127e247472d9534847b0acc1a1407381fe0a4c0178283073613dc07280e103aa076407a85f1047a01cc1f695351b7e35244e88b6504b10fb61418d4f07930e6c27b80e501c20e1c07381d503b2027c4e887cf04b22a9c49f83c88687038407280ff01c60a0c9f583b1073613dc1c3827901ce075404f8dfb052637241a2834300a2013c6ef8d5307be27443e78ea111622a9c1e4c4fb0daa45421d8c2350a624f8a1a1c0f51d750ace07a93dc850b42141f6423783ee0cba119c235160a50320f0c02f04721dea0d6c28504662ada0b6c1ad0f0e08da0aec2c113ed04d6088813081b714fc2a840d982ba46b2046c433084101364a2861901b24e748da86d30d8e1c2c4398ede805b1454304802d0a36) (ReplayFast.packedGroup 6 0x159400c8035023e054c077920682a700d426a8485084a00d478883332856121481385571d3243d4035411f91662722077c9f90ade158c33e81b51ee900d601a80ef0aca27cc02484130b76105c2048153023e028437491db18d1054e02489f30aca409c08f813d0682295a08fc1a9217903be01a8529082601244f9856500323c4481385bb0b62105c2048e5d07021b6436680991266198c0778aef120e159c08f8e0d199a298201ac56502f900be0178035026f27cc2b290270b762c62088c4451731026604c91ce805f00bc01ec9f313bd00be4f9802f1e22044438487030e0e04dc1c081b1035206d40d0815303b605c416181db0e120cbc19c830f023a470c74d86050cd6338c35891b116e222f401e862c82e30b143c74153805e06a401a85651d0246c40be41378222135409e4111806a27cc017856500323c4419783390cba1c8c71b8d272ae21a8c1a381110b6a10ac72e8b850b09044678883390e4600bc1978e370d460d1c01a865d1a4e27cc08881d3034e0c3c1a085850452350a088c0350b823c4419c8723005e0cbc71b86a3068e00d432e95711a4e27cc2b280190faa0444598830f0b0a076c0a98045017a11a2088c22905a61612045c56500323c0201ac9f3005e3c44242803508a206a40da9209011633cc19783391c6e1c8c2a883010bf1022e0178451036a2ab44f9856500323c445c68a07164a2e442d280d51ff2481a01ac451005e12144f98f110d6206241c08111026e1c8c13a8dbb1b72335401a851d047a35dc55a8daf01163a1a09bc111005e06d455689f30aca006478886e5026e09d44b9801a826f27cc01781b502221b9435090270cea0f246da4111805e06d455684851e2225dc27487230d1500be4f989df005e06e42b2813702221b8c52c85f702fa10244af9418826f00bc788833913e6124c0dc8565204e04dc0ea81af035629640bd85f702fa0f84204817082f71c8c90486e50bf233ca09bc02f1e220ce40dc867d026e1c8c4f984930aca00640bd89730dca1c2c0db85c282f700bc0dc8565204e1b8c2fb82d314b205f40dd83e1081207640b8c437048904de78883390e4606e42b281d703a6044437186cd037626b40be4111805e3c4419c87230aca00644b985d0805f3c4401787231715043615f89b0805f043401781b9070227cc2b280191e22409c088817109aa04dc4188e7902f617943ab417ba39e007400a858d0d9a349c71b951b1cca488466784e90c2104de26a810d000e323c088802f05da124c4cb8137093905c6088810d005e001c0dc849319e61b8c4ab8ce305da323c09bc1b907020d8478890270d6206245a08b49167e43543e187b702f605c43ac84730fc90446086802f05da124c0dc838113e6062462c81110f5633cc67189570dc6001c647892d08e61d6443182fb048504460178c5902220c0c22b411193e606e41c08493005e043462c81110aca1ac40c486db1a4e1c2c43c906f052a265c24e869f04fe11cc12e8c8f0a65044618292210e1621e400e90a0821b00bc24981b9070215947889027035606dc0d18137021a044472987090e0e4fcc3fa8456822315940dc802f003204447808d268223409c2b281b9036e27cc1c0811106c21b942fd86a1077e20dca0c411180321194a02841724121b942fd946b11ce24cc20583cb0851043601790271e2206e41c081b705da0d84358818916822d2459f90d50f861edc0bd817114b2044468b8d13067e2114425810d0f063a0c76041118222071446c8dfc838b00e43ac41719b4e34146d0851d08e625f43ad877f02e21d020bdc381167e0d841688e9b1d9e39dc5a3413798b204dc90486e50bf61a4c1df82c916822cfc5a581c5166d04de62c8019026e39bc09d402f8372159481382130e0e00bc0d581a305c2316409bcb4913ea11042228b430bb22d2a017c9f303ea06e437182130e0e124c1c08f110d620624143802f10d6383c3d58c8f002e338ca09895705c6143c2398137137d00be24981b9070227cc78890270d62316401781bb02f64a1c303402f846e001c189802f1b7611cc6834287a46a06246888df919ba1fac1438de91b0a3a6c3da87ab046e1d3c6da41f583ea084e24981b9070227cc2b28f11204e18042a385d30d9e1a8434f821318b217e4164860796822d2459f8b471ffe2cda2fcc7051dde0ecc1664213892606e41c089f31e22084c679898b046e0c4c4bb421393e606e41c08565204e06ac0d1920b04263b0a2e9d0270aca27cc0dc83810c02151c2e8c4d50dc9151e3668d2712aa04842a38231114a397a249c9f30aca3c445c68a07164a124c06a8b910b4b409c5cb87a7096211045ca9031171d124e4f98565140e135459286b10cd6001c5408071192632d46578473092644cc4094583895e0ae20dcc4510aca409c44885bb03721fc4499457f8aca0b4a2bec039026d13ae03a85790c7512160d88b50889310242fc442d8dfe1c94926442b8bee0d8c5aa43d78e5619ecab486830a4e027c00c863711fa10b21b1c09f05a50be629386d10b6222ea167c3171b6509be17c874883d709bc36a844880a325dc79e8db91942174428c83e1156601446d641c7999e1fd2089c579170102d6209817c80ef2b54016c02d038e2e4403b8b39016a044c5bd81eb06de0d8c5638f5716b507ae04f8b7714f207ac80587cb103a)) (q (ReplayFast.packedGroup 6 0x434430c8ad30b4e088409c833304a1023636a86c90e15014602894e3011a27cc2b2902716310236046811f012a43d208fc0bd19e502369f5811f011a1354028823513e600bc2b280191e22062413f8ab509ee13bc27f869f214a19c497b88f10e460fe4a3d8b3d04b2094432d94731cce116409190f50346056408781571a0e36e46da8db108ce055460b4157846a55246f38d0f1be237b423381558b421d6a091c25903a2074c1d88cee823f135402889f3005e3c4486890870702275c65c80b3012a1c8c852827d037230ac79d8ce881df118c6f6408d811a2df40d890f4811b27cc26a9027146e155c0a9408b84b2094c6ae896c80a30234028808b13e61594813857721ea284a046c9f309aa4af44c3808d017a03bc9f5408d80a2022c4f98565204e15dc509405189aa00bc2b280190116148c49586190c2e261c02881b103460714023840b07c21a1421b4051930e17944f9802f0aca0064045852312561864868936912d208d4788902719e60064291892b0c2e17640828e1f011a264c1f3812300a1022e045811f02aa13544c3808d884a46c404690e082ab047c2b28019005e022c4b485e513e63c44813815502ae43449b48cf3020a160c01785650032185c495852b0849055e26692bd1d35055601785650032022c0aa8619125614ac08f85dd0bca27cc11a815725ea22420abccf323150556017811f0aca006404589690bca27cc788902721a24da467981051b66048e1998e9900d5047e045802f023e13c429581af024606c40e24123835e06ac0d181b70aca006401789690bca3c4494f83b72562048c62892f702ae055404b83331065071673b856513e617943a190870bb206bc1b081b713261f7208fc565003200bc4f985e50e86421c2f089690bb23c4449586170c3239dc0d78361036e06c40d181ab0fba264c0238685017a0edc179811f0b52095a0d7c565003200bc4f985e50e8625a47889027130e362425781050571022e04587030e1227cc788868f035e17f40e2808b04b200fc12887030e1215947889273210e38246c48f3b03564b8c05e84fb11b9071604589f31e22094426a92bd0f5633cc0d7c7030e121a3c5d7408b89aa4af404589f30aca409c21085fd156a05ee6798a1282a70f246f640ef8e061c241d987ab248d022e26a89f30e0e1c2411a802f0aca00647888987257a06c40d5808b0bbe262c6b283330a5e087401f8c5d05be23ac2958e9b13264fac4c1408b930e06ac0d1856501de094c04586c281df17f49a88987035615944f987430346091c7e4956703b615944c381a303563f2401f8019017a237c9cf8c510916023a045c25313ce4e1c4a840799d2a2c9a017d42b09aa00ba020d08723b61e5a01ac58519ad00be04585bb008200d4017807921c615d41f38eb880f301042b281531e22022c03c940501de3a6c73b8b91182650cc11340ef80824fb40178235031209aa045c04102a600d401785650032409c3768aad035e0e0404580ef1d363a84185806b246a44e49f540ef955a00bc020856502a6006490486ed02f60e041b08e7708ca1f72045c56502a63c4400c802f0dda0e0401a81af008208d40458e9b22c20b8c232824f04a2007413c83e71e761a9a045c041006a15947888019005e06bc35881891e7636d46dd8d071b321474239857c80f3421c1c090d9038101060208079090a15940a98213204e10841ff8a12808301e437681a9034212142b28019005e00d40d79209155a054c7889027047a0104419808b001a007451e408b805e00d40a980790dda2ab411e8381090a159400c81af24123c4411a8279011621e4024846e80830104077808b1e760712077c04100320074558408b8ace237203cc56502a600d4017801903ea08a441880ef0db206840d486cd00f2094412c8e971ca63da4020808b2ad2170433184f2847b06a40d0825c80f3148407781a90342054c114883103ea00d40178565003201e438490310cc608f412ecac9245620ca11ec23d0aae01242b38e0c847b06c420e88cb0866438467783ea80f303bc693802f0af206a40d08153006a159400c8f111e0220cc1f3807881df084c01a802f0aca03ba114c2130aca1a8c1c086e9014107d62b281f5042700bc3928577269646aa0a9c1530bca176c2b281f5a04e24ca0a9c9f309aa00bc0fa8153042624d475a421393e607d42dd815283eb135401a802f173608745568903070235020d7c7230d39054e26a8035005e054c0d787230af2153a0e2c42521c6155c4bb848900d506be7888f3b006a36ca0a9c0351e22054c0b8cf3b1b65054e0a98d270aca006412f4153806a135401785650dda03be48180a10af2006a03ccd79059d00d626a80ef02e20e041c481af02a601e401a802f1e2248240dc81bb03b211b416541b983aa4b3c16640ef8aca03bc0b88389035e054c01a902709aa296421083ff1c3d06be0b880ef0aca0e2401a86e307020d84813817d08124bdc4998c3928fe296441b40ef8b7603bc0b8802f0aca00649a5817b8db62284790417182a600d4448415382e206dc0a980350aca409c56f41718afe11420a9c5bb0e4a00bc2b2801902a622842af91ba82a71c9450192b70bf5047e05e858080f3054c08f856500f1054e2bc802e823f00bc2b28019023e15bc2b1867d09aa3dd208fd20701df13545564035805e) (q (ReplayFast.packedGroup 6 0x8f611385fd062208f43959005044e0c4c32e8e31133a149c32e899d013e006445780091c2a1864584423d8622401427442298bfa089e2b98311200a15dc274421382964b6a104cf931e7107d62d18208838f17042d88558838b03b480141b9992a3d9465e41af9a4e02820d5cfc30a461c942d5887c8303050c127417ba6ce29c20b9cb011ba1055e475832e82ab42ac13f4145892a418c19b4125813e006451e41018802129207fc0952199037e31c8637122238da061d2b91375027604b8f0f013a148c31c80fe813b025c04e80df0c321a8c8f2864505d200748368d89236e0a9406140ff810602ca06fc0df013a025c30c86eb010651a43ae40b39cb624f204ec09d03a2025c30c82070da21b14076812506ba0bfc48a8359124e008c08083f0813b025c04f8619040e051404e86d10d8a03b4059882917120bfc52983590e1614e40aa81dd004603fc1f8415581da076419d81570215027630c8097013a101419d82fd0d4607741a8815502af250400341558216027604e80cb013a025c160409d83b2025c0aa8f55236e0274061415583b618640a2829f0ce2433a04ec619012e0a0c6c4809d073619c4320409d813a10120a2c64501ca261206fc723219d030e01786f31a1d02ce103892b01ce0d5204bc6e10dbe030c0d58619012e42bc06183f2812f030c0ab86e10daa1b7c3648619012e037ca3d808d1aba398c8a682e71d92196c32c834506f6005c1f98083008202cc0a280bb1456478a0a2d47b1cbe1d1c0b940df82ae030c04b83f30c324ad437086df0daa18e410386c902ae030c04b89811222037c0a2953f02f6020c4ee8041229a06040aa40978c32025c341800709d5030e0ab86190dc21b5436f86c90a56030c320802f035e49b41738ec92a16005c041852b0c32081c2758d5d0d0618341f841af827e020c7f4809f0c3206bc03a8edf05f64f8c53e89cf1bdd06be320865d0656025c46841578dc21b7c30c820706fe0ba4172957b003a06bc29580c30c82032c0ab41af8dc21b7c21280cb008106ae04180410849037e0948e9b01be150422f417b8c320d143f1801d13fd05560aa842282e7264c0b940c380821b8430c82070a56030c17482e52af60074320815782ae10820acc3fd05ed030e06186190a56081c47e86d50bfd030e1bf83450a5601043648207018602344768ebf0b320ff40bd40c38c324ad437080c30252051400e852b0082081c49592330dc21082061c6190a56010437086d5040e108406188fd07321122061c0410c323afc1bf83450a56081c061892b02f5030e370861905ce14ac36a86c9040e51ec4d08e64812f15e485740418c3200bc020837f0e960b9c36a86c9040e025c06186391629030e04b861925f6190204bc02f00820dfc3a580dd0dc2081c72880c302b2148c0d590232572264c0d7809718b22d1204bc09704a506be06186e1005e01041bf874b068a06ac51581590a4613b430c82e701ba081c17d822f012e09620d5c1590c72030c017804106fe1d2c30c82e701ba0d1437086d5040e06ac17d830511f62d3403a8097812e106a0d5c6390a460dfc3a58e510c320b9c1bd83450dc21b5462c81ab011a0d2433382511eba264c29841ab8a461d2c3848c49107a0b1c01f81db04a653520acc0c30c3200bc020837f0e960b9c06e86e10daa1b2410386410cba51ec4b489110836025c2c983f2829f0cac12740c3805e01041bf874b0c32081c295840b1d7e011c51a8932808300bc30c82e90e960e1414d82e5029e005c95a8207008214ac2058ebf0186023449580510402559a020c02f0c320ba43a5838505060074370957b05ca3a6c8db86d50d92081c20d881b02ae01040468915060a19940ac899309fa503427486f8808300bc30c82e90e960a0c14d83850dc2106cabd801d040e0b940ab814f002e3a6c8db8709246610bc4958a2b0a46010411a899327422a2c5178dd70a1a373a0acd0af04a1055e36a86c928f625a413941558c32081c21292330a5624aa09bc09f003223f2028c2ad11362442006c00d244d00be788805113e6001c03a8339005e04dc35181551ab904de788805113e6001c03a83390e4600f409b8565005e006431c867b065e409c0aa870b11e21b1c0ab8c3907ba2bec4738d8902a5055e03a86830032243c3ab83f112463d4462c4155826e00f499a413780a2159478889f3000e01d419c802f0d0600f400c890f0c6e18e433d832f204e0e04046896912224da4633875707e21d9c62c4041867218cc60c403d805e1b7c36286d10dba01444f9856500323c4409b81c11cc200f419783391c6e38c46b289a522c601049f991b7221900f6028803c826f01444f980070afe01d2091c6c50da216ac477411f8bc61e42066c1c70f1d01664c983171b6a53746d78c4d1b61014602c813700a102ee128825900b64dea02cc02f00a2149c36f86dd0aca006405d81c11cc20d042c680cd0c32398c08e8ad300b235f48d8854302fa0c32066c0510b1a27cc86891db04fd02ee05d802f00a2159400c84171e0202f4066817d12d61e143bb40bb823e00bc02880bb0aca00647889027082e048c0aa89691265055636f898902fa1dd2091c5b10a4e1b14368801918861c2c3d0877704be14ec0be8250823f16ec02840bb805e014429386c50da227cc2b280191e224364a81858d0176) (ReplayFast.packedGroup 6 0x1e3a183c3110e9d06b64ed81ad155100b6357802c860b064ca1789ee81d31ccc0744303a0d60dcc84d87bc8603139c08342ff812a4e1217ec70500f22722179c38d05d700bc1c540e98bb203a474742e98826019a084cbfd02122a7a173c8590379022e045808c85c716442ca87a485c3459405042df87960fa20e4c55d03910b4673a8a731329097e391825f0e150b2e20e841f0542135a164c4ed09f2196446842c7896a0e546e2403980723312162d3e315f90b0e2ed85d925e50b0633889a48573284c4af8c591c090ad64998343163d0ace38193ae845f13e4278822f20290a2e94b94010875063609684af031a2de2135c2f7086e185c30c87ec8477230c097805284171a341f389d283cb186404b86428387012485341a9805e04fa0c2c02f03c905d6295867682a71b741c3916480fb170400c807d02a605d417b4153909201f436f86dd0c2e18640ba808705a616140a94175881205f203ec6df29021b7c2d881750c6e01f20bac5c10b620064495850b038603ca03ec055005e0d0c2e086191e6601f421b81db113e1bbc1b489c080fb01541a186d10dba170420484111e66185c017817d00aa05d41d4827f13d6371c6d4807d146105d6017861902fa01540e9889f02ea09fc79d828a82eb05f4a40411b8a86161a079c6c5030903364f28a2d143651b444c4067856a05f402490a7056a00640be804900ce046c2948055284a458c09f8175226e102446991db03260bdc8e382b900b6082c0d4924d01e60e8c31080cd129e2902105c34108c237b208dc2b502fa012402a840900ce17dc1f890a72a3a00644a78b6d115e44dc8ed86250c7e54043cb808e80cf0ad40be805b05660ae402a85290812019c0c9942502364b545a7411b856a05f420480190a52015403391c700920ae447981930e9a3ddc246870107b64cb41f082b32a6e08ec1294067856a05f41f080490a5216b4a8e806722c626ac22a814080cf16b415a817d07c20acc15c8055009214a4204826b04a6019c1608f510416523c73f88ab03aa2d94216811b027d0b0600c82530a92142ca8e91db0f6109ae15a817d00b60acc15c80490a52102400c826b09061d345a7426b856a05f41f088af00b60acc15c840904d6410c5a742b985a60ad68f68022854317042d886e3004a1b5c2dd881f0dba1e4c050429b8af21d4a14ac71d09b621042f940858b96173403b8085170e2f4c7c78bd6850f230c509836f078d09fe09f86f3020a341a133c63f28da345a0c7cda9031e36d2130c3e700e906860d081a903b9049e093930e84bb1dc440842578ca60ce202dd03f00b60a1c12b84dd0e4e097212bc287016a016e13f805b1e820a1ca29948503a6175c2ea8707165a515439880190b6e098420983f323c6001c45f861b0175016e75f8287207e09fc02d868d1e7e099a02dc28700aa09fc02d825700b609fc2d4405b9d7e0a1c02a827f0c76016c14a819305361cb4865429b850e1de42c580550a4e4cb413f84dd09c63ca420981d522ca2c6c1f442958a4e0a1c00c827f2a3a514c7a08731165a55a447e938903a6186444f42898e4e1b7426e427f84fe0a1e40f904084ff0a1c13f841302fa01542bc89de850f3afc2fb8055054109fe75f903f1dfa503c02a85f703260e547e180a084fb148412c423ba6b6080c083830702fa064c8e394251e52104c20484290476196c5918fbd03aa13841228a1302c6290c3158ce284d7097402a817d0826105c2fb85e904d6316466e8df51aa2144c933882f0f0623dc43883951b8d09e6438925e84d73164140425d82fa104c887940f00aa09743d4817c84cf015412ed165072a028211ecd03051234ea118ce471c9214541334227909228ea100c201030d08962bb82250e66540425042258bee3ada0c2c6d10e1503a62fb8600805708d400393df046a1cbc07481850742089401585db0c0228fc11387a480573bf411a872f01d206141d0802b044a001c773893280570894738802b15050896112802f06a5089e0ec81d70e0e15441654185846a277a099c67b011a18dc31c891081d308d40c28c591ce203a439783ab03f63c5c099849528022a0c49941338e5e08d40c28c591ce20eac0fd81d51e2e10ec099418581d2343439783ab03f6075473580250cfa1a0c0c285f72ad2089c05b4185846a001c0c2946501ba335c5038a8100e232b20c2c235000e14040c28d890d76335a0c2c9b3118103a60748235000e06149ef42278a4202d44dc41859a1a19f439783ab03a2519400a8017030a4f5c17586aa81d31cbc1d581d1046a3164074822d045613dc00a801704fa0612074c23518b21cbc1d581fb03a23c5c0748227047a08c400b818527ae04ca11ec22718b21cbc1d581fb1e2e150c099c1331265089e11a8e2080570eec1bd802b145608961168ec3069e0482015c59720ba0d34170400581f6146447b8ab30f0200140154009847a3d3c0048311200a089c017825d044a09aa13acea107be1514184426b871a0dac6e691671b910896135823d0622089c2fe88af04a2089410a8009200a027c8a0951d20b22a3c06b817920c216b43f3826105ba49741af836104b6272c15a88ab0f321f0c86a827388822fca135c0090622401479d41ad888206b212ec009045300bc31f40098622027c00c8229001213fc5024009813e006418882270011))))) (q (q (q (ReplayFast.packedGroup 6 0x1d44470413d827a0e142de8917121d04f6194813d0bee1a0c171855b15ae055209ec85d0d0e18e433d867107ae04dc39d869104f502665a5872b03ee219c09e83790282055c41880990696495c9488fc082af2d2c4338b251696050421582d88283222c5a5413da0f22d2a08fc1490edd044e0f188cf1dd6059a072c16f060503862fb808f054a547c15580e5013e00642bb8339066a1ccc1d587df03a24e540a0878c81b3023c2de8cd30a9a027c00c811f0556105406c408f8bee03842a9808f0bee15dc2ae80e101ca17a41f383e1022608b417d8df11b8a376c66d92291b3e113c3be8de31396360a089c09f27be055a047c11301ca15dc04f80dd205e04f41f0840b05fe023a09ec577000e15dc072809f0226037481785730ad215742fb83eb066a0ce43998e8f0c8e32241ef4113a0f203b62bb8a8681cb03942bb9501067103962fb8a7e81c315dc1418cd71b1203848f3950114fe0ce2070c5d51b1215dc2ff873305c60ce206cc09f0032031408f8725005e036404f80190aee1a0c0628627095e26342ff8eb71d1e06ac42c861901c207e407283ab05660cd40e980dd045d039606a8311077245dc157827317f5038678b833881b3031416a86830e4a2c9caa680d90556335c04f85d9140e2e3c267922281b3553404f8019023d03160428def016f1a0c01685f700aa459420b80aa810b00b40be407781062aba02cc08300e900b6016808326b900b60168059228a00b4041809f028601dc56a899e80ef0b5c02c802d013e020c0a186d90d9a23bc33e87a5247a1b8c6278a4507d601dc017824b25923b749a18b9307160c3c45680e080ef0ab40728077204a539202cc025005a0214341863f00b202747878333005a020c2d8810301e102160168083013e050c627808515aa2bd2042c5c5005a020c0a18059013e313c01280b726c2008a02cca8d005b2b54062881f11ae00b4011841100b204f41788085005e105c54480ed013e04fc1b483570d5e242a042cad50046104401680c5103e016409e82f11512235c2a6859b019204fc68481c50109016604f8023082203140168a89004a207c07686d1005e1b1491e8079027e105c7b68927134a036405c870d0c2e1864799878523320162016c023018a044c1bd881f11ae0e045358ad50dbe07741b0854d010603b404f859b0822105c81090b3243a4ae4357802d182e056c5fa4113818a2b541758e17018b2b542908083013e17d4a1281132996077c0629057072503160ef8ad50bea027c0418521284a044ca6581c50a0603b48598107019203141ca81fb21ae3cdc41941df95aa027c041852103be42cc4d141df95aa17d404f80830a42509408994cb046a020ca52810706d6105c8474085871e027c5669217010a4ef20eed1f100450726481881f1391007e00f8d3e83670de4a5141a7810e162c02a80eb034d021e02a80eb086a177404381a795ea0fa2043c4350bba069c075817d00aa021a0d8ca6301a9021e017843703aa1b8c04381d91fda076c165906712b503ae02a80190a5210245778e7f086e10d41a182f703b2075407587090e061c1c1e681b10812023c4a7896307e106c6589843703aa07641a186fd28ee023a0d3c055034e14a43ff41a78bc2015400c817d034e142c49382de834f13c40c982a11371067e4b7868e833327c437b821282cf130413280a70331055e0ae81de82830b7431481c8821b020c01180cb0c7503c61248571202902f654e8a6509822a8a008c231002206c43184011834e01140a08231017a19f402281a701e20b0c5dd81b1270e15848b1832f0022252c0868a2b13a20b4c1a38d89142502f60788231008a429c0d88025034e02f432c8141270e059c2a4815682cf001c1f8414183b642f205ec231036200940228141017a44dca854141834e067c0788007046219ac0a081671a9e32b435f8dee8283050411892e5034e067c078800705a2077494582cc8283069c07880070462011401794c50d0619ec89b90bd22c60cbc0a8801112960afc3b383f081e308c40d981a7008a44dc85e91db0282551c078802f298a1a0c11382d306a20fa43f791e286a3011485381b10a5637140688cc106d50b4677983f0844f06c4012819f034e11d4072893e81e3476c0d8802501e211d40a140f185862eec3b98231008a44dc0d881a7217a0b0c8538bbb0366067c45e8417090a089c2bc893301e2238c97283c2844f09341f18dc51b4a0d6c1b58933044e0fb2118c045226e0b0c02290a7177606c401281b3033e069c16890bd23b60ce41998351005e08c425390b711d608741fd895086a3476c0d8802508ea08a40a142d1836206cc0cf82d1222e0d42168c1b1008a00940d982d10dfe39aa1a8cbbb008a429c16181b1034e42f40d9819f005e08c631f81bf1266034416980f1110608c2161c2c30aee0d8c2fe42c3834e011485e8141058606c41a991ef034e06c41a8435388560d4683b8338869f10ac2fe40bd817a237a1a6d09100e90d268778aa510bd0d1e15281b1054d087e5fe836717d9009e013821f12e90d1609f89af1a122874503836f13c90c262c48308867f552c09f418d814a0632160c20505810a6e195829a824b1764092433b8cbe1ec219bc09723f1003e00e800e862f1c7c1cf42c3813e0b0a186c4cb10c10a8e151848e8617526c25643098fea) (ReplayFast.packedGroup 6 0x28e006947900bd01962df800c80ab00342df8013058e16ec006403591da03ca006c085005a015420485290032016c02f800d08260f3401a8193284a29241748e8508ca09140d38e7f003e1fb45b290e4806b0214016805508260b4c02d802f027e034a006c131010a00b420485290032016c006817d048a104c1e6846500ce05442d8861e801b00b416981311d32003404280550a52006402d863f0826429401788ed027e4cc41998035142500360988085005a015420485290032016caa388092a160f641e981d703a6076c1228413079a105c032800d0c06028c23282c1238d04c6042802d00aa1024294805b00be155c0c2832d0262292430b802f0dbe05e2098c085005a104c02d840902fa04c41224185810a00b4204805b02ea05f44994131810a29640c2813082fb0f4c043417980aa00642148053050e230c122812f1a11051672c8f46826b163414f405f80b600b4042805f07c217dc053c0eb1265017e00980a7010a105c20981350b760ba45bf840900be00b402a81c1115e48d42d6852900320ce43958b9f12f6175c0a28797071a05e4717835e828b0214294802d003200540bb94c11296258480a8236826b029c02f802d00aa02142948019081200bc2e3942f265a0ba487483cd082e104c08d8757041e31647df892c82372c4c4e640a780be00b402a80850a52006420b83cd0812104c053811b05720d0455587970d2e005400e91d918b20b143ab892b0c3226e208dc02d00aa029c0428413082e16ec17485ad00be102408d80b1204209ec151411b823602142dd82e9014e104c20b805f054600b402a8aab1259046e04285bb014e104c016805505020a5c6e340a7810a104c05385bb05d2046c140817b1a21046e05385bb00be00b402a80850826105c62c811b160a4fcc496801516424dfc16c411b805a015405385bb20c60e52053c05f005a01540428413014e1d5c461824518b21bd408d8d27285e058c5d384c31259029e0168055010a104c204895f18b212a405387090e063cc409a40a780be00b402a808508120ae420b843903aa076c14e82d880bf029c009802d00aa021400c8fad082e0ba41e68413028a0a8c7f08ea303aa017c21e4145814e3eb4042802d082e102473f841305d205141de81c103f1051605380071f5a02140168055082e102473f841305d2176c5cf88af002618fc1a584ab072a3eb40c481bb03aa3a340a282ed05f605f452c87d882fb323c378892d112e090c15880fb192611cc3ac40a7800e00b402a8085081239fc12287570826105c15c85290de224b40be802f118612fc25c80a714aa100c16c417d9cfe0064a178b2313f6083a0b3c3690d4612d20adc6b104cd055e2f6932682ab03e412e415394320c644ec4141953a0c645f0413d953e0c645f140998ca214dc243404d9c4208ac02f828a80571dcc4de84bf0972309a009c09900260134194832d005a3bf40428b35082600ac3ab84a9026200bc2d88737026b04fc52c4131966a02141748a4914b10266009804d065a0ca42f485bb0b7e00ac04282e90131013602687330b7617dc009802d1dfa18042ec808508260ba4087c63f14b90136009804d0b8a3bf40428417082600bc09f802d01a500d6017802d0dbe433c1de88d5006a30e446140d3805e034c52c8d0f19b637b436f82910319034e6878cdb15e637b2026c0131dfa00b40428b35082e14a4209916505d2471c52c82d91c3d004e01d8b35009a0eb4399872f22ca004a026cb3513be075401d802d0032013406985ad140a18fa069c0b70a4e45942c78b230e5e52f405d404d966a004e4ef801313be08d42ba83e7210100ee0168efd005e0a842dd83a5027e2b7a009c10f01a600b459a813507e602dc2fb8b1d0142004c20e92770261004e087803b009a004a09ac10f005e0a841d2813f02635014009410f821e00bc1d290e3027e3ae2087cb35082e041c209840901a609f477e824f21220964871884d22ca064c8e380a1033a043c7e5870125b20b64035410f820e04fc0588751135e34ca069c27d26aa034c2d984ea81a7043c05b80d28253249ca9f410f8e5e067a069c72f0f250136042804c8077021401d804d827e06d47a6403b966a00ec3718efd081a021402685ad120a28142db90050e66135c1d6943103a20c2a026c03b0dc602b4a18403b810a2cd41508d0d29a25294170400380761d7c09a8d9f028204f401d875f0262043c001846b0f0604b41e0804d03723d6c11f82391b6647ec6b5404d828204f4094803b0ebe04c408780d30f06054c7ad9185050601d446393e30a4601320a9ccbf1eb608fc11c8db3118e35ba0a0c129000d04f63af8003025a4fa2094c783046a3d6a069c471000502de2bb8579005a01548b2802f107e00640a980b7074a034c094813d124e185c4c98a311a0e063c572413d8aee15e4016805522ca1b445934129805a01542bb857903524592069c5770af200b402a91650512105c1f0883f056902de05b8084816b00bc06987030e4a1c9c05f870111ba006405a83c3086a2a44207811d0252264c3b940b58e4a1c9c4994099816a02640bd40b596960264003813d11f202d419482810ae60fcc1f88e71158219ac04f88e11a72325c67e80fb03c2331c215823c827b4d645a540b59dfa04f444e85732a020d3c2fe879726e6001c04f80b50502)) (q (ReplayFast.packedGroup 6 0x4948538274801316b42db809f0032152428585bf22aa176c004854900c648ec19d85048013004c00685ad013e006450280430b7e017c0048db280bf00341f7831d20fd014e0198043013e2c0a019c5bf00a6012402185bf0b5a16dc04f8019001a08d48488251010201742a4805b140a004c285803320fe002404990cd0e963a2c04881251fc2478c0d681451da100ce11a80430066343c2dc805f078a374202fc7db0f064962024c3e90087017c021804880bf16fc029c00d13bd012600690908077012475f803b07c2029a01dc03b01d60f8c59a800d00ea003401d90e301d500ee02f87030e12012475f800d0d1e290c0298db3064600ec1e3405f809216c400c8529006a021c0e180491d7e10244e180a30092104c20b84091d7e14a40ec8b7f1fda4ae402f83e3086a0914461846503ca0ef202fc5b10032003402f84f9188618740e381ae80bf003400c850b15de0914029823b1a0e017c12c83c7063e1d5a02fc1d5001a1ca45508f5f00be4bcc366813905c90126024805b01e5012620b8413166a14a42e3932d0812006400680490d4a012c21a805b07c60f8405880ad13a636cc7228e4919e232fc33680fb12360ed2024c05b082e104c2948b35238e006412281631426230c02484c3017e2c2a079c529166a4cb41e684170826102400c80ad0092284c558811b023a021a024c4090a520a0c20980f3082e4cb4499843916fe0124853808681e70a0c2098529284a4cb420480f3016230c447f40f38a520a0c8e38413082e312a043c05b01462cd4006820b0aae00b4209840902a224cc04383e1027e00bc07941518812028c59a800d0416155c20985bb0bee03ce06a813f11a636cc0df9370814700b405180f307c203ac02d893281e72cd40518409005a0034079805b1266054404340a38b76003407980a30bee15d2051cb35082614a40c994250a061024079802d079a016c499817d1d0a028a079c0f302ee05740564177966a03cc2048e7f015a1b7436f8b11082e0a8a0aec0f3005a3afc49940f3966a00341a680f3008701ec00685f7166a0d340218413115e016c0168019081216ec6b48db3001202c46f640f3801a17dc59a834d2a3a515c0ae823301e618fa0aec00d166a0d341f18043005a3fd47e2805b05e905461f1863a815b2cd405641318156094a087c3130e124d1c2a1830681e30d840b38c9c81c3179469540d392ca3052067c6eb02ce3422062c0050285030659785a3170502fe00686df166a023c31f40b5a1663b9441940ab81060604002824e81471fb451940658e460192047d4f5140a02b2044c09f1e7e1ccc74782f480d72b84532831515b901a64b488f08057177421c401787060c6a002c017001a2df40358683000a15dc77e8338800b148c341800500d215ec29e802a80d328dc002c5230d0626d400b800d07c20f9c04482351be2353c6568ddb000a14640608cdb17320a94565806b0d06148c1f08047082a521426f84dd136a074c0ea86ff0e4e2b3c03487e122a2247a035c0170d06003429180a316fa023c4da806b159627a2035c3e10146005c047800d16fa2e643418175172e01aca49843f171d028e00b8683001a0574a8f8089049229140238415004a003484286150c32184c31f88eb1e320cca044c0170d060384044404b89fe0ff4214402b95960faa00bc6830c7e1a0c05186e10daa07ac0258523066e005c32090a5164e141c30b8ebf049a00340558333071603c488a8103005637b2055c37b01563b9c2f2893281574da420393eb1631028e0258683001a15dc19a833907463bf431f837b0bfe29fc633936927d601aa025c68300960e1431f404b8d06148c19b83330672092402580bf0196033c00c88eb0e021c14384807880971a0c19c824915960ccc2918337002e3cb409f800d27221a0c291863f0156210c025897105b635f447540178d0608a200ad2a3140211140d8400b8016031400b80a315aa0052051c5c513e61c94108889504820b2a00bc5c5001640bc00b8f59252e03144f980cb002a1c947ed8e8f04222254325845b14e6318200ac5c5040614fc05188e913e63df43918c9d1d7e22541bf8200801740bc00a800b1eb24a5c06282030a7e028c47480d3135a032c05a40d38b8a40bc00a8f59037a0a9c2c88e37055218d2062c2030a7e028c474800d049240bc37a8015018a034c7be8723193a1e941bf8885135a0a9a069c0150e4a26b417340c58492092a051c0c50492028c1c2820309e213bc5338338818b0314292828e818b028c1c2856d0ae213a2051c5710a421bb437382ab0552128c065840f12be24ca042c09f003215ac74a406792d20232032cf970d16303412f8aac80bf26641bd800d1ebd01561808b98807315e41968f02801b01540628085082e00e4006802f00ca104c1748b7f02ee0704033805f0aee22bc009833305e649344518cef0165019e0518066818b102404240a388260212033c00d00be01942db809f003215dc395897b065a10aca8e88af0072015401780670382363c3b140398146019400685ad139622ac86c805520c200bc04f805f0aee17a411a951d010a0ba420980d30cd600e43b180c509ca20bc3c18ec081a700bc08740a3810a028c0328529001a176c02a802f00be034c1998881043a07540ed8d411d460ba420b88cd1f41034e006904b00bd) (q (ReplayFast.packedGroup 6 0x3c5144023801e279200fc00f1449006600c800f8aca0094041800f003e050c01180cb005a0e54364809d01720314859813112624f5c045402d801e020c0a180c5013e3b9c8849047074624743d68284804b04fc0078083003e050c01281fb1dce44241938f0f216604c43f09476804b008c065800f0106007c0628143001a015420a80250d0200c472a802c804b003c041801f018a02cc02a800f0046020c00f813121664d0c012814302ea0ccc09582230c7901560078083003e03144f14031896a059c375401f801e007c19c80230196007c02a8031096a3712018c055010642cc007801f0062003402c8669000a26ca02cc00f001a0da4031809d1ec10156007801f07160e543518257065e020c8598023017201549eb833080ab020c9ef8030803f003c011808303f63b9c02a90b307ee00c400f8909082a32940068301229d0156011801f01063b9c0fd803101063f4c4968c59082a1e7200fc03100b2019c9088055001e020c0fd801f001a0c045688bc509722efa033c72901063b9c0fd800f001a1a8444a800518b242cc3c74059810607ec007800d0602008c00f80cb1641015604181fb00b21e2c007808303f6008c006809f0196015400780230196020c0fd800d00ce0c045684067887e003c04181fb001a13041808bbc80b307ec041878b242207ec007800d01060c0400f809f27fe12fc56840318046007c065803103f601a2018c01f013e244c02c80230196003c05c800d0106039c0338b25081e10543c4895f1b124f8485a81170dc246fc9f6803080cf020c9a1802301960164007800d027e0cbc19c817b115a197439180cf00ce1f5a02cc01f14d6016404f800f06222e0c5b487211da61f2c40e828109b5016600f86b105020162034c069084e01da034c1fb001e003404180c880b3008c00f800f001a020c04f8059012a01a40fd8ee715aa272c9bf82f1017d01a601180cb00e6027c5a5800f0622007c01180a500b2096c53586b104f201a42d191ca80e7027c5a5800f0622007c01180a500b2096c53586b104f201a421f80950e2200340498ac516522d7495780730f120fec5b04093801e0c448e440698d622d8c59780c1161a3c2202cc023019601640fd809f169601a421f8077801e0034041934321660c0490f8b2a80d3020c0fd801f001e00341808b2e80b3007c5a480230196003c006831123924fac594401fa06e3bf400f402d813e2b3428d401fa822003c31f807680370fd41e8400f8036016456a8083003e07ec70b927d020e4d542b28259015602d439a87010c7a003c1c9401f805a36cc05b809f0fce042421f85cf1b6600b479d801b00b22b5404190c3071604342b8801f040a080c10380e31261007e00f80690cc202b2034c0830206016429a80e1003e13fc72c889e805b2afc02c401b8aca00b400d80d91b6601a404987010e12072433082fd210a278a049c0b700b2529403487e7013e0424041802502062b54082871d0b5e00b405680af042a2a3c2e68a31027e3e3c53a9217102a34243cc82b715260a346414069805a0164a52802515aa020c32e8579053648ac31c813f012615644788069167a0fcc2c883cd082a24a457f836901463422049c0590106095200dc0d901b652940128db315aa02dc04f806b1e762714aa4801b0c6e10fc0488639097e007c0498bf306de310200fc0e7003d036e02c94a51b6615e479d40d981e619ac06e842701b6016411a80d91b9203ac07840f381e652940b840f3805a037402c80e101ce52940128db315aa020c29a80f30ae215e40828103003e13fc317889f1cb251fc6c440f381b636cc079809f294a395408440f381b6372406e842700b208d43358e5501e303d422384e481bb036c6d9809f01ba00b409f895881d700b472a40dd816e529404f80d90fce042421f85ce81b7529456a84b481472b5405b80a315a103662bc805995aa0162064c09f017f0c046ca40b780462b54041802d03fa042c03994111e7e032413f40b18a2e1fa2056c08312190226395898080bb027c00c80090bc50106056808900821c941d383ad012e074c4ef80090aee096402e9119274902b6a668089815a01060218041070a02242bb89de8113027c00c80090112259c75a4089938e002456b8041074215dc39286cf247a00bc2648187070a002c00485ff26d233cc00393df1649010606c9480801702dc058804100160e1406c94cc808302c42bb8007016201040448005082a15dc27a80c6801702dc05885770082105484b800b01da15dc00380c6816f010c0178577000e15cc04f80410992105406e872500ea0cd419c800914fe3a3c08a89b681634d4c0204089800a0892020c72500123adc01980090e4a027c00c85e30dd63ad40568041008615742b9898d01b64d1c3d98db30112214a056c0050085029e261819a8147027c35b812f27fd024e04f8b9901261adc427831508a5013e2d18c1a806303d402780310a3e45b2049cba5087e2e82048c20d17e9006e0e4801a810f17c4a92406381e212d201dc009005a00ea02fc0091e3e001a02ec009209e15dca1180ba80a7002478f82250495012600c8d6920860372021c0090bf900ce0048f1e803b1b7c01286c50da202dc91e89a5024500262fb85ad0b6e027c00c800d009200cc029823521220944040805d0a92142c0048785003a) (ReplayFast.packedGroup 6 0x66c02f8b4109d20ce47d1403f972e04440334031982a2f8461383af183d009e00c801d193a03146d240198e460214013801d003203143754019804e001433c80190c6e18e40178723012e1b24046923d00a200fc0249347024206a42698030809315e4013403f804e001400c94cd0af201d2018c17b021e341a013c0a1003218e475f80310156009c1f84031803200c401f88e307e100fe0188019035200bc01f8c59252e0fc201fc17b1a1d00c60428019003a1c8c375863901be04cc12c819d0c75009e1ea80f28033006431b8639026e02e475f80f28033007404286370c721c8c01380191aba2774364803107c63afc024805d048e01340794031804e00646ae802f027e1b2400e80850196030447381ff1c5608641498e29229e0692013c723018a01e200cc007010a007431b863911a2420c32e886f1e7200bc3918019007e02ec128923b004e02cc09f837f00c5006600c8ebf005e04fc04286370c722344164886f1e72032c0b980bf003a0f8c0578421006250d423f8b59054e1f2200cc6370c720062042c6370c72021404786e1019600bc09f8d09159a04fc68480db088a133c4b2408f8c7218dc04780b9026e133c079408f8dc21b1c6ae808f0e460e9a047c6c70e461b840478639019e133c01786e1030a1b1c3918e951aba51ec6d989c5088a548caa4408f899e1b1c391870b0cb600bc74a947b095e032c48c808f09921db2047c0cb005e023c22295232715033ea3d870b1b1609c405f40cb9d7e028407340af8cb6534c05f40a18c6e18e4042c137010a0062047c0231f1a027203ec719069100660048018807b00f4a82400d801a2b5a018c4ef006101960048a7e80b700243cd40558026127a022c36d0d7900ee3878822806b0374365403189fe0562016c13101d2039a015c21d029d00a64cd8c02801b003415088b4803b016c009cb35001200ec014890b00260074017817f005600b4a1881b51b8900b60048b35005e064c8c0402b801200bc0c9942f01de35e40b981270b1e032c34c401d801200a4485803b166a00742088419020a03bc6bc81732a82163c022800e803b00240148013166a1f24485800d0056148400e82a1238e29ea00ec03b001210746bc858b003a2c72015c009002603ac0678b3502e2048c3e4803b07d200ac0778d790b1e185c0b3818680570024006859b095e0a8407e87150f8a211c46486c113c202ba014c03b166a00240068031005600a401a8d7902c64f14290802d0326060458e942507a63a12016c00d166a00c40158035001200ec0148d7902c64f140098c17005a046c017806501e900d6004852722ca185c05c85b1006900a60158031002600ec59a8009001a0a84206819322ca39fc0be80291ec650c2015c031002600ec59a8009001a0154150840d22ca060473f8029286215d459a800922ca148457a802b284a525426b81b5014100a659a800922ca00342cd8163182e2f2c9e2802d0b9a1534050838f0051015601d80ef00a901962a68009182e00342cd80cf06de4ef42e68bcb1ef23cac10e82ce805b00b42228c5a80ab00240734031802600ec59a80090b36044c04780ef182e305408d8445005a07cc03286270a4e01f40a8942f00aa04041b8839d0d2a00c2032c009001a0192047cb3500120034150840d032604a421a808f02561a32047c00d166a0a840474113802600240068113054210340c98e7f0252516c21c84591eba07540ed84cb026a06441c883651b89044e004800d022601963468065030204ae1f289d282270024293858f00fa054430b858b00963a1203ec6370d8a059c03e4089986e254c576811317d9018e11082e500c623d404481d903b604ac22c86a91275067e30a8554833b54fc3478e5f04da02fa0cdc009111503a60218009118a15dc0cd80e90671066e00485d90fbe15dc00488c5094105b60d09202815b14ac056868e81130afc47a4049930e05b200cc0190111003e0078048831f003c3ec404b8032012a047c019011d00560078014825300640944061801e01820bec00f02f9054e0078152806b006401a418d801e2cca032c01900c9061e00c8304830b003c1a240278032009a0c0c00f034d05fe0078b5e82f300641354159803205620bbc00f05fd05d600c820882e3003c14340cd801e033203ec00f00f903fe00780fe8267006409941018032040206fc01901bd05b600c854a82cf006417c4163801e0ed20aec00f02d905460078778828b006418641438032124209dc019101d04e600782ae8263003c62f4125801e09a2091c00f078d0476007873e8237003c70f40a1801e0282086c00f1379042e00782b08213006451e410780322a12082c00f0e95040e007832081fb003c0b140f5801e1d52079c00f126503c6007813a81d7003c46140e7801e1dca071c019127103860078a5081bb00646be40db801e26ba06cc00f01f9033e00783b881970064a9040c9803205fa062c01912e5030600c8922817f00644b740b9803224aa05bc00f254502d600792768167003c86640af801e290a056c01911d902ae00c88e88147003c443409f801e288204ec00f143502560078a2c8127003c50e408b801e2862041c00f144501de0078a2680e7003c4ec4069801e27d2033c00f140d018e00c850a80b3003c50b4055801e293a018c00f148d00b60078a38804b)))) (q (q (ReplayFast.packedGroup 6 0x4b401b846b1e0a0f443ed8807000620540f6404f8d2a12c471a86b908d621943e083d0808f0114016800d013e01dc008801f0962004c335840f01a200fc017863f012a168c6a24045805a004c20f80d1002d00b6006809f00ee004400f84b100261c5c335808d1a2a05bc0f38815102e201c3b4802107ea107c052802981b60652010c16f00ee12c403c8b670932020c22583d321e202bc00a933b011500460068077013e01e4009866b07f6004420f841b0996132404a80cd209a4f9c06d815a802301e41fd8b1315de01dc33583c1079a0f2c064814501c6041c43f808d095e112c04a8d1528da20643fc8476801b1c5c3358445002201e400683fb15de2c4c60a8029079a0f2c0648145020e21fc2ab8021186500a60098079182a0fec20f841b014a12bc26584c9011a30cc0f1946d008a2fac82693e70043034c0ad400d8022111403c800d288a2f342e68c270e2e305454e8021005e30cc34a802914b62f843278e9d264100a6008800d25fa01e2010c011088a003454e8079288a2f3406b8c27011a078c0b780d325fa296c08f8be0801b11140088c1f001a30544cd80ae802f001401f400d809211140088c1f184e004c38b866b182a1134006862728da30cc394802f15ae023401684b90d3617242f686891c7d00360088445182a307c613800d005e30cc01d80ae801b00442228c15183e19346138717011a12e400b8c33004200347c1869b101617bc95f400d888a004460f8c27182a1134024801317d6266400680c31c7d00860088445184e307c60a844d0c9a1c5c2f8866f10aa200c88280ae802f193438b826302ae3f72008c029207e008490680171d7e00440238a9b04ee299454c8c9b1545011e4cd8ae7184a039460e4011a07e07bc1cb8021241a005c75f87170cd6306c5188a9718222b94609801114dd008600b8ebf0886303c602802109a213145718c071806326c1b980299dfa0122010c01708863014887804900522a5200bcebf088627546078efd009240fc5718c0302c22a52007d40f095e40fc1cb8ebf0306003c54b8ae51836008460985f1134e03dc027400f830640fc0f784431d7e003c551827714ca2a5454d900b13aa1a543e58a990f8227c2007d03f00aa060c00e872d207e110c007804701ca15342f88ae313aa2b9c22680171c7d015609f8ebf15e2407460d404f8886011c5728c13180622344ea814b1821011e221800f01ca2b8c39689d515ce052c22681e9158615e471e8017a86a4b94344400f95d241ac1b9812f06061f1c3e581cb0ec21dac05380fb278d001e6d9800706263bf403a8153088a0502003cdb3003a001c77e903f1d7e3cec035940f05de15e443d833f0e5a1314a7a80ad012250d40978e2b0be234d2003c007010236cc4e28a5b01aa0bbc2bc872f00323ce40238078800f136403c8db3088a02dc2bc8f392a7e0bbc00c80e100721cbc26c807b0102007408494f5014202b4003800f20320c6c00b8379286a042c01f94ab0239011ea7a80ad1f96003e397805521fe257406c8a2b0175001e00c872f003a0464a7a813f015a05b418d84311579001600e8b7d050602cc02780b5010e003ca188005000e0fca007c0b3010e0a0c02780b50162011c20584150796296431f86810cf6503ca7a819f0e1601e400785e5037e479c4bf4087850602cc02780b5010e236c14189df21c602cc2058047016a14ac0bc93eb02ee40fc03c408785062d4c4ef404f9be202c4027800a800f253c0598283016a001c11a93a1010e03fc81f8abd149601e2043cdf127a642d404381168167007487a40b19d7e00bc09f8d0f01b6034c222808e815f2a74039844500b50226017809480130024044403f801200fa00ac009002902ae004813c814300240c6409b80122d2a04bc009043d024e0048b98811f0024566408d80120432042c00915f101e600480f280eb0024078406580122bb2031c00917c501860048bec80bf00245e7405b80122a7a029c009184101460048c2e8087002461b4041801230a2012c009004900ce8d78cc0805b00245f6809d088a2faa005cc17001300cc0038009001604fc91480db1a1d0026074803320c200b4004804304c215cc43380631b650026021857300660ce443380410ae60014004800b21ea49e46f9402da0c2002400580e90066107c21284cb237200b4021857300be0fac02981f700ca219c0308335022a0cf46978cf322c601440924053808603b4016c05f00a5004607d89a68017017c03a802d03ee002c00880431dfa00cc39980e9000a016c83c81b70346296418493df031d00b603a8efd005a010c0058005027e239203ac00b00662a1c021400b801615cc1a7800a80c7040c45384410161002e019805300ea03440058033082a52146d98ded13520a0419280bc80a7031c0298042809b006402640618136018202ec0190d1901461f9800519f500ee387864d042600ec1318fdd0ffa17ac1ba404d803a009ca2380c50a2101260248bfd009a110c049402b865608742d4802a809b01245fe8093088a2fec81f8bf515c22fcc0248bfd012611145fd89d517ee48345fc804d01aa05bc0f1864d152648540a58213100a1d943b880f902bd01360248bfd012611145fd8bf3241a2fe44ea8bf72a963afc5498ae102ba30045fa814b02de1a547f281551241012654980930066) (ReplayFast.packedGroup 5 0x73c18a806f00da43240b4816a8027003c008808d001a1114024800101aa41ac8068c3306c2009a008c00f000203540068445182a012403c80130886004473f8bcd002e0a0c4f980d11866108420f84af09960f341e58c270d2a007c00e849726222fac3a2837d0066308c18882ef120100762e68013101a20443cf87cd1e2a1d2443b825b042a0c4409d89c48023000406a800f001a111460a801d179a01e41fd8c27002227cc6198695037e0fd402481ef003e125c40688110f3e1f3478a88a910ee402c12d8beb062224041b0817521d5007e225844d2932307a00ec00f001a111403c83fb184e00444f98c330d2a06fc1fa8c15109251141e78c1f089a125c4058801183e456454e4011801e0034222807907f6309c02481ef007e00bc61981bf0d2a07d2007c00d0002035477e800f0091003604f800101aa007400680951d7e0064391804d00f201dc44a84d50e3a007c046801101063b2c4498147015e0c447dc40119d7e01dc53a8819102a2004403819900e5003600080d5001a007c0c1800d003e000406a807907f60044010cecb03b6406a008c00d003e01e481480590b9a01dc25e83fb00020044010809d293e4134a50808d08ba0d841bb81e7119e1ab401f8815102e096c2d187990f2a0adc14c80a905290086006801f00ee01e41fd9029097a004402c85e700ce01fc04681e7119e205c3b480db19d500460248c4106c20d9ca50809c801b003403b8079096e1a5400080d5015e07b440c88151002201c008801b010627c41d78f83011a022c0d9809c80373b2ca4c83d303b6112c00d84368023003403b80af03da20843e6881500f2109c25b869500020354024831700d215e409c80e1062a00ac02c801125fa020a008c8070f321134240849b0436073415d400d8002035477e954b009201cc0728022800300340008ebf012a027c81f8efd004601240b080728003003403b87170cd6027c008801f096200041e083cd0796008404a869528da00a4041864d089a098c23b86b90ff617c442a8888805301e41e9804b247e050c22580af08ee1fdc0f6402187960f0404f8077096201e4009866b0006023468a816f03ce205440b88070ed2008401483f515de345440c87f9096200dc0c5802d08f21c0c226843507a6020a01bc16f1f0a01ca016c1e706c2062c259862708f9000e4f980168003003401680890002003404f80770022007c25880790cd651b4057803b03da3ec4041881901160f4c3fc847b21e1000602283f5005a06240068011003e01dc04f801301461c5c3358047007a18fc04a869528da013c2f885ed0b46167c2ce800319da470432480008007)) (q (ReplayFast.packedGroup 4 0x3f6410d86fb013614b43a281cd057a017a006c0d50012009c006804280130014049800700120124007838906fe0194030800b1f12016a007c043001201241b0800d800e31cc0054009800a024c012800706ee0e141c18008800f0144000c00f00f2004c5898aef1cfe004400080d5000e0ca428494bd003253d42918579205e00d2003c00d001e111403c80131cfe2f342e6800101aa008460f8be10caa053400b800101aa00340078011088a01e40098e7f179a17345f08021183e19540a6801d0e5e001c54e401d86220cb4137821700e9001e347800700ba1a3432b84c6802f15e403a8217028209ba009c00101aa00440078079001a11141fd80131016200400b800101aa0034222800f002201e4009880d0f3e511401c92fd179a01d45f080d71db1005e03c8c270142007c0188509286a379a009c00101aa0034222800f002201e41fd8c2707ea0e5c00981bf001e0034222807907f6309c1fa800101aa00441cb8013186640f4046872f02ca39b45f54013804e013443a84af02c9004600987cb002e1f040078011011a00342228c1500f20fd41fd8c270972007c02b4017801a1114007800101aa30540088965153a004c3e187990f8e20043b087cb011a01240f7894d00f239fc5e685cd01ae1d240108c1f02963f3c0f48099278e) (q (ReplayFast.packedGroup 3 0x3afc021800700120104262940f01aa058400540098f961dac1b984bb011e065a003c00100b5001681f80038002002c002806300b60524004866b002a001c38c8fb11f72010c0018064800b0014047813f1a1d00160038009001601e401281f1000a024c0068003008612f4315807d25fa014a006c3112a760212004c00901aa0034024888f00120354006804900b600944ae809b00e2009c021800703e2018c055814900162f440f6400d801203540138043004a001c2208079000a0e5c0068373012e0d9c032949f00b6010400581bf0d2a490440c881510021e64403801b00a6052c1d7844d0902084ca288063092e) (ReplayFast.packedGroup 1 0x2012477e80028003000400380031d7e010c002906b00c9001e001800500ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33797 : (runProg 6 (evenMask 217) (s33797,get4 s33797 0) p33797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h44 h76 h82 h88 h90 h100 h102 h104 h106 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u18 := (R (R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88) u108 108)
  have u40 := (R (R (R (R (R Z7547 u24 24) u44 44) u88 88) u104 104) u108 108)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s33797 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z810 u76 76),Z4781,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1905 102),(R (R Z5541 u26 26) u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7573 u44 44) u108 108),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u100 Z183 100),Z3986,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1075,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1075,Z1075⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5850 u106 106),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3110⟩,⟨⟨Z390,(R (R Z4260 u26 26) u90 90),Z390,Z390⟩,⟨Z1375,Z5145,Z1375,Z1375⟩,⟨(R u113 Z2535 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z658 79),Z4506,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,Z5308,Z1536,Z1536⟩,⟨(R u49 Z2706 49),(R (R Z7405 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z950,(R (R (R Z4819 u26 26) u90 90) u106 106),Z950,Z950⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5574 u26 26) u90 90),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2956 113),(R (R Z7743 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4046,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1122,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1122,Z1122⟩,⟨Z2329,(R (R Z6794 u24 24) u88 88),Z2329,Z2329⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z446 65),Z4310,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z5191,Z1412,Z1412⟩,⟨(R u113 Z2568 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3274 63)⟩,⟨⟨Z703,Z4646,Z703,Z703⟩,⟨Z1644,Z5344,Z1644,Z1644⟩,⟨Z2766,(R (R Z7497 u24 24) u88 88),Z2766,Z2766⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z985 18),(R Z4876 u106 106),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u40 Z2039 40),Z5606,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7836 u44 44) u108 108),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z284,(R (R Z4136 u26 26) u90 90),Z284,Z284⟩,⟨Z1168,Z5057,Z1168,Z1168⟩,⟨Z2364,(R (R Z6876 u44 44) u108 108),Z2364,Z2364⟩,Z3202⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z4396 u26 26) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R Z1470 u31 31),(R (R Z5224 u26 26) u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2632 113),Z7296,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3324⟩,⟨⟨Z722,Z4698,Z722,Z722⟩,⟨Z1712,(R Z5400 u106 106),Z1712,Z1712⟩,⟨(R u102 Z2796 102),(R (R Z7514 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,Z4902,Z1027,Z1027⟩,⟨Z2135,Z5749,Z2135,Z2135⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z4198 u26 26) u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,(R (R Z5104 u26 26) u90 90),Z1280,Z1280⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z6957 u24 24) u88 88),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,Z3222⟩,⟨⟨(R Z588 u44 44),Z4438,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1500,Z5263,Z1500,Z1500⟩,⟨(R u100 Z2681 100),Z7356,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3434⟩,⟨⟨(R u15 Z759 15),Z4751,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1847 100),(R (R Z5517 u26 26) u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2849 127),(R (R Z7537 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3735,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z876 18),Z4787,(R u18 Z876 18),(R u18 Z876 18)⟩,⟨(R u102 Z1956 102),(R (R Z5562 u26 26) u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2921 49),(R (R Z7647 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3996 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1083 18),(R Z4948 u76 76),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R Z2236 u108 108) u111 111),Z5869,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3119⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4270,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1389 u95 95),Z5168,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2539 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,(R u127 Z3257 127)⟩,⟨⟨Z671,Z4534,Z671,Z671⟩,⟨Z1546,(R Z5320 u106 106),Z1546,Z1546⟩,⟨(R u113 Z2731 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨Z961,(R (R Z4823 u26 26) u90 90),Z961,Z961⟩,⟨(R u40 Z1978 40),(R (R Z5578 u26 26) u90 90),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2976,(R (R Z7759 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨Z264,(R Z4060 u76 76),Z264,Z264⟩,⟨(R Z1127 u82 82),(R Z4987 u76 76),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R Z2344 u111 111),(R (R Z6798 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z452 65),(R Z4344 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1427,Z5197,Z1427,Z1427⟩,⟨(R u113 Z2573 113),Z7136,(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3294 127)⟩,⟨⟨Z709,(R Z4658 u106 106),Z709,Z709⟩,⟨(R Z1655 u95 95),Z5352,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R Z2778 u38 38),(R (R Z7501 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3848,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,(R Z4885 u106 106),Z1005,Z1005⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z5660,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u63 Z3019 63),(R (R Z7845 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4158,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5068,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u102 Z2382 102),Z6900,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3210⟩,⟨⟨(R u15 Z518 15),(R (R Z4404 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1480,(R (R Z5231 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u113 Z2636 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3328⟩,⟨⟨(R u15 Z728 15),Z4712,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1737 u38 38),(R (R Z5420 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2806,(R (R Z7519 u24 24) u88 88),Z2806,Z2806⟩,Z3617⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨Z1051,(R Z4910 u76 76),Z1051,Z1051⟩,⟨Z2144,(R Z5820 u106 106),Z2144,Z2144⟩,Z3068⟩,⟨⟨(R u79 Z340 79),Z4206,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),(R (R Z5110 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2515 49),Z6990,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3226⟩,⟨⟨(R u15 Z619 15),Z4458,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1508,Z5267,Z1508,Z1508⟩,⟨(R u100 Z2685 100),Z7375,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3452⟩,⟨⟨(R u15 Z763 15),Z4760,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R Z5525 u26 26) u90 90) u106 106),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2859,(R (R Z7553 u24 24) u88 88),Z2859,Z2859⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u26 26),Z4795,(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨(R u102 Z1960 102),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2932 49),(R (R Z7692 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4004,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z1093 18),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R Z2241 u111 111),(R (R Z6717 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u1 Z414 1),Z4292,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R Z5175 u106 106),Z1394,Z1394⟩,⟨(R u49 Z2544 49),(R (R Z7091 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3266 63)⟩,⟨⟨Z691,Z4550,Z691,Z691⟩,⟨Z1550,(R (R (R Z5333 u26 26) u90 90) u106 106),Z1550,Z1550⟩,⟨(R u113 Z2739 113),(R (R Z7448 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,Z4836,Z967,Z967⟩,⟨Z2016,(R (R Z5582 u26 26) u90 90),Z2016,Z2016⟩,⟨(R Z2989 u26 26),Z7765,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4090 u76 76),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1142,(R Z5008 u76 76),Z1142,Z1142⟩,⟨Z2349,(R (R Z6803 u24 24) u88 88),Z2349,Z2349⟩,Z3177⟩,⟨⟨(R Z480 u26 26),(R (R Z4372 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1442 u90 90),Z5205,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2597 49),Z7162,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3298 127)⟩,⟨⟨Z714,(R Z4668 u106 106),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5369,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2787 102),(R (R Z7506 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4892,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2121,Z5706,Z2121,Z2121⟩,(R u63 Z3035 63)⟩,⟨⟨(R u102 Z293 102),Z4172,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1235,(R (R Z5074 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u102 Z2389 102),Z6942,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3214⟩,⟨⟨(R u79 Z551 79),(R (R Z4410 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,Z5236,Z1490,Z1490⟩,⟨(R Z2668 u36 36),(R (R Z7316 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3375⟩,⟨⟨(R u79 Z742 79),Z4724,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),(R (R Z5429 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2826 63),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3632⟩⟩,⟨⟨⟨Z158,Z3884,Z158,Z158⟩,⟨Z1058,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1058,Z1058⟩,⟨Z2154,Z5834,Z2154,Z2154⟩,(R Z3094 u44 44)⟩,⟨⟨(R u79 Z346 79),(R Z4228 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1356,(R (R Z5114 u26 26) u90 90),Z1356,Z1356⟩,⟨(R u113 Z2527 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z630 15),Z4484,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1515,Z5290,Z1515,Z1515⟩,⟨(R u100 Z2689 100),(R (R Z7391 u44 44) u108 108),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3463⟩,⟨⟨(R u15 Z767 15),Z4766,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R Z5531 u26 26) u90 90),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u40 Z2871 40),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R (R Z4813 u26 26) u90 90),Z924,Z924⟩,⟨(R u102 Z1970 102),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2947 113),(R (R Z7723 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4030,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1100 u24 24),(R (R (R Z4973 u26 26) u76 76) u90 90),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2317 u47 47),(R (R Z6765 u24 24) u88 88),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u65 Z434 65),Z4300,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z5186,Z1402,Z1402⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7097,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z695,Z4634,Z695,Z695⟩,⟨(R (R Z1628 u24 24) u31 31),(R (R Z5337 u26 26) u90 90),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨Z2750,(R (R Z7489 u24 24) u88 88),Z2750,Z2750⟩,Z3536⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3820,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z973 18),(R Z4852 u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5586 u26 26) u90 90),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3002,(R (R Z7811 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u102 Z277 102),Z4122,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5038 u76 76) u106 106),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2355,Z6835,Z2355,Z2355⟩,Z3198⟩,⟨⟨(R Z485 u26 26),(R (R Z4380 u26 26) u90 90),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5215 u106 106),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2621 113),Z7167,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3317⟩,⟨⟨Z718,Z4684,Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5390 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2792,(R (R Z7510 u24 24) u88 88),Z2792,Z2792⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4897,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2130 u106 106),(R Z5733 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u15 Z309 15),Z4186,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5094,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2454,(R (R Z6949 u24 24) u88 88),Z2454,Z2454⟩,Z3218⟩,⟨⟨(R Z562 u76 76),(R (R Z4416 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1495 u95 95),Z5245,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2673 u36 36),Z7343,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3412⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1799 100),(R Z5490 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2840 127),(R (R Z7530 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z3919 u26 26) u90 90),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1070,(R (R Z4930 u76 76) u106 106),Z1070,Z1070⟩,⟨(R Z2158 u44 44),(R Z5846 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3099⟩,⟨⟨(R u40 Z360 40),Z4242,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1366 u31 31),Z5135,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2531 113),Z7058,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z647 79),Z4498,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1529,(R Z5296 u106 106),Z1529,Z1529⟩,⟨(R u100 Z2693 100),(R (R Z7400 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3488⟩,⟨⟨(R u79 Z788 79),Z4773,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1894 u38 38),(R (R Z5537 u26 26) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2906 u104 104),(R (R Z7563 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4782,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1906 102),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7584,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u100 Z186 100),Z3992,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1076,(R Z4939 u76 76),Z1076,Z1076⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z5852 u106 106),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3112⟩,⟨⟨(R Z400 u88 88),Z4262,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1376,Z5146,Z1376,Z1376⟩,⟨(R u113 Z2536 113),Z7078,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z659 79),Z4510,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1540,Z5309,Z1540,Z1540⟩,⟨(R u49 Z2707 49),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,(R (R Z4820 u26 26) u90 90),Z951,Z951⟩,⟨(R u102 Z1975 102),(R (R Z5575 u26 26) u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2958 113),(R (R Z7754 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R Z4050 u76 76),Z244,Z244⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z4978 u26 26) u76 76) u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2330,(R (R Z6795 u24 24) u88 88),Z2330,Z2330⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z447 65),Z4312,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5192,Z1413,Z1413⟩,⟨(R u113 Z2569 113),Z7131,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z705,Z4648,Z705,Z705⟩,⟨Z1645,(R Z5345 u106 106),Z1645,Z1645⟩,⟨Z2768,(R (R Z7498 u24 24) u88 88),Z2768,Z2768⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z986 18),Z4881,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u40 Z2040 40),Z5630,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7839,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z285,Z4138,Z285,Z285⟩,⟨Z1171,(R (R Z5059 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2367,(R (R Z6887 u24 24) u88 88),Z2367,Z2367⟩,Z3203⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4398 u26 26) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1471 u31 31),(R (R Z5227 u26 26) u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2633 113),Z7305,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3325⟩,⟨⟨Z723,Z4700,Z723,Z723⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5401 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u102 Z2798 102),(R (R Z7516 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,Z4903,Z1038,Z1038⟩,⟨Z2141,Z5750,Z2141,Z2141⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z4200 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),(R (R Z5107 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R Z6958 u24 24) u88 88),(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,Z3223⟩,⟨⟨(R Z590 u44 44),(R Z4444 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1502,Z5264,Z1502,Z1502⟩,⟨Z2682,(R (R Z7357 u44 44) u108 108),Z2682,Z2682⟩,Z3437⟩,⟨⟨(R u15 Z760 15),Z4752,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1848 100),(R (R Z5518 u26 26) u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2850 127),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z877 18),(R Z4792 u106 106),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R u102 Z1957 102),(R (R Z5563 u26 26) u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2927 49),(R (R Z7662 u44 44) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3998,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1084,(R Z4949 u76 76),Z1084,Z1084⟩,⟨(R (R Z2237 u108 108) u111 111),Z5870,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R Z3120 u108 108)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4286 u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1390 u95 95),Z5169,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2540 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨Z688,Z4538,Z688,Z688⟩,⟨(R Z1547 u90 90),(R (R Z5328 u26 26) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2732 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3795,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z964,(R (R Z4824 u26 26) u90 90),Z964,Z964⟩,⟨(R u40 Z1980 40),(R (R Z5579 u26 26) u90 90),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2977,(R (R Z7761 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4066 u26 26) u76 76) u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4988 u76 76),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z2345 u111 111),(R (R Z6800 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3165 127)⟩,⟨⟨Z455,Z4356,Z455,Z455⟩,⟨Z1429,Z5200,Z1429,Z1429⟩,⟨(R u113 Z2575 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3295 127)⟩,⟨⟨Z711,(R Z4660 u106 106),Z711,Z711⟩,⟨(R (R Z1656 u88 88) u95 95),Z5362,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨Z2781,(R (R Z7502 u24 24) u88 88),Z2781,Z2781⟩,Z3561⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3849,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1006,(R Z4886 u106 106),Z1006,Z1006⟩,⟨Z2083,Z5662,Z2083,Z2083⟩,⟨(R u63 Z3023 63),Z7851,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4162 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5069,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u102 Z2383 102),(R (R Z6918 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3211⟩,⟨⟨(R u15 Z519 15),(R (R Z4406 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1481,(R (R Z5232 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2645,(R (R Z7310 u24 24) u88 88),Z2645,Z2645⟩,Z3352⟩,⟨⟨(R u15 Z731 15),Z4716,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u63 Z2814 63),(R (R Z7520 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3618⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1052,(R Z4917 u76 76),Z1052,Z1052⟩,⟨Z2145,(R Z5822 u106 106),Z2145,Z2145⟩,Z3071⟩,⟨⟨(R u79 Z341 79),Z4210,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R (R Z5111 u26 26) u90 90),Z1287,Z1287⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6996 u44 44) u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3227⟩,⟨⟨(R u15 Z620 15),Z4466,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1509,(R Z5285 u106 106),Z1509,Z1509⟩,⟨Z2686,(R (R Z7383 u44 44) u108 108),Z2686,Z2686⟩,Z3456⟩,⟨⟨(R u15 Z764 15),(R Z4761 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z5528 u26 26) u90 90),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2860,(R (R Z7556 u24 24) u88 88),Z2860,Z2860⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u26 26),Z4796,(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R u18 (R Z889 u17 17) 18) u26 26)⟩,⟨(R u102 Z1967 102),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2940 113),(R (R Z7700 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4006,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u18 Z1094 18),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2300,(R (R Z6734 u24 24) u88 88),Z2300,Z2300⟩,Z3124⟩,⟨⟨(R u1 Z415 1),Z4294,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1399,(R Z5176 u106 106),Z1399,Z1399⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z7092 u24 24) u88 88),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,(R u63 Z3267 63)⟩,⟨⟨Z692,(R Z4622 u106 106),Z692,Z692⟩,⟨(R Z1551 u90 90),(R (R Z5334 u26 26) u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2743 113),(R (R Z7479 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z4837,Z969,Z969⟩,⟨Z2019,(R (R Z5583 u26 26) u90 90),Z2019,Z2019⟩,⟨(R Z2990 u26 26),Z7766,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4092 u76 76),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1148,(R Z5009 u76 76),Z1148,Z1148⟩,⟨Z2351,(R (R Z6804 u24 24) u88 88),Z2351,Z2351⟩,Z3182⟩,⟨⟨(R Z482 u26 26),(R (R Z4374 u26 26) u90 90),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5206,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2598 49),(R (R Z7163 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z715,(R Z4670 u106 106),Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5370,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2789 102),(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4893,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2122,Z5728,Z2122,Z2122⟩,(R u63 Z3036 63)⟩,⟨⟨Z294,Z4174,Z294,Z294⟩,⟨Z1254,Z5077,Z1254,Z1254⟩,⟨Z2390,(R (R Z6946 u24 24) u88 88),Z2390,Z2390⟩,Z3215⟩,⟨⟨(R u79 Z555 79),(R (R Z4411 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,Z5239,Z1491,Z1491⟩,⟨(R Z2670 u36 36),(R (R Z7317 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3378⟩,⟨⟨(R u79 Z743 79),(R Z4733 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1796 100),Z5456,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2829,(R (R Z7527 u24 24) u88 88),Z2829,Z2829⟩,Z3633⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3885,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1063,(R Z4924 u76 76),Z1063,Z1063⟩,⟨Z2155,Z5835,Z2155,Z2155⟩,(R Z3095 u44 44)⟩,⟨⟨Z349,Z4230,Z349,Z349⟩,⟨Z1357,Z5116,Z1357,Z1357⟩,⟨(R u113 Z2528 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z634 15),(R Z4486 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1516,(R Z5293 u106 106),Z1516,Z1516⟩,⟨(R u100 Z2690 100),Z7393,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3464⟩,⟨⟨(R u15 Z768 15),Z4768,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R Z5534 u26 26) u90 90),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R Z2881 u24 24),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u17 17),(R (R Z4814 u26 26) u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R (R Z5571 u26 26) u90 90) u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z7724 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1110,(R (R (R Z4974 u26 26) u76 76) u90 90),Z1110,Z1110⟩,⟨(R Z2318 u47 47),(R (R Z6774 u44 44) u108 108),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z437 65),Z4304,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z5187,Z1403,Z1403⟩,⟨(R u49 Z2549 49),Z7101,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3271 63)⟩,⟨⟨Z696,Z4638,Z696,Z696⟩,⟨(R Z1629 u31 31),(R (R Z5338 u26 26) u90 90),(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨Z2753,(R (R Z7490 u24 24) u88 88),Z2753,Z2753⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z974 18),Z4855,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5600,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z3012 u106 106),(R (R Z7833 u44 44) u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z281,Z4126,Z281,Z281⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5041 u76 76) u106 106),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2358,(R (R Z6843 u44 44) u108 108),Z2358,Z2358⟩,Z3199⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4390 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,Z5219,Z1447,Z1447⟩,⟨(R u113 Z2622 113),Z7168,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3318⟩,⟨⟨Z719,Z4690,Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5394,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2793 102),(R (R Z7511 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z4899,Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R Z5734 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u15 Z315 15),Z4188,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1273,(R Z5095 u106 106),Z1273,Z1273⟩,⟨(R (R Z2477 u44 44) u47 47),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,Z3219⟩,⟨⟨Z567,(R (R Z4418 u26 26) u90 90),Z567,Z567⟩,⟨(R Z1496 u95 95),(R Z5251 u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2678,Z7345,Z2678,Z2678⟩,Z3417⟩,⟨⟨(R u79 Z751 79),(R Z4738 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1800 100),(R Z5493 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2841 127),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z3974 u76 76),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1071,(R Z4933 u76 76),Z1071,Z1071⟩,⟨(R Z2159 u44 44),(R Z5847 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3101⟩,⟨⟨(R u40 Z366 40),Z4246,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1369,Z5137,Z1369,Z1369⟩,⟨(R u113 Z2532 113),Z7062,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z648 79),Z4500,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1530,(R Z5297 u106 106),Z1530,Z1530⟩,⟨Z2695,(R (R Z7401 u24 24) u88 88),Z2695,Z2695⟩,Z3489⟩,⟨⟨(R u79 Z792 79),Z4776,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1899 102),(R (R Z5538 u26 26) u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2907 u88 88),(R (R Z7564 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3724,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4783,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R (R Z5560 u26 26) u90 90),Z1923,Z1923⟩,⟨Z2912,Z7622,Z2912,Z2912⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z3994 u26 26) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u18 Z1081 18),(R Z4941 u76 76),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5863,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3115⟩,⟨⟨(R Z401 u104 104),Z4266,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1382,Z5147,Z1382,Z1382⟩,⟨(R u113 Z2537 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z660 79),Z4522,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1541,Z5316,Z1541,Z1541⟩,⟨(R u49 Z2719 49),(R (R Z7407 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,(R (R Z4821 u26 26) u90 90),Z952,Z952⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5576 u26 26) u90 90),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2961,Z7755,Z2961,Z2961⟩⟩,⟨⟨Z247,(R Z4054 u76 76),Z247,Z247⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4980 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2342 u111 111),(R (R Z6796 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z4314 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,(R (R Z5194 u26 26) u90 90),Z1414,Z1414⟩,⟨(R u113 Z2570 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z706,(R Z4654 u106 106),Z706,Z706⟩,⟨(R (R Z1653 u88 88) u95 95),Z5348,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R Z2774 u38 38),(R (R Z7499 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z995 u24 24),Z4882,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z2050 40),Z5648,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7843 u44 44) u108 108),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z286 102),Z4142,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1174,Z5062,Z1174,Z1174⟩,⟨(R u102 Z2376 102),(R (R Z6896 u44 44) u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3208⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4400 u26 26) u90 90),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1478,(R (R (R Z5228 u26 26) u90 90) u106 106),Z1478,Z1478⟩,⟨(R u113 Z2634 113),(R (R Z7307 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3326⟩,⟨⟨(R u15 Z726 15),Z4706,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5408,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 Z2799 102),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1046 u17 17),(R (R (R Z4907 u26 26) u76 76) u90 90),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2142,Z5751,Z2142,Z2142⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z334 79),Z4202,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),(R (R (R Z5108 u26 26) u90 90) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2509 49),(R (R Z6977 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3224⟩,⟨⟨(R Z591 u44 44),Z4450,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1503,Z5265,Z1503,Z1503⟩,⟨(R u100 Z2683 100),Z7360,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3439⟩,⟨⟨(R u15 Z761 15),(R (R Z4754 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1854 100),(R (R Z5519 u26 26) u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2852 127),(R (R Z7542 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u26 26),Z4793,(R (R u18 (R Z885 u17 17) 18) u26 26),(R (R u18 (R Z885 u17 17) 18) u26 26)⟩,⟨(R u102 Z1958 102),(R (R Z5564 u26 26) u90 90),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2929 49),(R (R Z7673 u44 44) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4000,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1085,(R Z4950 u76 76),Z1085,Z1085⟩,⟨(R (R Z2238 u108 108) u111 111),Z5871,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R Z3121 u108 108)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4288 u106 106),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1392 u95 95),(R Z5173 u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2542 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3264⟩,⟨⟨Z689,Z4542,Z689,Z689⟩,⟨(R Z1548 u90 90),(R (R Z5329 u26 26) u90 90),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2733 113),Z7440,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z965,(R (R Z4825 u26 26) u90 90),Z965,Z965⟩,⟨(R Z2003 u47 47),(R (R Z5580 u26 26) u90 90),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2986,(R (R Z7762 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4068 u26 26) u76 76) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1129,(R Z4989 u76 76),Z1129,Z1129⟩,⟨(R Z2347 u111 111),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3166 127)⟩,⟨⟨Z459,Z4360,Z459,Z459⟩,⟨Z1438,(R Z5201 u106 106),Z1438,Z1438⟩,⟨Z2594,(R (R Z7158 u44 44) u108 108),Z2594,Z2594⟩,(R u127 Z3296 127)⟩,⟨⟨Z712,(R Z4662 u106 106),Z712,Z712⟩,⟨(R (R Z1657 u88 88) u95 95),Z5365,(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u102 Z2782 102),(R (R Z7503 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1016,(R Z4887 u106 106),Z1016,Z1016⟩,⟨Z2084,(R Z5688 u106 106),Z2084,Z2084⟩,(R u63 Z3024 63)⟩,⟨⟨(R u102 Z291 102),(R Z4164 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5070,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2384,(R (R Z6932 u24 24) u88 88),Z2384,Z2384⟩,Z3212⟩,⟨⟨(R u15 Z531 15),(R (R Z4407 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,(R (R Z5233 u26 26) u90 90),Z1482,Z1482⟩,⟨Z2647,(R (R Z7314 u24 24) u88 88),Z2647,Z2647⟩,Z3357⟩,⟨⟨(R u15 Z732 15),Z4718,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5427 u26 26) u90 90),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u63 Z2815 63),(R (R Z7521 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3619⟩⟩,⟨⟨⟨Z146,Z3882,Z146,Z146⟩,⟨Z1053,(R Z4919 u76 76),Z1053,Z1053⟩,⟨Z2146,Z5828,Z2146,Z2146⟩,Z3086⟩,⟨⟨(R u79 Z343 79),Z4222,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R (R Z5112 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u113 Z2525 113),Z7000,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3228⟩,⟨⟨(R u15 Z621 15),Z4470,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,Z5288,Z1510,Z1510⟩,⟨(R u100 Z2687 100),Z7387,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3458⟩,⟨⟨(R u15 Z765 15),Z4764,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5529 u26 26) u90 90),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u40 Z2862 40),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,Z4797,Z917,Z917⟩,⟨(R u102 Z1968 102),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2943 113),(R (R Z7707 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4018,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u18 Z1095 18),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2301,(R (R Z6743 u44 44) u108 108),Z2301,Z2301⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z420 1),Z4296,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1400,(R Z5177 u106 106),Z1400,Z1400⟩,⟨(R u49 Z2546 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3268 63)⟩,⟨⟨Z693,Z4626,Z693,Z693⟩,⟨(R Z1552 u90 90),(R (R Z5335 u26 26) u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2744 113),(R (R Z7481 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3813,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z970,Z4848,Z970,Z970⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5584 u26 26) u90 90),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2991 u26 26),Z7768,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z275,(R Z4106 u76 76),Z275,Z275⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5010 u76 76),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2352,(R (R Z6805 u24 24) u88 88),Z2352,Z2352⟩,Z3188⟩,⟨⟨(R Z483 u26 26),(R (R Z4376 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5207,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2609 49),(R (R Z7164 u44 44) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,(R u127 Z3300 127)⟩,⟨⟨Z716,(R Z4672 u106 106),Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5371,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2790,(R (R Z7508 u24 24) u88 88),Z2790,Z2790⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1020 u82 82),Z4894,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2125,Z5729,Z2125,Z2125⟩,(R u63 Z3037 63)⟩,⟨⟨Z300,Z4176,Z300,Z300⟩,⟨(R (R Z1257 u17 17) u26 26),Z5084,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u102 Z2394 102),(R (R Z6947 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3216⟩,⟨⟨(R u79 Z556 79),(R (R Z4412 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,Z5243,Z1492,Z1492⟩,⟨(R Z2671 u36 36),(R (R Z7318 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3380⟩,⟨⟨(R u79 Z744 79),(R Z4734 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1797 100),(R Z5481 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2834 127),(R (R Z7528 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3635⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3886,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1064,(R Z4926 u76 76),Z1064,Z1064⟩,⟨Z2156,Z5836,Z2156,Z2156⟩,(R Z3096 u44 44)⟩,⟨⟨Z353,Z4234,Z353,Z353⟩,⟨Z1361,Z5125,Z1361,Z1361⟩,⟨(R u113 Z2529 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z645 79),(R Z4488 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1520,(R Z5294 u106 106),Z1520,Z1520⟩,⟨Z2691,(R (R Z7398 u24 24) u88 88),Z2691,Z2691⟩,Z3465⟩,⟨⟨(R u79 Z786 79),(R (R Z4770 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1871,Z1871⟩,⟨Z2886,(R (R Z7561 u24 24) u88 88),Z2886,Z2886⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z948,(R (R Z4815 u26 26) u90 90),Z948,Z948⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5572 u26 26) u90 90),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z7726 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4038,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1111,(R (R (R Z4975 u26 26) u76 76) u90 90),Z1111,Z1111⟩,⟨(R Z2319 u47 47),(R (R Z6779 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z440 65),Z4306,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5188,Z1404,Z1404⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7106,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,(R u63 Z3272 63)⟩,⟨⟨Z697,Z4640,Z697,Z697⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z5339 u26 26) u90 90),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨Z2755,(R (R Z7491 u24 24) u88 88),Z2755,Z2755⟩,Z3539⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3829,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z980,Z4856,Z980,Z980⟩,⟨(R Z2029 u111 111),Z5604,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3013 u90 90),(R (R Z7834 u44 44) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u102 Z282 102),Z4128,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1155 u31 31),(R Z5052 u76 76),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2360,(R (R Z6869 u44 44) u108 108),Z2360,Z2360⟩,Z3200⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4392 u26 26) u90 90),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1452,(R (R Z5222 u26 26) u90 90),Z1452,Z1452⟩,⟨(R u113 Z2623 113),Z7169,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3320⟩,⟨⟨Z720,Z4694,Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5396,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2794,(R (R Z7512 u24 24) u88 88),Z2794,Z2794⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z4900,Z1025,Z1025⟩,⟨(R Z2133 u106 106),Z5747,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3051 127)⟩,⟨⟨(R u15 Z318 15),Z4190,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1274,(R (R Z5102 u26 26) u90 90),Z1274,Z1274⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R Z6955 u24 24) u88 88),(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,Z3220⟩,⟨⟨Z579,(R (R Z4420 u26 26) u90 90),Z579,Z579⟩,⟨(R Z1497 u95 95),Z5260,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u100 Z2679 100),Z7349,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3418⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4740 u76 76),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1808,(R (R Z5510 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u127 Z2846 127),(R (R Z7535 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3642⟩⟩,⟨⟨⟨Z179,Z3978,Z179,Z179⟩,⟨Z1072,(R Z4934 u76 76),Z1072,Z1072⟩,⟨(R Z2162 u44 44),(R Z5848 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3106⟩,⟨⟨(R Z374 u24 24),Z4250,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1370,(R Z5141 u106 106),Z1370,Z1370⟩,⟨(R u113 Z2533 113),Z7064,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u79 Z656 79),Z4502,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1534,Z5303,Z1534,Z1534⟩,⟨Z2700,(R (R Z7402 u24 24) u88 88),Z2700,Z2700⟩,Z3491⟩,⟨⟨(R u79 Z793 79),(R Z4777 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1900 102),(R (R Z5539 u26 26) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7565 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4785 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1955 102),(R (R Z5561 u26 26) u90 90),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2920 49),(R (R Z7623 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z194,(R (R Z3995 u26 26) u90 90),Z194,Z194⟩,⟨(R u18 Z1082 18),(R Z4944 u76 76),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5865,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R Z3118 u108 108)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4268,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1388 u95 95),(R Z5165 u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2538 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u127 Z3254 127)⟩,⟨⟨Z669,(R Z4526 u106 106),Z669,Z669⟩,⟨Z1542,Z5319,Z1542,Z1542⟩,⟨(R u113 Z2727 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,(R (R Z4822 u26 26) u90 90),Z960,Z960⟩,⟨Z1977,(R (R Z5577 u26 26) u90 90),Z1977,Z1977⟩,⟨Z2965,Z7758,Z2965,Z2965⟩⟩,⟨⟨Z261,(R Z4058 u76 76),Z261,Z261⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4983 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2343 u111 111),(R (R Z6797 u24 24) u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z4316 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1425,Z5195,Z1425,Z1425⟩,⟨(R u113 Z2572 113),Z7133,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3293 127)⟩,⟨⟨Z708,(R Z4656 u106 106),Z708,Z708⟩,⟨(R (R Z1654 u88 88) u95 95),Z5350,(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R Z2776 u38 38),(R (R Z7500 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,(R Z4884 u106 106),Z1004,Z1004⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5650,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3018,(R (R Z7844 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z287,Z4146,Z287,Z287⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5066 u106 106),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2377,Z6897,Z2377,Z2377⟩,Z3209⟩,⟨⟨Z512,(R (R Z4402 u26 26) u90 90),Z512,Z512⟩,⟨Z1479,(R (R Z5230 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u113 Z2635 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3327⟩,⟨⟨(R u15 Z727 15),Z4708,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1736 u36 36),Z5412,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2801,(R (R Z7518 u24 24) u88 88),Z2801,Z2801⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1048 u17 17),(R Z4908 u76 76),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2143,(R Z5819 u106 106),Z2143,Z2143⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z335 79),Z4204,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),(R (R Z5109 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2511 49),Z6988,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3225⟩,⟨⟨Z618,Z4454,Z618,Z618⟩,⟨Z1504,Z5266,Z1504,Z1504⟩,⟨Z2684,Z7361,Z2684,Z2684⟩,Z3451⟩,⟨⟨(R u15 Z762 15),Z4757,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1860 100),(R (R Z5521 u26 26) u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2855,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z2855,Z2855⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 (R Z887 u17 17) 18),Z4794,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u102 Z1959 102),(R (R Z5565 u26 26) u90 90),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2930 49),(R (R Z7681 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4002,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1086,(R (R (R Z4952 u26 26) u76 76) u90 90),Z1086,Z1086⟩,⟨(R (R Z2240 u108 108) u111 111),Z6713,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R Z3122 u108 108)⟩,⟨⟨Z406,Z4290,Z406,Z406⟩,⟨(R Z1393 u95 95),(R Z5174 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2543 49),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3265 63)⟩,⟨⟨Z690,Z4546,Z690,Z690⟩,⟨(R Z1549 u90 90),(R (R Z5332 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2738 113),Z7442,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3800,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z966,Z4827,Z966,Z966⟩,⟨Z2015,(R (R Z5581 u26 26) u90 90),Z2015,Z2015⟩,⟨(R Z2988 u26 26),Z7764,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4078 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1141,(R Z5004 u76 76),Z1141,Z1141⟩,⟨Z2348,(R (R Z6802 u24 24) u88 88),Z2348,Z2348⟩,Z3175⟩,⟨⟨Z472,(R (R Z4370 u26 26) u90 90),Z472,Z472⟩,⟨(R (R Z1441 u76 76) u90 90),Z5204,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2595 49),Z7159,(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3297 127)⟩,⟨⟨Z713,(R Z4664 u106 106),Z713,Z713⟩,⟨Z1659,(R Z5366 u106 106),Z1659,Z1659⟩,⟨Z2783,(R (R Z7504 u24 24) u88 88),Z2783,Z2783⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4888 u106 106),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2108,(R Z5689 u106 106),Z2108,Z2108⟩,(R u63 Z3025 63)⟩,⟨⟨(R u102 Z292 102),Z4170,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1181 u95 95),Z5072,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u102 Z2388 102),Z6935,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3213⟩,⟨⟨(R u79 Z550 79),(R (R Z4408 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1483,(R (R Z5234 u26 26) u90 90),Z1483,Z1483⟩,⟨Z2665,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z2665,Z2665⟩,Z3372⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4720,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1765,(R (R Z5428 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u63 Z2824 63),(R (R Z7522 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3620⟩⟩,⟨⟨⟨Z152,Z3883,Z152,Z152⟩,⟨Z1057,(R Z4921 u76 76),Z1057,Z1057⟩,⟨Z2153,Z5833,Z2153,Z2153⟩,(R Z3092 u44 44)⟩,⟨⟨(R u79 Z344 79),(R Z4226 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,(R (R Z5113 u26 26) u90 90),Z1343,Z1343⟩,⟨(R u113 Z2526 113),(R (R Z7022 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3229⟩,⟨⟨(R u15 Z622 15),Z4482,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1514,Z5289,Z1514,Z1514⟩,⟨Z2688,(R (R Z7388 u44 44) u108 108),Z2688,Z2688⟩,Z3460⟩,⟨⟨(R u15 Z766 15),Z4765,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5530 u26 26) u90 90),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u40 Z2865 40),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R (R Z4799 u26 26) u90 90),Z922,Z922⟩,⟨(R u102 Z1969 102),(R (R (R Z5569 u26 26) u90 90) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2946 113),(R (R Z7718 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4022 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),Z1096,Z1096⟩,⟨(R Z2316 u47 47),Z6744,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z426 1),Z4298,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,Z5183,Z1401,Z1401⟩,⟨(R u49 Z2547 49),(R (R Z7094 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z694,Z4630,Z694,Z694⟩,⟨Z1606,(R (R Z5336 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u113 Z2745 113),(R (R Z7482 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3817,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z972 18),Z4851,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5585 u26 26) u90 90),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2992,(R (R Z7790 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z276,(R Z4118 u76 76),Z276,Z276⟩,⟨(R (R Z1151 u24 24) u31 31),(R Z5034 u76 76),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2354,(R (R Z6834 u44 44) u108 108),Z2354,Z2354⟩,Z3196⟩,⟨⟨(R Z484 u26 26),(R (R Z4378 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1445 u76 76),(R (R Z5208 u26 26) u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2610 49),(R (R Z7165 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3316⟩,⟨⟨Z717,Z4682,Z717,Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5372,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2791 102),(R (R Z7509 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1021 u88 88),Z4896,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2128,Z5730,Z2128,Z2128⟩,(R u127 Z3045 127)⟩,⟨⟨(R u15 Z308 15),Z4178,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5085,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R Z2397 u106 106),(R (R Z6948 u24 24) u88 88),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3217⟩,⟨⟨(R u79 Z557 79),(R (R Z4414 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1494 u95 95),Z5244,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2672 u36 36),(R (R Z7319 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3397⟩,⟨⟨(R u79 Z747 79),(R Z4735 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1798 100),Z5484,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2837 127),(R (R Z7529 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3637⟩⟩,⟨⟨⟨Z173,Z3907,Z173,Z173⟩,⟨Z1069,(R Z4929 u76 76),Z1069,Z1069⟩,⟨(R Z2157 u44 44),(R Z5843 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u40 Z357 40),Z4238,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1364 u31 31),Z5127,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2530 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z646 79),Z4494,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1528,(R Z5295 u106 106),Z1528,Z1528⟩,⟨(R u100 Z2692 100),(R (R Z7399 u24 24) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3467⟩,⟨⟨(R u79 Z787 79),Z4772,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),(R (R Z5536 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2896,(R (R Z7562 u24 24) u88 88),Z2896,Z2896⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z949,(R (R Z4818 u26 26) u90 90),Z949,Z949⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5573 u26 26) u90 90),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z7736 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4042,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1112,(R (R (R Z4976 u26 26) u76 76) u90 90),Z1112,Z1112⟩,⟨Z2326,(R (R Z6793 u24 24) u88 88),Z2326,Z2326⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z441 65),Z4308,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,Z5189,Z1411,Z1411⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7107,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,(R u63 Z3273 63)⟩,⟨⟨Z702,Z4642,Z702,Z702⟩,⟨(R (R Z1631 u24 24) u31 31),Z5341,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨Z2764,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z2764,Z2764⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z984 18),Z4857,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u40 Z2038 40),Z5605,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7835 u44 44) u108 108),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4134 u26 26) u90 90),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1167,(R Z5054 u76 76),Z1167,Z1167⟩,⟨Z2361,(R (R Z6874 u44 44) u108 108),Z2361,Z2361⟩,Z3201⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z4394 u26 26) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1464,(R (R Z5223 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u113 Z2624 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3323⟩,⟨⟨Z721,Z4696,Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5399 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2795 102),(R (R Z7513 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,Z4901,Z1026,Z1026⟩,⟨(R Z2134 u106 106),Z5748,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u15 Z320 15),Z4192,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,(R (R Z5103 u26 26) u90 90),Z1277,Z1277⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R Z6956 u24 24) u88 88),(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,Z3221⟩,⟨⟨(R Z587 u44 44),Z4426,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1499 u95 95),(R Z5261 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2680,Z7351,Z2680,Z2680⟩,Z3420⟩,⟨⟨Z758,(R Z4749 u76 76),Z758,Z758⟩,⟨Z1817,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1817,Z1817⟩,⟨(R u127 Z2847 127),(R (R Z7536 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3982,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1074,(R Z4935 u76 76),Z1074,Z1074⟩,⟨Z2209,(R Z5849 u106 106),Z2209,Z2209⟩,Z3108⟩,⟨⟨Z380,(R (R Z4258 u26 26) u90 90),Z380,Z380⟩,⟨Z1371,Z5144,Z1371,Z1371⟩,⟨(R u113 Z2534 113),Z7067,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z657 79),Z4504,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1535,Z5307,Z1535,Z1535⟩,⟨(R u49 Z2701 49),(R (R Z7403 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3493⟩,⟨⟨(R u79 Z794 79),Z4780,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1901 102),(R (R Z5540 u26 26) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7566 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33797 ok33797)
