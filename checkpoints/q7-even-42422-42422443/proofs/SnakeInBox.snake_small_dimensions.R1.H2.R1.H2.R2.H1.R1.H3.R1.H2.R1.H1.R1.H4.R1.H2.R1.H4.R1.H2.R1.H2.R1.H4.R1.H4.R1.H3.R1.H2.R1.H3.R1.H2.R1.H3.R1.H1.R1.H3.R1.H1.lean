import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s31360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 120960775323736) (lf 57349)) (node (lf 4362346525) (lf 981902379597906006) (lf 4362346525) (lf 4362346525)) (node (lf 16174915729) (lf 119853210615848) (lf 16174915729) (lf 16174915729)) (node (lf 1657386792662171752) (lf 14765514844) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 83572548509828) (lf 3482023) (lf 1044946171472969802) (lf 83572548509828)) (node (lf 63225878470707) (lf 7896125277042280857616) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061571222) (lf 136351656640566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66527500640313) (lf 828737101985054728) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 46731190509587) (lf 927848736091652124) (lf 46731190509587) (lf 46731190509587)) (node (lf 136902151184537) (lf 7896134288639582126104) (lf 136902151184537) (lf 136902151184537)) (node (lf 51132995575837) (lf 14630469716) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056891) (lf 909834881834975244) (lf 1056891) (lf 1056891))) (node (node (lf 7969822190145161576596) (lf 1080963977066709046) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1026932878448541828) (lf 1116978477548601372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 12818907144) (lf 16577798375) (lf 16577798375)) (node (lf 3440913) (lf 11140415526) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1204363) (lf 3457359) (lf 9002956955159259398182) (lf 1204363)) (node (lf 352291) (lf 5756068777307456864272) (lf 352291) (lf 352291)) (node (lf 102158438020455122562727954) (lf 11677630510) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 122607492759602) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887797112474035109892) (lf 3391869) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1387139475112869908) (lf 702645111196188696) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 136903762043033) (lf 138550948364346) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238745) (lf 111059801817096) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 83572884127876) (lf 1335336) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953542813) (lf 85767544438812) (lf 12953542813) (lf 12953542813)) (node (lf 778327) (lf 16912449632) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 120953527566348) (lf 2056415) (lf 2056415))) (node (node (lf 12550627475) (lf 105564055797824) (lf 12550627475) (lf 12550627475)) (node (lf 99739700883462732043010058) (lf 112155286732840) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860044900) (lf 122610042732556) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 13556596778) (lf 3359007) (lf 3359007)))) (node (node (node (lf 107762072748165) (lf 3359067) (lf 8560262128882793775160) (lf 107762072748165)) (node (lf 31338833174537) (lf 864770297587630096) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734814781461) (lf 1080969471201902644) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582258228) (lf 122608700719172) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 11745222791) (lf 13087408144) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 783709904489005080) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 8043699256020504772672) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 9002956938666584981512) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 981891932828155950) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 819740899725983772) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1117004865827766348) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 134150351650836) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506840682645) (lf 1335392) (lf 121506840682645) (lf 121506840682645)) (node (lf 8634058124478159274122) (lf 12885426216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266891) (lf 1004413777510744084) (lf 8255266891) (lf 8255266891)) (node (lf 3506479) (lf 108863999754296) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 8560262135479863541828) (lf 13356032135)) (node (lf 16040452239) (lf 837748701165731856) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 131948912214068) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 990907373118521426) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422724115) (lf 963859940656201752) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 864774697781821464) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555817037) (lf 9298140903429819285568) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732084845) (lf 13556596748) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 119307280507029) (lf 13087014964) (lf 119307280507029) (lf 119307280507029)) (node (lf 680003) (lf 10469769244) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1135043453861691476) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 882786898073387028) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 963883583041880142) (lf 1319055) (lf 1319055)) (node (lf 14832738501) (lf 16643981352) (lf 14832738501) (lf 14832738501)) (node (lf 7449927727) (lf 12819300408) (lf 7449927727) (lf 7449927727)) (node (lf 3359035) (lf 115462009143366) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 127558113624156) (lf 155659)) (node (lf 6509830169) (lf 1117010366271782998) (lf 6509830169) (lf 6509830169)) (node (lf 131955221430416) (lf 864786790262145070) (lf 131955221430416) (lf 131955221430416)) (node (lf 16175194345) (lf 15571083368) (lf 16175194345) (lf 16175194345))) (node (node (lf 2885804043) (lf 3277173) (lf 990907373990936658) (lf 2885804043)) (node (lf 92487031319405306755432466) (lf 963849490866536464) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332287348821) (lf 100062001266742) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643491687329514818043960) (lf 74774038544392) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 46732801155093) (lf 981874339434151964) (lf 46732801155093) (lf 46732801155093)) (node (lf 136351858475160) (lf 83569326850072) (lf 136351858475160) (lf 136351858475160)) (node (lf 139103053766861) (lf 16912449620) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007735) (lf 107759387836428) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 981870487116922908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 1004418174752014344) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 108862791794726) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3195219) (lf 7748515317645549535288) (lf 1597587)) (node (lf 1368103) (lf 684626313834856464) (lf 1368103) (lf 1368103)) (node (lf 981902380672499858) (lf 927837186387722286) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315699) (lf 1004418177973239864) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 3539325) (lf 1140973575) (lf 1140973575)) (node (lf 1387172460663054356) (lf 837753097467265048) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 136354006220952) (lf 981886979791339578) (lf 136354006220952) (lf 136354006220952)) (node (lf 141303956185273) (lf 127552476479496) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1677910035) (lf 10939531304) (lf 1677910035) (lf 1677910035)) (node (lf 16980074653) (lf 1134992876326158364) (lf 16980074653) (lf 16980074653)) (node (lf 1827023) (lf 927853679062138956) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 91269397528596) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 1135012670153392192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129206509478091) (lf 6442876968) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803301) (lf 14966161420) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 16375513130) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3178845) (lf 990893080339775544) (lf 2617368583)) (node (lf 1333096278779019272) (lf 79171279978512) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 51133264076821) (lf 14630469684) (lf 51133264076821) (lf 51133264076821)) (node (lf 139104933028083) (lf 945866978798223434) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 981891930814890000) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 83569326587928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139035) (lf 9298077853035035983936) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255135803) (lf 882786895388639244) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 107214597963828) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441222253865320504) (lf 105563585773596) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1925351) (lf 963883576398102606) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 9002758786880050085908) (lf 17249050865) (lf 17249050865))) (node (node (lf 270359) (lf 16644333688) (lf 270359) (lf 270359)) (node (lf 42336231399437) (lf 981890277923356712) (lf 42336231399437) (lf 42336231399437)) (node (lf 137454927306954) (lf 1004421474092253204) (lf 137454927306954) (lf 137454927306954)) (node (lf 3309875) (lf 120958627840056) (lf 3309875) (lf 3309875)))) (node (node (node (lf 22541666164743) (lf 3211625) (lf 990899677409542212) (lf 22541666164743)) (node (lf 1974447) (lf 864770298930003984) (lf 1974447) (lf 1974447)) (node (lf 103366625961301253300994070) (lf 131948912312372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712130775) (lf 1099000918718709842) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 107212853018652) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542169) (lf 112160387203096) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605909) (lf 13690896460) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025499227619420) (lf 15570108428) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 88520954912905) (lf 138546787147828) (lf 88520954912905) (lf 88520954912905)) (node (lf 1728707) (lf 7600977378459460927516) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1135024762163822678) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 7969939277134040809492) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 1135020366734786638) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339945998) (lf 981896874993221672) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194319) (lf 14966882372) (lf 16175194319) (lf 16175194319)) (node (lf 3522875) (lf 134153707094086) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 134155988795496) (lf 1138821)) (node (lf 10805813401) (lf 1080983770423492698) (lf 10805813401) (lf 10805813401)) (node (lf 50033618231379) (lf 7600878309163263246382) (lf 50033618231379) (lf 50033618231379)) (node (lf 2105585) (lf 1826924) (lf 2105585) (lf 2105585))) (node (node (lf 111061010333835) (lf 3375481) (lf 9003002018643323879512) (lf 111061010333835)) (node (lf 1089973376620322978) (lf 9150548910053085855760) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332287348761) (lf 105565599039546) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775554777) (lf 666607518889443336) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 83418980840616371656237074) (lf 3489988643) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11585104751532957909018) (lf 963853889584152600) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138553297944780) (lf 136353804124246) (lf 138553297944780) (lf 138553297944780)) (node (lf 115457138689183988937637950) (lf 111057922768908) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644179) (lf 12886237248) (lf 3959644179) (lf 3959644179)) (node (lf 1035945575865442498) (lf 864786790262095912) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266164902) (lf 1564684) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 120957419880486) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 9002893914660080746552) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 702640710196887568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133264076883) (lf 95663954755630) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528306159701) (lf 909834883244310596) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3154239495) (lf 3506559) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855638) (lf 83568521183256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 117660629778496) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 9002812823478508863496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893331) (lf 107214061076526) (lf 10268893331) (lf 10268893331)) (node (lf 2072733) (lf 864776894657495068) (lf 2072733) (lf 2072733)) (node (lf 106390194929471084095537184) (lf 112156629172300) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105473) (lf 107762072190996) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 13826023502) (lf 51129237020685) (lf 51129237020685)) (node (lf 129206375243915) (lf 12214255656) (lf 129206375243915) (lf 129206375243915)) (node (lf 136355080093924) (lf 14966489108) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457321) (lf 111062620389426) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 8117477227315245695044) (lf 9597689991)) (node (lf 10994736874783047434250) (lf 837748699420852240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672045637) (lf 16912449588) (lf 64327672045637) (lf 64327672045637)) (node (lf 138555110105330) (lf 990902975072010314) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1224996691971784712) (lf 107212584583192) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1515577) (lf 819738700702728216) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 963875879145603136) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 81371108376588) (lf 16980598971) (lf 16980598971))) (node (node (lf 48932092846089) (lf 1597492) (lf 48932092846089) (lf 48932092846089)) (node (lf 17248559289) (lf 864776896805077020) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 117654187327572) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 7969822183543728963604) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 112155823800355) (lf 221199) (lf 221199)) (node (lf 59929625468997) (lf 1135012667535654952) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623630630988) (lf 122605479493652) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424565) (lf 111063828348996) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061023700435124228) (lf 3244397) (lf 1098986069003436100) (lf 9740061023700435124228)) (node (lf 1581201) (lf 8855301925681393827856) (lf 1581201) (lf 1581201)) (node (lf 135804250415315) (lf 105565330604086) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 1099000919121363032) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 819744752848519196) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 119856968712216) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718605853) (lf 131955086458956) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245789) (lf 1044926379994693644) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 119307280490633) (lf 12215148598) (lf 119307280490633) (lf 119307280490633)) (node (lf 11953940561512599404548) (lf 918820092333621276) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 134155989721284) (lf 1135039055815114848) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326217) (lf 8117540251321749930004) (lf 3326217) (lf 3326217))) (node (node (lf 1564823) (lf 119859854393428) (lf 1564823) (lf 1564823)) (node (lf 13893197967) (lf 113256140750888) (lf 13893197967) (lf 13893197967)) (node (lf 16040911055) (lf 13556768842) (lf 16040911055) (lf 16040911055)) (node (lf 3440961) (lf 127556905664586) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 8560118003799113007142) (lf 1138823)) (node (lf 12953329817) (lf 136352529055840) (lf 12953329817) (lf 12953329817)) (node (lf 50033618214931) (lf 864786791604420654) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 1099000915765919782) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 3539321) (lf 9003056064037875679324) (lf 9887580933094851559428)) (node (lf 31339638579221) (lf 7084252369413516525592) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426865689) (lf 113262180548666) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775325369) (lf 97865662087176) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86321931657363) (lf 100066497314856) (lf 86321931657363) (lf 86321931657363)) (node (lf 16845856923) (lf 85765396955164) (lf 16845856923) (lf 16845856923)) (node (lf 138553297830044) (lf 136354072559706) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105567) (lf 1044953867785797644) (lf 2105567) (lf 2105567))) (node (node (lf 10537361555) (lf 927847087293972544) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489704943750) (lf 100059182432296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500754985) (lf 107764957872140) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375389) (lf 11945787434) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 7969939296925250109496) (lf 4630683653)) (node (lf 1035927981531652258) (lf 702640713149677584) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132995625029) (lf 12885426228) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306044981) (lf 972885278027612228) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 11745239183) (lf 79169333919760) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669491) (lf 1134990677302902808) (lf 135802102669491) (lf 135802102669491)) (node (lf 104575551798932480008470554) (lf 136352327729216) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854496202495295672) (lf 7748515291257270468616) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 12282159251) (lf 918841538044854318) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 85768349843484) (lf 516151) (lf 516151)) (node (lf 876647) (lf 8855401037858544992332) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 118757188632596) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361557) (lf 14362632278) (lf 10537361557) (lf 10537361557)) (node (lf 8634058124478226456770) (lf 864793387331960872) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255283307) (lf 882786897200971796) (lf 8255283307) (lf 8255283307)) (node (lf 3309867) (lf 127555295051826) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 8117513256112264724548) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 1134986279256490000) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400632900) (lf 1135019264605519924) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 122609103372362) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 10939990040) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136309) (lf 7527136356769936703512) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 1135012667535818816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 11945787404) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252200188107210760) (lf 10939433012) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1597507) (lf 113260167282716) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 1117012562409111636) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 7748515297854340235284) (lf 3227907) (lf 3227907))) (node (node (lf 516111) (lf 981896882039767116) (lf 516111) (lf 516111)) (node (lf 12249124504285601153092) (lf 14362001448) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584211051) (lf 1564714) (lf 7584211051) (lf 7584211051)) (node (lf 3424567) (lf 127556503011396) (lf 3424567) (lf 3424567)))) (node (node (node (lf 84122371432583) (lf 3375473) (lf 8117540281008563880010) (lf 84122371432583)) (node (lf 131954281660560) (lf 9664462864) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116164807) (lf 112162400469046) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 1099000919389798492) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7748434236364146507923) (lf 864776894858919964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 138548666662936) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725987057741) (lf 13825212494) (lf 68725987057741) (lf 68725987057741)) (node (lf 17249050869) (lf 972878680487821324) (lf 17249050869) (lf 17249050869))) (node (node (lf 119309428072601) (lf 100066497560630) (lf 119309428072601) (lf 119309428072601)) (node (lf 125358017388738) (lf 963856087936303132) (lf 125358017388738) (lf 125358017388738)) (node (lf 7047274567) (lf 1826879) (lf 7047274567) (lf 7047274567)) (node (lf 3260685) (lf 990873289130475540) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140627507527822) (lf 131954482479188) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092016033906830) (lf 131948912214056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 14966997074) (lf 1974385) (lf 1974385)) (node (lf 3547567) (lf 120960372670546) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 127557845188696) (lf 90117)) (node (lf 6509830173) (lf 117658683703382) (lf 6509830173) (lf 6509830173)) (node (lf 16107815116) (lf 131948912312360) (lf 16107815116) (lf 16107815116)) (node (lf 1657395039200723052) (lf 14764728412) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1138699) (lf 3506545) (lf 1098989367538319434) (lf 1138699)) (node (lf 63225610002451) (lf 918813495263854608) (lf 63225610002451) (lf 63225610002451)) (node (lf 9076798002144061472918) (lf 138550679928886) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943320) (lf 882780298318807048) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 46732801122323) (lf 89620667334684) (lf 46732801122323) (lf 46732801122323)) (node (lf 105565532897432) (lf 927825092565123096) (lf 105565532897432) (lf 105565532897432)) (node (lf 68725718556701) (lf 786516) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 972885277557686284) (lf 1056887) (lf 1056887))) (node (node (lf 7969822186296669536392) (lf 1080971125167358006) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1630279) (lf 1134992876326518812) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 14966390792) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 97867675353126) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3490127) (lf 9002983976757023670310) (lf 1335435)) (node (lf 417827) (lf 684626311687372816) (lf 417827) (lf 417827)) (node (lf 133605092909203) (lf 11677728814) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 1099000916571226162) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797112474236461060) (lf 3416479) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1387172460663054386) (lf 8855139800492854706200) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16644776150) (lf 918836584202731578) (lf 16644776150) (lf 16644776150)) (node (lf 136905641238713) (lf 115457848393736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85771907383428) (lf 1597480) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980123835) (lf 963856087935942684) (lf 16980123835) (lf 16980123835)) (node (lf 778319) (lf 136355548954736) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 127550597431308) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 1080969474624847936) (lf 14698111123) (lf 14698111123)) (node (lf 99740291179273090748661770) (lf 5637570600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282160193960349040680) (lf 120959097602060) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473695) (lf 14764703786) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1105927) (lf 3391835) (lf 972878681830260792) (lf 1105927)) (node (lf 57728185999399) (lf 9664004112) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135158293) (lf 13690830900) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 990900776048754758) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892706439) (lf 107212048072720) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418967) (lf 864774695634239512) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733439131) (lf 918839883542921280) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 972852293551194120) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 107214061436974) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 7084387479601361141788) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 1135019264605683788) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 7231871355800711905300) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832378013) (lf 786499) (lf 14832378013) (lf 14832378013)) (node (lf 1679437) (lf 918839882200645672) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 945837291984273428) (lf 7181262891) (lf 7181262891)) (node (lf 3522863) (lf 111063023042616) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 972885278900027460) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 837748701971038224) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587207) (lf 138546787287092) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 1004423677276291154) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 963877532842246168) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 8855301930079440338968) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057755) (lf 1080969471202164800) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 14093533196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101715094462601) (lf 131954482479156) (lf 101715094462601) (lf 101715094462601)) (node (lf 1614019) (lf 131951865233436) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 981902372954128470) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 9002893894868871446548) (lf 3326211) (lf 3326211))) (node (node (lf 1564833) (lf 981897981551394894) (lf 1564833) (lf 1564833)) (node (lf 120960038027460) (lf 16912449576) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449731119) (lf 14966784056) (lf 7449731119) (lf 7449731119)) (node (lf 3391803) (lf 120959567364166) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 14764834908) (lf 286739)) (node (lf 4362346513) (lf 1135024764781297750) (lf 4362346513) (lf 4362346513)) (node (lf 16107815056) (lf 11677368366) (lf 16107815056) (lf 16107815056)) (node (lf 1974511) (lf 884799) (lf 1974511) (lf 1974511))) (node (node (lf 5033517067) (lf 3309941) (lf 9003002015344788996178) (lf 5033517067)) (node (lf 92487031319406406267060242) (lf 79171280338960) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 66526426882133) (lf 1135007169977679926) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445145505848) (lf 81372987424776) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46731190509573) (lf 89620667432988) (lf 46731190509573) (lf 46731190509573)) (node (lf 1116998273120780440) (lf 1080947480969510936) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 121510733389981) (lf 119861129461846) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007727) (lf 1098986069003108364) (lf 1007727) (lf 1007727))) (node (node (lf 1946378259) (lf 102265520816186) (lf 1946378259) (lf 1946378259)) (node (lf 12027736550504384708614) (lf 9298140883638609985564) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 990866691188293640) (lf 16577781959) (lf 16577781959)) (node (lf 3195157) (lf 111061815083046) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 7969876246530466807864) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 7895891089861657165840) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089988771729391762) (lf 7896134300734210031662) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 972882535221231672) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 3359103) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 864774695634141208) (lf 1499191) (lf 1499191)) (node (lf 136354006220952) (lf 112163071557696) (lf 136354006220952) (lf 136354006220952)) (node (lf 141303956054201) (lf 9127690248) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3691192343) (lf 13087014952) (lf 3691192343) (lf 3691192343)) (node (lf 1581213) (lf 783712100559470620) (lf 1581213) (lf 1581213)) (node (lf 53332555800609) (lf 927853679867445324) (lf 53332555800609) (lf 53332555800609)) (node (lf 1958111) (lf 9932455956) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 1135012667535679552) (lf 1286173) (lf 1286173)) (node (lf 113813212455051) (lf 131948911951912) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465828) (lf 134155384815628) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309863) (lf 101167015591986) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 9003002001051137835064) (lf 4764852231)) (node (lf 1333122668064743462) (lf 1116971880478474256) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 64327403610181) (lf 786484) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028069) (lf 1004418179181199434) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9346855575561) (lf 89619862126608) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 1080947480969248792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 927847081992372288) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 909808493555515404) (lf 16980599027) (lf 16980599027))) (node (node (lf 48929945329673) (lf 102265520603188) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705568800) (lf 7527136358968959959068) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990887) (lf 981897974907617358) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 972858889278406676) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 16644595832) (lf 270351) (lf 270351)) (node (lf 59929625469003) (lf 105559559241768) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930667) (lf 990873288258060308) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326259) (lf 127555697705016) (lf 3326259) (lf 3326259)))) (node (node (node (lf 22541129293829) (lf 3309929) (lf 9003002007648207601732) (lf 22541129293829)) (node (lf 12953444497) (lf 7896071233846752313360) (lf 12953444497) (lf 12953444497)) (node (lf 103367511432038939215151126) (lf 138546787385396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 990910671653404760) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 878297595318222876) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023605) (lf 113259898847256) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294557) (lf 117661435084876) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227553884) (lf 884748) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 101715631349909) (lf 138551552344116) (lf 101715631349909) (lf 101715631349909)) (node (lf 1613893) (lf 918820091528314908) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1080983764853325914) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 8117513229723985657876) (lf 3227913) (lf 3227913))) (node (node (lf 1564827) (lf 117658683621460) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339913230) (lf 112156629106728) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194287) (lf 13289119814) (lf 16175194287) (lf 16175194287)) (node (lf 3350935) (lf 115462277578826) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 16375513196) (lf 1204357)) (node (lf 10805813393) (lf 131952334995552) (lf 10805813393) (lf 10805813393)) (node (lf 63228026200147) (lf 102266258800686) (lf 63228026200147) (lf 63228026200147)) (node (lf 1990771) (lf 16376127604) (lf 1990771) (lf 1990771))) (node (node (lf 42333143932939) (lf 3408249) (lf 1044953868054364248) (lf 42333143932939)) (node (lf 1089971177395601554) (lf 981863890047156240) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526426882073) (lf 7527136375461634375738) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775554745) (lf 9002677715489687502856) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840614172431630340) (lf 10939170856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957843482) (lf 9298122867041077215256) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510666272924) (lf 138552827412566) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105595) (lf 1098989367538040844) (lf 2105595) (lf 2105595))) (node (node (lf 6107127827) (lf 12885450816) (lf 6107127827) (lf 6107127827)) (node (lf 963883583311200390) (lf 11677319208) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 778252) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 127554489745446) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 8117459206319666413624) (lf 4630585349)) (node (lf 100617059360903) (lf 7084252365015470014480) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933972369477) (lf 1135002771931267118) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867093) (lf 1004413780731969604) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301985295) (lf 117660831105059) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 963853888912687128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978123) (lf 119859653066816) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812229816) (lf 7231952413996934955016) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10268893319) (lf 878301994572759086) (lf 10268893319) (lf 10268893319)) (node (lf 138551351525532) (lf 10469408796) (lf 138551351525532) (lf 138551351525532)) (node (lf 12987084341976450695200) (lf 1135019264605585484) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 108861583835156) (lf 8658067577) (lf 8658067577))) (node (node (lf 10477894764999764770828) (lf 688163) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 129207314800843) (lf 100061195714600) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549880550) (lf 1004393986301149204) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506473) (lf 115460666966066) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 909834884116725828) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 79170474770448) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132995510293) (lf 112155823800372) (lf 51132995510293) (lf 51132995510293)) (node (lf 136355885498596) (lf 1004423676739420234) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1224996691971768328) (lf 107212584681496) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953558581) (lf 7896026202248525037592) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675210) (lf 981890277923520576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 1098959680723648524) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054144109948558278664) (lf 112163272884276) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1581217) (lf 8855301932278463594524) (lf 1581217) (lf 1581217)) (node (lf 1925315) (lf 1117010363385823316) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 8117396136133673811988) (lf 3187075) (lf 3187075))) (node (node (lf 778267) (lf 112163272949836) (lf 778267) (lf 778267)) (node (lf 51132458639373) (lf 13690830888) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429734148749317144652) (lf 1099000914557960212) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3506485) (lf 115461874925636) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740061028098481635332) (lf 3309933) (lf 9002956972751445442630) (lf 9740061028098481635332)) (node (lf 1974465) (lf 9298023783451228373008) (lf 1974465) (lf 1974465)) (node (lf 119311441748119) (lf 7527136373262611120182) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 120959097733212) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 878301993364799516) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 10201333784) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555767885) (lf 136353133035596) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599029) (lf 1044932977064558604) (lf 16980599029) (lf 16980599029))) (node (node (lf 119309428007061) (lf 13087719478) (lf 119309428007061) (lf 119309428007061)) (node (lf 11953940565910645915652) (lf 9298077833243826683932) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 1135043453861691488) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 972858890620960788) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 6443139107) (lf 1826967) (lf 1826967)) (node (lf 16040714439) (lf 117653516222504) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 14966931530) (lf 16040911023) (lf 16040911023)) (node (lf 3473729) (lf 13556875338) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 7748515307749944885286) (lf 1204359)) (node (lf 12953329809) (lf 138549404860512) (lf 12953329809) (lf 12953329809)) (node (lf 102158438020456222141603906) (lf 864786792409727022) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 122610042732586) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 1098999263142969436) (lf 81000833945388945089052676)) (node (lf 64325255864371) (lf 85772107743256) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526963769369) (lf 12482936890) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956283625) (lf 101164197019656) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86321931657349) (lf 107214597963816) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001260109979) (lf 864776894657396764) (lf 138001260109979) (lf 138001260109979)) (node (lf 1826911) (lf 138553095848026) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 118754504278028) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 105558753935395) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 102258474123304) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 122608700391436) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 12348489770) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 8117513249515194957880) (lf 10000343173)) (node (lf 1035923583015338118) (lf 8855139796094808195088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327672045651) (lf 918839882200645684) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305913909) (lf 990899676537126980) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892722831) (lf 107212047810576) (lf 13892722831) (lf 13892722831)) (node (lf 101717107859607) (lf 7084333434206809341976) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 138551351017536) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 8117450172732132589576) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 927848737299611694) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 1080949679992504348) (lf 516143) (lf 516143)) (node (lf 942187) (lf 981896875395989580) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 120956211920916) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230805) (lf 14362894422) (lf 121506572230805) (lf 121506572230805)) (node (lf 8043708269824413548682) (lf 12482723880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742795) (lf 1004410478975811604) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 11946262578) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 8560235113882099269700) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 819734303461523472) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762089264516544363790356) (lf 113256140750900) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147495) (lf 1099000918181838922) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187977) (lf 13087473688) (lf 1187977) (lf 1187977)) (node (lf 35737953558569) (lf 864774696976515096) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 9298122889031309770816) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 12348489740) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252200188107194376) (lf 13086916660) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 565315) (lf 10469670940) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1135026961187029076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 7969876226739257507860) (lf 3260675) (lf 3260675))) (node (node (lf 86441664369572614215221262) (lf 112163273048140) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13758980293) (lf 14630469672) (lf 13758980293) (lf 13758980293)) (node (lf 7584211047) (lf 1826858) (lf 7584211047) (lf 7584211047)) (node (lf 3473719) (lf 13154222148) (lf 3473719) (lf 3473719)))) (node (node (node (lf 684626317392527492) (lf 3408241) (lf 972888577434910794) (lf 684626317392527492)) (node (lf 1466419) (lf 131951059927056) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 12214501430) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122665) (lf 134155384815724) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1220629) (lf 10469531676) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 918817892505059352) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332555702301) (lf 136353267253326) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050845) (lf 990893079265738764) (lf 17249050845) (lf 17249050845))) (node (node (lf 119309428007049) (lf 107214598209590) (lf 119309428007049) (lf 119309428007049)) (node (lf 112163408068740) (lf 981870486714220572) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047274535) (lf 122610311200831) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 9003001981259928535060) (lf 3293453) (lf 3293453))) (node (node (lf 1318945) (lf 136350381572180) (lf 1318945) (lf 1318945)) (node (lf 16174932173) (lf 138546787287080) (lf 16174932173) (lf 16174932173)) (node (lf 62129856946281) (lf 14497079384) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178821) (lf 127557442535506) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 14496399448) (lf 155653)) (node (lf 2214797329) (lf 117660831187030) (lf 2214797329) (lf 2214797329)) (node (lf 13826097296) (lf 136347495694376) (lf 13826097296) (lf 13826097296)) (node (lf 1657395039200723048) (lf 14967079004) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 2885787659) (lf 3539313) (lf 8117540285406610391122) (lf 2885787659)) (node (lf 63225878437907) (lf 927820693713305616) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798001593970114710) (lf 918834385179476022) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 990866690986311688) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29139004497941) (lf 107212853379100) (lf 29139004497941) (lf 29139004497941)) (node (lf 136352328261814) (lf 963853888913047576) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718491165) (lf 16107044948) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 990899676335603724) (lf 1056879) (lf 1056879))) (node (node (lf 7969822190145161576584) (lf 1135007172595253302) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 47834057990151) (lf 8043744272225569259548) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 1004403881100640264) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 101166210285606) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3539279) (lf 1098997064119549994) (lf 1597579)) (node (lf 1368227) (lf 7084234350616960499728) (lf 1368227) (lf 1368227)) (node (lf 133605361344659) (lf 138550143057966) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 1004410481391730744) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 11363716797751741530132) (lf 83566373699608) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564376728) (lf 102261024522298) (lf 14564376728) (lf 14564376728)) (node (lf 136905641107641) (lf 118756383326216) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85772108734596) (lf 117660831105064) (lf 85772108734596) (lf 85772108734596)) (node (lf 1532061) (lf 981870486713860124) (lf 1532061) (lf 1532061)) (node (lf 1827035) (lf 138554572243056) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 1099005860212703244) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 1116998271643877440) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233316286277107722) (lf 117653515960360) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13282196222757368004648) (lf 122610311200780) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490079) (lf 15570108458) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 9002983986652628320312) (lf 2617319431)) (node (lf 57727112241161) (lf 918813493921382416) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133264076869) (lf 688180) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434676543674628493180980) (lf 1004423676470984774) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892968591) (lf 963859940119330832) (lf 13892968591) (lf 13892968591)) (node (lf 135801968320663) (lf 10200973336) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139083) (lf 8855355995265201438784) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332443) (lf 990866692060708872) (lf 8255332443) (lf 8255332443))) (node (node (lf 13745439023113) (lf 1080971124630487086) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 102265050841116) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 113256140800078) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 7748380189865518874644) (lf 8657838145) (lf 8657838145))) (node (node (lf 14832345237) (lf 1597536) (lf 14832345237) (lf 14832345237)) (node (lf 51132458688581) (lf 927847081589604392) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 1004418175557320724) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 115461069619256) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3342691) (lf 9002983993249698086980) (lf 1122313)) (node (lf 1581231) (lf 105562780467216) (lf 1581231) (lf 1581231)) (node (lf 48934106587159) (lf 117654187327540) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130803) (lf 115455969452114) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 89620398997528) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 9150449835259330035736) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555816989) (lf 1135012667535917120) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 14496235532) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 119307280507017) (lf 138546787024931) (lf 119307280507017) (lf 119307280507017)) (node (lf 1630403) (lf 136349911810076) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 9150566962934502342742) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 8117477200926966628372) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 113262784675918) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 112155823800360) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 13154902084) (lf 16175194347) (lf 16175194347)) (node (lf 3440955) (lf 127556637229126) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 134155183489116) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 119857706958938) (lf 6509830161) (lf 6509830161)) (node (lf 16107798672) (lf 95663954493486) (lf 16107798672) (lf 16107798672)) (node (lf 17248952553) (lf 1564780) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624270987) (lf 3342709) (lf 1044950569519480914) (lf 13624270987)) (node (lf 133603213631667) (lf 1116971880478834704) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106603545) (lf 981884780768084022) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643749955257345633878072) (lf 7231790284410349322248) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46732801187861) (lf 107212853477404) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261784) (lf 1134990677303263256) (lf 136352328261784) (lf 136352328261784)) (node (lf 139103053766813) (lf 14362083414) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 972888576092618764) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 102265520914490) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 1134992876326617116) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 1004423672310235144) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 115459861659686) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3277139) (lf 8117450199120411656248) (lf 1089541)) (node (lf 25841275035655) (lf 684626314640162832) (lf 25841275035655) (lf 25841275035655)) (node (lf 1089990970752647314) (lf 8043708253324154880046) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9224480056519836713138) (lf 1004421476508172344) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 3383707) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796967) (lf 10200875032) (lf 31339772796967) (lf 31339772796967)) (node (lf 16644776088) (lf 113262583201856) (lf 16644776088) (lf 16644776088)) (node (lf 136904835801273) (lf 134149546344456) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5838675991) (lf 131954482479144) (lf 5838675991) (lf 5838675991)) (node (lf 2072769) (lf 95667980976156) (lf 2072769) (lf 2072769)) (node (lf 12987084341976450695256) (lf 963882476215369804) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1958079) (lf 97866467393556) (lf 1958079) (lf 1958079))) (node (node (lf 15944730714125) (lf 13690830883) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314784459) (lf 138546787024936) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621465828) (lf 12819005460) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326247) (lf 107764085456946) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 1044936275868319800) (lf 4764917767)) (node (lf 10920940896786378440712) (lf 783705503489703952) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48933972254741) (lf 16107044916) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135043461982863588) (lf 972888576562495562) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224988445433233416) (lf 107212048171024) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651826838) (lf 7084369463003828371480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 927847082797678656) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 990873288056143884) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846101) (lf 105564055535668) (lf 48932092846101) (lf 48932092846101)) (node (lf 1441222253865320480) (lf 864776895999770652) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892547) (lf 1135020364117311566) (lf 1892547) (lf 1892547)) (node (lf 17249018049) (lf 7231952420594004721684) (lf 17249018049) (lf 17249018049))) (node (node (lf 778273) (lf 16913031292) (lf 778273) (lf 778273)) (node (lf 51132458688525) (lf 1080969471201902632) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792478797) (lf 1004423673115541524) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375413) (lf 12348915768) (lf 3375413) (lf 3375413)))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 1044942872938086468) (lf 22541666230281)) (node (lf 16174817455) (lf 8043645186436697161744) (lf 16174817455) (lf 16174817455)) (node (lf 103367511432038939215052822) (lf 102266795671606) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 1004423677678944344) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 89620667072540) (lf 14161191059) (lf 14161191059)) (node (lf 31339638497305) (lf 10201235480) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605901) (lf 119860458373196) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675347548) (lf 16375513100) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 119307817394325) (lf 837769597188259894) (lf 119307817394325) (lf 119307817394325)) (node (lf 11953940565911115702338) (lf 7896125283639350624284) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638241477) (lf 1117012562409160794) (lf 15638241477) (lf 15638241477)) (node (lf 3260681) (lf 8560235087493820203028) (lf 3260681) (lf 3260681))) (node (node (lf 1826971) (lf 117660831105108) (lf 1826971) (lf 1826971)) (node (lf 13893198023) (lf 1117004865827602472) (lf 13893198023) (lf 13893198023)) (node (lf 16040943823) (lf 14966898758) (lf 16040943823) (lf 16040943823)) (node (lf 3375425) (lf 118760812511306) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 9002812839971183280166) (lf 1335429)) (node (lf 12953329821) (lf 131954482479200) (lf 12953329821) (lf 12953329821)) (node (lf 50033483997203) (lf 7600896323561772761134) (lf 50033483997203) (lf 50033483997203)) (node (lf 7852679251) (lf 16375513183) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559941) (lf 3424633) (lf 1098997064119713880) (lf 15944059559941)) (node (lf 1089973376418857106) (lf 1116971880478933008) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526963769429) (lf 8043645209526441345082) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456473) (lf 91268592222216) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 83418980840616371454885892) (lf 4496719912) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550824091) (lf 981868288093667352) (lf 12550824091) (lf 12550824091)) (node (lf 138553297944732) (lf 14630518874) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105591) (lf 990907372917112844) (lf 2105591) (lf 2105591))) (node (node (lf 6107127819) (lf 13087801408) (lf 6107127819) (lf 6107127819)) (node (lf 1035941177349128326) (lf 95663149137960) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 1826828) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473689) (lf 11140956198) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 8117477220718175928376) (lf 1409392645)) (node (lf 127005875364007) (lf 85771570872336) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327403610195) (lf 12214255668) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867061) (lf 945863680263340100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956875) (lf 878287698908119056) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957927) (lf 83569326489624) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694859) (lf 12885688384) (lf 67626072694859) (lf 67626072694859)) (node (lf 9187586568371679461560) (lf 7969822176946659196936) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12282175639) (lf 11678277678) (lf 12282175639) (lf 12282175639)) (node (lf 532543) (lf 918820090991247388) (lf 532543) (lf 532543)) (node (lf 12987084341976450662432) (lf 8043744298613848326220) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067569) (lf 111060607123476) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164982626875818004) (lf 1335380) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 120410416439435) (lf 100062001020968) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355549880548) (lf 1004400583371014164) (lf 136355549880548) (lf 136355549880548)) (node (lf 3162411) (lf 118759201898546) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 9002920942854914785348) (lf 11208302727)) (node (lf 90068884532267569981440010) (lf 963849490866274320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 64327672045589) (lf 981896874993221684) (lf 64327672045589) (lf 64327672045589)) (node (lf 138554908754148) (lf 111063493083210) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956873) (lf 878301993096364056) (lf 9731956873) (lf 9731956873)) (node (lf 31339772813353) (lf 837753099212242968) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191345281055680184474) (lf 105559559405632) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 11140382732) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107210772) (lf 113260637044788) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105537) (lf 9298023790048298139676) (lf 2105537) (lf 2105537)) (node (lf 1925283) (lf 1135024762163740756) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 9002839851673342902292) (lf 3195139) (lf 3195139))) (node (node (lf 188431) (lf 963882476215304227) (lf 188431) (lf 188431)) (node (lf 59928551661581) (lf 13825065000) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845590604) (lf 12819152934) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3359031) (lf 118760409858116) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061028098951421958) (lf 3342701) (lf 8117513259410799607882) (lf 9740061028098951421958)) (node (lf 1974417) (lf 112159850332176) (lf 1974417) (lf 1974417)) (node (lf 135804250415303) (lf 864791189650931766) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 120953527591004) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 837759151358033948) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 131951596797976) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057749) (lf 138552156323916) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599005) (lf 882806686598234124) (lf 16980599005) (lf 16980599005))) (node (node (lf 101715631349897) (lf 918841538581725238) (lf 101715631349897) (lf 101715631349897)) (node (lf 97926681115943859833552900) (lf 7896134290838605381660) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 9298276037806919712880) (lf 7449944167) (lf 7449944167)) (node (lf 3195149) (lf 9002983966861419020308) (lf 3195149) (lf 3195149))) (node (node (lf 1564815) (lf 10939531348) (lf 1564815) (lf 1564815)) (node (lf 13893165199) (lf 119852807913512) (lf 13893165199) (lf 13893165199)) (node (lf 16040714415) (lf 14094426194) (lf 16040714415) (lf 16040714415)) (node (lf 3506497) (lf 134153975529546) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 7969876236634862157862) (lf 1335431)) (node (lf 864779649611399312) (lf 1117024662070427760) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 102157552558725185994768402) (lf 9298023799943902789678) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 1004418177570586674) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987412501) (lf 702645110390882328) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691792317210438565912) (lf 12483035194) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141303956283609) (lf 107761266884616) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 702645114753925252) (lf 105564055535656) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1126004372998078618) (lf 10469310492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794719) (lf 16107044960) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 1098997064119549964) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 105564055699520) (lf 12550643867) (lf 12550643867)) (node (lf 50033081294923) (lf 105557411659816) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454227497) (lf 122609103093772) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490077) (lf 13153894442) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 945857084065988664) (lf 13221568645)) (node (lf 1035927981061849222) (lf 79168327188496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132995624981) (lf 105558753935412) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329169461) (lf 1004423676336767044) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222795) (lf 819744752043212816) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 95667712540696) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 918839882737614912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 882780301003620360) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159239) (lf 107214061338670) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 1134992876326256668) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 9298140910026889052236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 127553281785876) (lf 8658034785) (lf 8658034785))) (node (node (lf 14832345243) (lf 14631329882) (lf 14832345243) (lf 14832345243)) (node (lf 8634004080183119200394) (lf 102260219002920) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 1004411578487455764) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 134152364916786) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 9002956971651933814852) (lf 11208417415)) (node (lf 11745419407) (lf 7084387473004291375120) (lf 11745419407) (lf 11745419407)) (node (lf 102762974726246480931749908) (lf 119852807913524) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147479) (lf 972892974609006674) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319057) (lf 918823944382414872) (lf 1319057) (lf 1319057)) (node (lf 35737953558553) (lf 7896071238244798824472) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 981890278326222912) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 13153894412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84122774184073) (lf 117658683621428) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 117658213859356) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 136347495694420) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 8117450179329202356244) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 1080976073842098252) (lf 1319067) (lf 1319067)) (node (lf 14832738507) (lf 786472) (lf 14832738507) (lf 14832738507)) (node (lf 7584211023) (lf 12819251250) (lf 7584211023) (lf 7584211023)) (node (lf 3506487) (lf 134153572876356) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79174032212100) (lf 3441009) (lf 9002983996548232970314) (lf 79174032212100)) (node (lf 32439284441139) (lf 136349106503696) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061571270) (lf 12214599734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077785) (lf 9126903816) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29138736029715) (lf 13087506460) (lf 29138736029715) (lf 29138736029715)) (node (lf 136902151184567) (lf 7896125281440327368728) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057693) (lf 138552290541646) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549853) (lf 1044936275599491084) (lf 16980549853) (lf 16980549853))) (node (node (lf 6789122479188201341064) (lf 100066497658934) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1026932878448541828) (lf 85768350105628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 105012487356424) (lf 6912794663) (lf 6912794663)) (node (lf 3326221) (lf 9003056024455457079316) (lf 3326221) (lf 3326221))) (node (node (lf 2214830105) (lf 136352529055828) (lf 2214830105) (lf 2214830105)) (node (lf 13893214353) (lf 117654187327528) (lf 13893214353) (lf 13893214353)) (node (lf 70926084186217) (lf 14496292952) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195205) (lf 14093746258) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 134154915053656) (lf 155655)) (node (lf 4362346521) (lf 1080981571400237142) (lf 4362346521) (lf 4362346521)) (node (lf 131955221430416) (lf 138546787385384) (lf 131955221430416) (lf 131955221430416)) (node (lf 1657395039200706664) (lf 15570821224) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033271307) (lf 3178869) (lf 9002984000946279481426) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 927820694518611984) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777753) (lf 918834385984782390) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 1044909887320064008) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46731190542357) (lf 963877533110681628) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116998273120780440) (lf 981868287690965016) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 105181121517887267174711324) (lf 16643981396) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1056863) (lf 1044942872669356044) (lf 1056863) (lf 1056863))) (node (node (lf 7969822190145161560200) (lf 864793393975787578) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12027664488512300269574) (lf 963856088607408156) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 882810539452432392) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 107763280150566) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3162451) (lf 7453367412465659838520) (lf 1335443)) (node (lf 1466531) (lf 83572547584016) (lf 1466531) (lf 1466531)) (node (lf 1089990970954113218) (lf 918829987938271278) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 1004413779926663224) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 3506557) (lf 1140973579) (lf 1140973579)) (node (lf 1387172460461703188) (lf 819738698689347608) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136354006220952) (lf 1135009369000935482) (lf 136354006220952) (lf 136354006220952)) (node (lf 141303956185305) (lf 120955406614536) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1237015) (lf 119859854393384) (lf 1237015) (lf 1237015)) (node (lf 2072763) (lf 85768349745180) (lf 2072763) (lf 2072763)) (node (lf 1827031) (lf 138555109113976) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 134148204101644) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 1135012667535654947) (lf 14698373275) (lf 14698373275)) (node (lf 120410416455883) (lf 119852807651368) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803303) (lf 12818677772) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 884778) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 8560280143281303289912) (lf 4764803079)) (node (lf 57728185999369) (lf 79170474672144) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672078421) (lf 14362001460) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676557187076642734132) (lf 1099000917913403462) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7600842263877932630150) (lf 963877532305375248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010591510958326464662) (lf 83568521281560) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 9150503900445091135552) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332411) (lf 9932275724) (lf 8255332411) (lf 8255332411))) (node (node (lf 48929945346057) (lf 100066497314868) (lf 48929945346057) (lf 48929945346057)) (node (lf 1441187619047669792) (lf 837755298235498524) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1876131) (lf 1117005965339295822) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 7969741118750436147220) (lf 17249050873) (lf 17249050873))) (node (node (lf 990879889489084564) (lf 16107724912) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 59928551710789) (lf 105558753935400) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250187) (lf 972858889748545556) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 118759604551736) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541129293831) (lf 3178857) (lf 8560280149878373056580) (lf 22541129293831)) (node (lf 1433745) (lf 7527136352371890192400) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215151174) (lf 119853210615860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 122609640243282) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1116999920173121560) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 9298023787849274884120) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398294605) (lf 9298239982621621616704) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020102025499227619436) (lf 14764703756) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 119309428007063) (lf 138549404860468) (lf 119309428007063) (lf 119309428007063)) (node (lf 1663171) (lf 138548935098396) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 9298140915524447191126) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 909808495837659156) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 1080977173353726030) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 963882476215304232) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 13154115652) (lf 16175194343) (lf 16175194343)) (node (lf 3506491) (lf 13288439878) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 15570141288) (lf 1106053)) (node (lf 6510092321) (lf 119859854442586) (lf 6510092321) (lf 6510092321)) (node (lf 1728595) (lf 1135002771930906670) (lf 1728595) (lf 1728595)) (node (lf 1974505) (lf 884831) (lf 1974505) (lf 1974505))) (node (node (lf 13624369291) (lf 3252619) (lf 990910672525819992) (lf 13624369291)) (node (lf 837769598262853778) (lf 963849491537641488) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769431) (lf 1135007169977778230) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775554793) (lf 7748299118475156291592) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 83418980732527781374738436) (lf 1080971123422527516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1531963) (lf 8043744270026546003992) (lf 1531963) (lf 1531963)) (node (lf 139103053652125) (lf 131955757547606) (lf 139103053652125) (lf 139103053652125)) (node (lf 974959) (lf 990902974870536204) (lf 974959) (lf 974959))) (node (node (lf 6107144219) (lf 12885426211) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 95661001654312) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 122605478772748) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 118758396592166) (lf 3293461) (lf 3293461)))) (node (node (node (lf 872488965) (lf 3293523) (lf 882806689282687032) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 702640709391581200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206034056095482002) (lf 927837187193028654) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 1099000916973879352) (lf 2007157) (lf 2007157))) (node (node (lf 3154239499) (lf 3408255) (lf 3154239499) (lf 3154239499)) (node (lf 93694038668630720082395158) (lf 918817891967893528) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 12885590080) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360920) (lf 7748434226463977652232) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5838921751) (lf 136352529055784) (lf 5838921751) (lf 5838921751)) (node (lf 16980123805) (lf 783712103512260636) (lf 16980123805) (lf 16980123805)) (node (lf 12986944728738600517664) (lf 981896874993287244) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445859000902036996286) (lf 101165002326036) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 18143888187405) (lf 13691543628) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410282221707) (lf 864791188308672552) (lf 120410282221707) (lf 120410282221707)) (node (lf 131957033582820) (lf 9932890132) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424553) (lf 108863597101106) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 7969903274725300846660) (lf 4765048839)) (node (lf 1333122668064743432) (lf 819734300642934800) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 64327403610133) (lf 16643981364) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135043461982863588) (lf 1004421477716131914) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784716) (lf 1116982327450206224) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653868811560468630) (lf 100065759117336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 9298086860234290741312) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 1044916484389896204) (lf 16980599003) (lf 16980599003))) (node (node (lf 48930482233353) (lf 1335348) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581241) (lf 8043645193033766928412) (lf 1581241) (lf 1581241)) (node (lf 1892515) (lf 981902372551442516) (lf 1892515) (lf 1892515)) (node (lf 1157563659344281792) (lf 7748461254658811691028) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 221207) (lf 927853686511222860) (lf 221207) (lf 221207)) (node (lf 59928551710733) (lf 1116998268757737512) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 81371108990996) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391797) (lf 134152767569976) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9739988966106397196292) (lf 3195245) (lf 9003056050843736145988) (lf 9739988966106397196292)) (node (lf 16174669969) (lf 864770299735310352) (lf 16174669969) (lf 16174669969)) (node (lf 119311441748167) (lf 7527109351664846848054) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 122610042896472) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 107212853116956) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119913) (lf 117657945423896) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398229021) (lf 13690994764) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025498824900700) (lf 828753594659684364) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 101715094446217) (lf 864791194952532022) (lf 101715094446217) (lf 101715094446217)) (node (lf 11953868503918561476612) (lf 8043699236229295472668) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443547845) (lf 1135026961187078234) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 9002956945263654748180) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 119857706909780) (lf 1237135) (lf 1237135)) (node (lf 16040714443) (lf 1135019264605519912) (lf 16040714443) (lf 16040714443)) (node (lf 16040943791) (lf 13557555274) (lf 16040943791) (lf 16040943791)) (node (lf 3408193) (lf 120959835799626) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 7969822193439333613606) (lf 1597573)) (node (lf 10805780625) (lf 136350381572192) (lf 10805780625) (lf 10805780625)) (node (lf 63228026216531) (lf 105564793733166) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 16376389748) (lf 7852679219) (lf 7852679219))) (node (node (lf 42333143965709) (lf 3449251) (lf 1044956067077619804) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 702645107438092312) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287332377) (lf 112162668904506) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775456441) (lf 9127149576) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 83418980840616371656237060) (lf 13086654504) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16845856947) (lf 1080947480969609240) (lf 16845856947) (lf 16845856947)) (node (lf 1135028616763637916) (lf 131956025983066) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105583) (lf 990910671452045324) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 918839888039215168) (lf 6107389979) (lf 6107389979)) (node (lf 1035945575395639430) (lf 95663954444328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454243881) (lf 122607894986764) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490073) (lf 134151559610406) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 909828287046959160) (lf 4630618117)) (node (lf 819750800901554310) (lf 702640712344371216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933972369429) (lf 100061195714612) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528306045013) (lf 1004418178778546244) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9731956871) (lf 89619861766160) (lf 9731956871) (lf 9731956871)) (node (lf 101717107957911) (lf 1080947480969150488) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 131954281152576) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302006923448) (lf 8117396129536604045320) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14429659287) (lf 13087653934) (lf 14429659287) (lf 14429659287)) (node (lf 516155) (lf 85767544537116) (lf 516155) (lf 516155)) (node (lf 942181) (lf 963882476886474828) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 115458653700116) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164982626875817996) (lf 1597524) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 129206509461643) (lf 1116992771199516712) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925227) (lf 1004403881905946644) (lf 1925227) (lf 1925227)) (node (lf 3260715) (lf 120958225186866) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 7969939303522319876164) (lf 13355786375)) (node (lf 1433647) (lf 79171280076816) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 112156629106740) (lf 64327135043605) (lf 64327135043605)) (node (lf 138555110105316) (lf 111057922941002) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1187983) (lf 864780748853870616) (lf 1187983) (lf 1187983)) (node (lf 31339772813337) (lf 105563317338136) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675162) (lf 1116998268757901376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 344076) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252196339615170568) (lf 113262784528436) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953526433) (lf 112160655638556) (lf 12953526433) (lf 12953526433)) (node (lf 1990851) (lf 119853210615892) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 7453367392674450538516) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 963882483530252364) (lf 778263) (lf 778263)) (node (lf 59929625468941) (lf 688168) (lf 59929625468941) (lf 59929625468941)) (node (lf 1957999) (lf 14966636582) (lf 1957999) (lf 1957999)) (node (lf 3408183) (lf 120959433146436) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740061028098951421956) (lf 3285391) (lf 9002956974950468698186) (lf 9740061028098951421956)) (node (lf 16174817425) (lf 9664364560) (lf 16174817425) (lf 16174817425)) (node (lf 119311441649815) (lf 9150449851752004452406) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 122610311331932) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 864780749122306076) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 136349643374616) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555767837) (lf 13825114190) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 909828284765110284) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 119307817394313) (lf 927848737836482614) (lf 119307817394313) (lf 119307817394313)) (node (lf 125907840311429) (lf 927827291588378652) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986815079) (lf 122605479125012) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 8560280123490093989908) (lf 3244301) (lf 3244301))) (node (node (lf 1826959) (lf 13087014996) (lf 1826959) (lf 1826959)) (node (lf 16040714383) (lf 6443139112) (lf 16040714383) (lf 16040714383)) (node (lf 8855513644349823500462) (lf 14093639762) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3522881) (lf 118761349382226) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 9002893904764476096550) (lf 1597575)) (node (lf 319523) (lf 1135043458626453624) (lf 319523) (lf 319523)) (node (lf 102158438002440724053245970) (lf 112161863598126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 1004421476105519154) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797112474236461066) (lf 3375485) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64325255864341) (lf 7895909108658213191704) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691900403601495457816) (lf 131953878499386) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 141303956283577) (lf 108860778528776) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85772108734610) (lf 107215269134376) (lf 85772108734610) (lf 85772108734610)) (node (lf 1581243) (lf 918820090991149084) (lf 1581243) (lf 1581243)) (node (lf 778331) (lf 16643981408) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 1044956066809085964) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 963875884313002048) (lf 14698127515) (lf 14698127515)) (node (lf 58829979639883) (lf 426024) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642281) (lf 122609640030220) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 13288128554) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 9002956965054864048184) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 819734300642836496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158341) (lf 105559559241780) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582389332) (lf 107759388057668) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 7895990173451506008088) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 7896125303430559924288) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 9002893888271801679880) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642887) (lf 963877534318641198) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 100066027552796) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 1080976068271931468) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 9932996628) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813397) (lf 786467) (lf 10805813397) (lf 10805813397)) (node (lf 8634058123378647646346) (lf 102261024309288) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960523) (lf 909808494965243924) (lf 7449960523) (lf 7449960523)) (node (lf 3457327) (lf 107764488110136) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 8117540277710028996676) (lf 13355901063)) (node (lf 16040452263) (lf 102264245534736) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 6443139124) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 1004421478253002834) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 918841536568459288) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 8043645190834743672856) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 8855419045659984740416) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072701) (lf 13288128524) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462613) (lf 117660831105076) (lf 101715094462613) (lf 101715094462613)) (node (lf 614467) (lf 119857237147676) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 138546787385428) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 8560172037099036901396) (lf 3293443) (lf 3293443))) (node (node (lf 1319063) (lf 113262784577614) (lf 1319063) (lf 1319063)) (node (lf 121509793849541) (lf 16107044904) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584210991) (lf 14966734898) (lf 7584210991) (lf 7584210991)) (node (lf 3522871) (lf 111063962566726) (lf 3522871) (lf 3522871)))) (node (node (node (lf 83572548509830) (lf 3457393) (lf 990902975944425546) (lf 83572548509830)) (node (lf 32439150206995) (lf 138548129792016) (lf 32439150206995) (lf 32439150206995)) (node (lf 8191327264458147414166) (lf 131953610063926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077753) (lf 747672307484426248) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29139004465171) (lf 918841536836894748) (lf 29139004465171) (lf 29139004465171)) (node (lf 136901614297241) (lf 918817893310365720) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718556749) (lf 14362001492) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153060609606975708) (lf 101162317971468) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7969714099905612644488) (lf 107214598307894) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125357547602052) (lf 1080949679992766492) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040927463) (lf 1004384089891045384) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 1098959680724369428) (lf 3375377) (lf 3375377))) (node (node (lf 2214830097) (lf 138551552344148) (lf 2214830097) (lf 2214830097)) (node (lf 16174932113) (lf 1117010363385823272) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242088) (lf 14967046232) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227973) (lf 134154512400466) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p31360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112c7ac4f479e8e110c21f8f5a9e8f3da422b905685bb3d1c80d8aad05ba2ec280dc2f322e93d1e56b8c7105c22f02215c36908553d0e7a1901d08ae3d1a7a1c44f08963d0a7a2d1bb1e8a115c80d51bb888610fc7a151b989ee464a8dbc18d036946d62219058a0b7115c221905aa3671cf429091ad0822210442188ad1146213441b914b039211aa8d8c73d092a13dc56691af840621640da879f8ff21e7a8c9c20f232546b60cb86c9082212ea8d5c21702f945e68bc8fd31e6210f47eb45358a3a14d28d4c49509162ff21bfc03d06fd469e29384a2a34b179c2f2855aa3470d0409a82c6a343214444ac89711292b3628e820309ee14c2553cacd23422aac16f8aa6a3430bdc1728bae959b0be417182f51599467e48f9193125546762c285ac9e270f1c1ea8f12a3373d8c832843720b946667bd906b0882422a8cbc7150e3a1bfa810c35b0072044c8a88372885718ac2154f499e924084220901e885703dc215519595ee01b453e51938a3a1d142989119069912e60c78411097146460ee81e702f91eee3f587baa31f07940f9817ca31b03b4216518b802e007c03d5189a2fe460a8c3c01b00f5461629384a6a307015411e51818a4a149c213517f8b1a1624397428784460a1a8bec21102f945ee1b480ed085545e68bc8f3708723cea8bcc45308823fe2887c749221d45de1b4842aa2eb2b3c16d8ad6a2e715e402391718b4a01cc435c86b0edf212c3b7516f842e06128b6c3650b060e5286bc2250b0a08e23ded0d70f793c86055825a8ecb14f4118876510c93c4639986350dd13c268b48f048be7158c2d245ef8be617bc2ad436f86b60dba782c221010a094a780c4930922347a1e2cf01078a3c141e38f20878b3c0478883c51e1145ae2b183729e230f2c7804f0f87de0f02780cf111e1e0f447805169a1a61dca8b3c71d0e261ada8b2c7350dd1458e09b8480a19f0d7c2e190cf22b941a61e683c920d1458601b915aa2bf07740f3817ea2bb08840458252a2b7159c1ba515987aa159c2de835b0442021401b82530f6a0dd2401c84b1005455e0ee81e703091e3e425878ea2ab0be432151538dfa19428a8c8050f231fac3c84e8987a20f4c744514f8a92152c36e4bb78b1e2eda8a6c10d036908d6391871f0e3a08d416781ef04c5452e24a8530a293177c19d80ab04b121ee30188a1114621ea8a3c7390695451628e87410a65450e3e28788a2831b2c3a3872ea27f0d942948527073144f634b86a90e5d44ee0a5844f022544e604582508f8b226c3e251379f7e09047c341879fb615947ee41838306077c0c3513581ee10ba158c339056144ce3b487fc95f712242488afaa13b0cd484e513180660dc211dc22500c2097c11d512f866a1d0488b911d225b1fb4895c8ad0f7944a6427912791461e6a892c1370309445632f91148d971b34365855aa247089411d4bb7844a2eda890c56b0d4616b288fc5df0c0944762ef822b04b5446e28e820f213a14cc88cc7f510ab215c42a511786720b6c84e5115867208ac2ef825b03aa0aca889c13504320bec0c251118d92065c18846d9867e1b64887c5e50e5d4436292833f0db61cba1bec03f06f9442e31580f70525442630d855b0cce194a87ec53d21fa1752883c57d009e0e2a3b4c89d0ed144160a180728d731b4439746b58d721c5435a51038e921bfa880c6e307ae175287fc5450a7e0e5287ec86d1136216a87dc6e308aa191287cc5bb0ba543de2de85d2a1eb08440c050f386e21754875c7ff10e3223c43847b5a1d61ed2878c3d51df143be33a8141059543b606d807ca1d7226c3fd41698032004403e415d82d205740fc50e98ad200e422b8374a1cf18a436d8294a1cb110c0718114a1c719d40a08480a1c3080c0ed85310f4222b4426478d90ee1e32408c81111361dca448c68f0d361cba092c68b0faa22b4448411f8d9e135a040c1250026047a03fc081001e01fa86fc6950d4e1cba86ec5850576017411e50db8b760f2c2ea40e981d2039c0fc47ad8a5217d41fc47658eca1eb2406c84b1019431e86387b4a1b31c4430288ab21af22b443c4807913620421c0c36307011d4e3a98806a1870d8c86150d58b7a16ec7d050d391361ed2409c80910250dee1b1837aa1a30d3c186482d826e07e23aec75d105921a62bc83888eaf1d5c43447c78eba1f1a404c757101120ae40a888f1055433e1d190cd8ec21ee285fc033005e00b485d90bea1971754864c811218f226c43650c58baa174c39a8604a18715bc1c050c18c1e16ba40cc0eb02451d863b08818a17f3b7485ec36306fd42ee76e856d1dd11ea644d87a8a17303b409150b781a642d6429878391021e0a859c13b027e00aa858c13d027200aa857c133026200aa856c6cf033e135a63bc0ab01a12ede030823c83b307640e886c306261bac3f088ad113d0d3619a834c8caf03ac14946518cae150c3284a8d951a0bac16982e7176d2a365468c7705aa2f3a546c2d905de2eba544ca8d1516123c54450ab842204d40c250a98336067c1df5027a15240dc1ea9026a1530f3c1e4902ea14f114421c903e851b08942a5828d047d429602c805d03f135966b284950916358a6b2cd6d09123592851c433088a3daa850d0a1214600bc76350a39d16428601880351cf9427e84f8f1b07a6423a84fc3d507a23c5a84ec20f0695) (ReplayFast.packedGroup 6 0x408c0ac486f8eae21ba920c7930f0148fe85a85348eff44ac3bf523d83de05f291dc6c9073a12f291cc34b0f2e056291bc0b307d548d610084fd22d5443e36d84da8cc3062c0da446d8cc604bc23645e18d86063419b84fd0e6e080c28e884d109e1f84893887706260c440da81b70dd61ba488780850b7a185c07080970ba621b486987c510b6094414386610bc22182919c135059547fe2ee91fea4630d3490380cea45f177c905922da3ea180a3ccc8410f311e7e3cf88a8a457065c3648312a453065c25e522783c207bc0bf5225826a0b32911c58524430154891521f874e13528d9d1b30a6548762c29122a43705ec03f52198e720d3290bc19f09b148562c78396a4271fac4535211874e1362907c3ab012148360d386db09b1181e08381b48c03181c3828600a4170804904c7430699481e3c287f4a40b1d141a6516b8e8a45aa901c183240304d418251ff815a0fa28fec56b0b6147ee43f8604a3f306340db51f7836e44a429951f58fee22128f9d1e70a691e5e3cb87f4a3e3014c03e51ef831e1b048f6c411097547ae2ee8604a3d314cc8f3c8551105479606d807ea3c7178c12d51e18b0a460a8efc75d1001477636084baa38b07bc0c251bd8a6246ce37591ad90ee213a8cdd1d9231342d4068516b869a45863fa88550a65456e3dd87a6a2972184426405380a2014c0fc51478ebe1e9289dc1d501a142de85b91d8a27315a48e25131815a034288dce8b08863ab23f4c7e910b1445e07b862b05294456007801b0245443e37485650dd53c3e1b38f0ea1c3147487050f386b643ca880c65d236543ee1129188a19f0b8c88a5069844a46f2790cf47233512e628f84b898ef00c489d48b18e7a452a457c56521f522b62b2910091570cd488d48a38a3e46b2450c3cf20d122761ea9160913700cc8b546cd8d9a443a44bc08b219d223e19d8f2091130cd48a3488186b6456a434c35b2261215e2e1913890970d7443448478e8a445a12cc33b04b1094e110825284ab088412a4251844209423fcc20b18ed14ce28e853287170d741c542b386720aca118c21f046108be10f822e84b70cec12d43a386be0e8a157c339055d0a2e111828a8513088c144434b866a0d2a1a4c33506910d1e19a834686e30d6c1b8436d86b60db21bac35b06e9107e1b0841e870f0d741c3438986ba0e2220dc361083510761b0841c897b147c25e43e98a460fa23d0c7f90f411fde3fc87f68fd31fe43f447df8ff21f7a3e1c7f90f851e1e3fc878683b7215c0ed479d90ae1e72411c85710451fae42b88468f0b215c3c2479790ae1e5a006c7eb00191df63f5877c8ee31fac3b847cb8fd61f2a3afc84b0ebd1dee425877a905f212c417487f910221fa410c88110411efe44087be8f6322043d84835912e20d23e8c8970fa120e644b883890ef228c45048439146210a40ec8a310391f8e45187e28f9f228c3e74861915a21823b1c8ad0ec521064568840903f22b440f47e1915a1f823eac8ad0fa9219643b8888907f21dc41f4815911e20523bbc88f0eed20f644e883c90b7226c42d475191361d42413c89b104d1c46457871090c722c4388486191561c4229ec8610a79217e42f853c90bb217429e485b90b614f23d3c8650a791e96431853c83b71e940ed47a38f46076a3d0c7a703b51d8e3d081da801b1d8c006475f8ebe00323adc75b00191d663ac800c8eab1d5400647518ea200323cdc2030a3a14cc42788a30f3606340da88a10d861ba442688ad0fc20a74188c33706210c4e19b83128977147c25d44678a42119a235c52108d511a6290846888db148423643eb8a460faa1d0c35f07410e961af83a488430d8421045318a3a14c2296c51d0a5914be28e852ea1471134851501b841e406a1bfc36306fd047e292811ea30708948c151638a4e458a8c6c3692319476e2b68fdaa3b308348a2509d8e8a42728aec5c322b944d63159134a1d30d6c87450e7844e439a888c3372221441e1ae910686fb0d8c1be50ad8ada42f2286c50d2159475e01f837a84c70d0c13143f98a520fe2269c52509a50de61b1837887830d9c1e043bb86ce0eea1dcc3670771195e113865685930d0416442cd86820b32167c341059d109e1b48426863b0cfc18e423d844a08f211cc225047108fe112823e851f089c1474293844e0a4a217c369085d10a61b48428846f089411b439786ca0e5a242c5270909120e29384828903149c24042c786820b1a165c34105950a5e11382968523089c1484295844e0a521ccc36507310e561b2839487230d941c8439386ca0e4a1dec36707790efe1b383be885b0da4216447d8a4e11f223fc52708fd136e29284da89af149426b44d58a4a135226cc52509b142a61b390a881830d94060501d85fe40728c0c3692301438e29390e2a217089c88550ef868243ba86ec22521b9475601f90c2a3a715ac32751d1838a02028e7c155204721443c9c8970f2508ee2c7823aa03f408c226901ea39b13d48c951cb837207e28e4c03906e5471e8a883728f5f225c3d7483b90ae20ea3ecc8970fb1471632191c386e64706401888a9e9303848104f459e8a3d228dfc78f111546f602c80bd224546ee2c685850d610306030858f073102f606080bd00550dce1ad8372a2eb153400f9122a03b0d0433581350595406e28e87450a613d1e7a38435089e)) (q (ReplayFast.packedGroup 6 0x4d72141c3431baa0d0411c823726ea3764141804326b2381c9a48deb1bca364404293631bba088c1ae857307861cb40fa8e0d0abe16f41ed83f926ee17e420085d318da297a9bbc22326f21dcc9bd93769027204c1d1512d801e42f264cc7b90ef64c8a636d37b10d9297e19f834106860cf452f8bbb192231b46098c9d1932178c447912d108d4dee3a8828510b54dde19f834106860cf45dd8c9118da304c64e8c9f193244be059912ea6eb4d6470383431baa0d0411c82370ae6010c2b1828307864c1c1b887fd0eae20143be833d1b0237649ba8de126f217e49bb85a0a6f30f0c1a1833d04f203249ae8d90a6ef19dc18253758ffa1d5c402877106820cf412382e500e617cc17b8baea68f187c8bb42839baa4d1c141534b81c2038c6ee932f1be945768998372901b20343d2515b8b86456c8ae42e5848e00cc40287fd0ee21d5c03982e50be50a0e9a5828326e7381c2b18de485074d2c1418dd4a6e303943a8536f835614627a4c4571e914db60238072a6d71544327532182864c829b4c00f0036048298ac341067a4c529b3c5cd10b50a0e19f834106860a0c6ee936700360a5c2a58238a6cf0d041a18236a6cb011c0a48072a6c70cfc1a0834305220a3c2a5801b047d0a0e1418e06a6c3048c9afc3310ca94d76042809c98df200c1b8428385064c1c6c04283a6920d041a18237047237946f58e0d008600642a48573006637641418def077a0f9442587530ff64d7443442838b7a0d6c111833f06820f1c04583710ff6216c3a88285050631ba9aec3d51b214d2e6ea834106864d2c29f8238a6b716f442d5359a68e37529abc00f07014d562e183a2a6a700c46d653518a920ef29a5d34b1ba94d3e3ae880aa69b20243aa534b86820d0c1c0800f046d4d261a083430b1e018411f534786820d0c86b5345a4e206d29a1c15100e54d0602b8396a67f022c2e183a4a67b15bc99a533b810e028299cc67d089e190a99bc3d506e14cd61f08378a66715ac350864d0a9616c2998c56d06f14cbe19f834101ee18ac14b532d807a0e02995c03f21594ca61a1833d2615455630b80e126520a1c3e487c50f1e221c8aa8112a6530b8417191bf822646fc32153278c420a42992d26301414c8e04280a0860f0d0419e81730d4a0c1a990c677060d4c7e2bc804707154c462b681f103c64c4298ec46f22f54c6e2c18396a6331864072841ea62f03b40905315a6120c12989c56f06fd0df62b683e106f94c4685e930f007e05f2987c56d06fd4c361a1833d01b64c2e3078278a6131c6c1a08729067a1ac4357817306054c1e1a08343260b015411b53038bbe180a980c3370d862182918c743041648c2211c54b072a108c242525b8c52496a97fc6c30dd54bf604b81ff036d4976059925ca5f704dc0bf525389c61b0439b82032542494a97cc045006601cc97bd13306dd4bd610481550f26214429a52f3834e1b6c26b52a38e6e4a8a978c0b5016e00aa903d20706954bbe0c692ed8d860c42975c673059d4ba639b84e30a654b9e3a28825103e1fdc426909d02a214d2972c74525c549be106926ea5c7083429a52e18cc604bc15952df8fb21f928d6d1ad0ddd1f7e3ef8858a5bb17743014f0195e63c0468652cfa59e2bda8f5c59f23d54b6e0a08484a487082492152d98412056296bd2d71a22126c57752d7891e124457b507f8cba1a1a828c3c5114241441ea907ea5ab03d407881f8a0f741ec78d83c920c54b4e27c84fb09c22e2a84fd09f20bd4b4624b8d06a59f125457652cd89f24b2e27d84f317054b26103873905d20d2a933c33f033a07e2146c28d24cd47062b48371238218fa907c19b017e483a94dc12f25354b1e01f8120a58b1f8c3f7528da51a0dc2902c20f240948a63649228a587188432945b5831e13ac8a645b38b6614fc2da52c18e6a083427a9260a57f42d406752b7a56e068c1474231808a08c295bd10b256e0a4295ec10503fa06d295dc20324a54ae636086ea8fcf1f9c0da52b78c52135a873c71d21ce0b2a954c4f525514ad64108852a5670b1c3378294a56309f488852af84fa0c42952c4f504124a92956c0eb051d4aae0a08482a55345948d691d8a54f04dc24152a5892e4a8e29892a1a35a1ba28d9c73723654a7e8d68532a53b0da41b384d4a537198c15852998c7a04347bd47e78f3a1f9a94bc1730101451e022857b228d4a563cf86e88f3713f43cd50c5831e12ea0c8c191062115de3b9877b10b621cc2ed90c50aee2182949c09d25231df4402528f84a60114330c75f0f7103fe07f8660a51b1694945c7570ff94a2601d805300554a1e0b984a6a50b05bc01d805300f54a0e8d68530a50300f41bd527f8f261fc41a552118d9e484293ec135030149ee2a085510ca549e62b58652a4ef210c4275275a40e4272939c06d01a149c63ce87f4a4df02b4067526d8f8e1d6a935c199033600aa934c61f22f5499e15f82928f471e0c3d1524180da04b40ac924101a149962ea92638efa21d2930d25123b1497e39c9230a4bb178c1f4525b8c4a1cba92cc5e304b1495e3fa88550a6949563928262a4a713f439b8532a4a3214c43f8783109a44ac05585df223e223c12280d0a49f06343618312a49b15bc85e482d8a4e20b2925c739069a1bac924c8770fdd491e08d811900554916107916aa3e747cc30152438a6a) (ReplayFast.packedGroup 6 0x10822e6c00d06f1001e20f800707150ace20784dd056515d636784d28567134c25883cd1a5d01a62a5823c801b00f401f836b0ade0ddc2b6800d2236003c008802d00d2110c1598eec89530cc428942b3801e00440168069087a10dc2219011202640348038e131c2e15042ae853f0aea3fd41df83bd098e13141f284a9048e09147e78f97047a448c15e82bb018a097c15944a98aba4e1c7f48579008e02c440787530ee2219c03885a3019212a22bac5bb079e15d43b9877d100e21d402485d307ca17e42014575879e021c18980a1019206ac202851907ca1b7c86544a98bf21032189c087079e0272034c0691e790a2625680af0e961cba034c0691d1508be0bc816703f101a62ae853f1d8e01a47a085410a7e10d421d8f351e723cec1df83bd098e131418983e5086a3ce4144822e862736c46d68247048a3cbc794823d2246097412f82bd05760ace39781f90d5605e4256428987ca219c3a980b107da3cca117c55d270e3ccc02380b1271a203c33b8771220a12b20ecc511033e14620d7c5110a3205160cf84da815f12b433484a480d33cfc7a0843b1e7601a440d88070efa21b41e785bb010e175405080938dbe4dba034c3cf0b76021c1b08049074a0f942088415072a3ccc2bc8047071626b49a6400d80223f940068e8b1d8e3cfc2a0855d1e8201a47999387271e3cd2034c61506c215e44d98ce9079e3cd41df83bd095e0f94058880b101221943ae885d0836173423084630c7e3ce433b84a28093021c2dd9388801b150c2a0855d005a004c008800f01c6003430a80491d5639f40348831104e1e443dd888701260a7474c8295061e4e5474b40939d5618548728645115e06ac36f85191d4d01a621084af077e4e3c75040498a86157429f87651096185407185410aba14fc1b08049015e088c14e80690f1e20bc87281ab03624e4c0238ce901261d7a057c541015e20a44048ce9079e3ec41de83ed07ca3ebc058c579008e0e22057c421095e0efc9c78fb080d3222c024861506c2191499c86430cee01a43c4882726da16644d9936719d101a644586150c8619e433f86770092191437086df115e4ce4071836121ca044c0d581ad02860514057875d00d214647db40698f92088c1438069051102be20f842108c212bc25483bf0f4d01a603485990a7a1734674406986721ccc3d580690af60114117853d0eb602bc2e690e11a6101a63dc82b30fae1f6c3f187bf062616f4042853d04a21d6c2ba80b104b5012630a80e306c2383c7058fbb053a01a43e28287051231dc44586452672190c39986c30cee19e49b688310f22439408981af035a06c40a286eb114a229c3ec81db03b2012433f82b298ef1854071878f105e31dc089841f271640123e2c61501c61f243e2878f105e221c63b86430cee4db2034c223048a3e5411e82ab050e3e9c3e487c7010a1e3c3ad80690225212e29f8bd7048e09144258fcd27223e52425c61501c6150c2a0855d0a7e3e2c42582949f17150c149484b848a091c42583611f161ee4417841f084211842578397077e3e7a7c5c30f272a4e5c15a8f9a9097011c67483cf1f160efc1de84af07ca10849a7884a9f173f0c15a8f8a9f3f0c3c7e08fe71fbe0ad41e78f891f3e27442bd915aa72f0c3c7ca8f81272b16f47825393883e108423084af072e144c7f1536d8c2a038c20f842108c212bc1cb83bf0f4e12a40a181130f161da49c9936d1fcd4e4e674936d079e3f7a3d3d005271e3fb23b2c7a706c218543b28c44a7230ad411e4ed78af608c23b2c29f05263bac76d82ab056a3b5476b821f0af6091402285bd0ec91e9e3d38ed9853a3b623d3c61501c60d845eb82451daa3b64775823d04460aac1438ed70f8a1f2c2de88870f4e1664321400d801a3bb29c6c5790b4900368098ead002200349c6538f879e33a29c6c0e30a82401c67483cf1fea0efc1de9387095e0f947f48463008e212c9a7841c801b038c2a0802d00220d8467483cf1fea0efc1de9387095e0f947f48579008e0e244d9880f10161e44006875d01261074087938b88c2050c2525389879e0e8a85dc5cf1a093f962a1853f005a004c0078f3d1fca4044801802d0026004480785430a82157485d80e306c23aa49c4829d053e3ee47e58293052a0ad41878f931f4a087c02285bd010a198478253898c2a038c9c4841f1062209c3c8888721ca191445781ab0dbe146480453898c2a118467480e3079e3fc41df84af094a10840a188310f22044a7f2c487081e3f941cb846121c64e2480880e30c2a107c418879102260a741498fb89fcb3f942318487081e33fc23f813715da4e260a58ea8a5b719d496d53878a8214fc1f6839500320ef2865c0870b760f3c86583a2a6ff0cfc19e81c526fd4e1630f84bf23194e0e3529152a70306dc9388888a6fb03949be537f8dfa0cca9bec61908414dee1e385bb0ba94de60a5807291331fdc44c40898e7e0d2a024c21f01120124006536b8a824daa8a1c0e10072044c8a18286a4bf082c92f45b18a96150c2d8537786ea43ac2e95375867e0d04993536384ea16ba9acc43f0c854d261a1833d04f122b62de88ac9bab12c41d24d99874a028427890da9b0f003c29f90bc9afb05340894c6d810e0e8a141cdd5260e0a0c6c0802f1b21297e52f8033005e366252fcd87006e35f2200c8730ef6))) (q (q (ReplayFast.packedGroup 6 0x356615a829300364e426a9c52701f6463c2534d478a4e14a41c8463f8a4e14a431f48178d4a205a407c771101d34e60058d8e96eb37144178db4915b083485b489d8442157c9ad47a385d212de93f8154801736c4708800b1c12376c3d18e05096e49246f444b787ae16f4042855f06b600dc25b8e1710ba37e421c889d22b21fec40287ff061e209c3be8871269a02842ea8ddf09e24df23e7c4f109fa355a3d1cddb0b7a157c92c8de9006e0f5487986df07ba456a2f9d28b0be5146e9458370896f0d6c22888ad21d62272259c7cf05511196402877d26b90e7e1a78278809b0dd494880a0801734e4005839f1be6217470485251bf2385c3d184651b0601346f98b751bd1119670b8d790e32149c28d87270a4a14a403280db275637fc35784351aba2a246a98d591a8e08340568465096e12ca69cc00b1fbe0e7a694c1c502de02025bace09001638441e785bb010e2dd42af852510d243cc40286df0efa02845c0c1ab0a292dd601780371bd2360c540c3e1250127560e2812293a300ec87648758cbe2182026c1c500991e8e33b867d0cfe37fc40b8de28cf7036c202463f8af615e42e8cdd7018237b22dfc20f0e8a0d2c88c901a873f002c1cf8dc089671e8c068439f873e36ec01b8e090ac60f241b88dd1010e16ec3ff88710a4a12cc0d585150dbe4dea259cdd11b7600dc704856306e21ffc43887fd0eae20143be89d10a4e026c06484b30bf216842e886770dbe128c6e4867d0ca2374a259c529081512ae0bd84aa873f13741f0839f079e3742204c5250dfa14421cfc52908061014677827705674914655404d87c2144a005ce0903ca07b415984091b9a37040e3800b10ea374c6e68dbb03ca07b40e38487009a374c6e693671b7501364e884510ac200dc882880110ca1fec3a9835f1aee149c28d8525096212cc6e28369226a36d411186170c7e19e433d885b0b7e0e7c431883b13aa119c235804d0711275629385291a9213945ba49d18a4e14a42bd85791b6603046de463f8c2e18fc3718dd090eb374c6e68dbb08a2382438c87270a4a3724357867d10ea3562005cdd30016382243acd5d09ca2e02404cb6509ca347a005c5612726371430a843b101236f42bc800a9013149c29483910ae6002e00585bb1ba114ee00990bc8a731d5440480b088130acc70285390a76102442e87190e4e1494357887513a212c42188d5893a31c8438c85251cd2111c6ac8d5d09c61bfc6b048758a4a39c472f843b10e914ee70282b30a72217420485270a4a14ec7388e690862274229dce090e421c64292867d1cbe10ec25886ff272e39ba29cce091cb614ec29c867f0cfa389c727881782e6461229dc7190e4e102435745399cb62174725843b1a0d10660b891e4800f14ec29c8006870b10641c287508f4b48fc068400b89620d7c3b288170ec21d743d2800b084127462588d57091e353a43ac4b11ab115de293852510e912d606d840a88131c64393936d23f50ace7048db1271638cc1598e3d07c6102220bc52719fd10261e480371c12158c4258e63010e0d7c29385250a5210246968d2f1a5227441ba841708320e7c3fd875110b6010c1c28e4488130f2401b8e090ac6212c731808706be149c2198e6d1cee16ec9d684b50822104c20a8d3713aa102469c85d310da4eac13a87511b1a2f9c0338a80881316ec6bd835f0a3614a42fc87410a5a10244268853019221fc2bb8312a75b16ec2b183a51b33201c3fd8370856738cc39083e3275a0acc6cc4e678a4a13ac9d74d99909600dc2b183cd06e21ffc6cc8e66a75f13dc69d42b388720aca9d6c3cd10961c842928e3709620acc69d84f509ee34f41988b6ea757149c0b884a4a75305ec8c253a7806e02849c7c77d100a0dc2729d1e70c0538ce4258e4b1ca638cc21c83d30a4a0f8c6978d3109c61394699833116d5366640a87771b3144fe2b7837f271e47ea6ccc8711b3139162b9913f1c894e9607582949b33021c2dd8d98a7474c8c9488880a743149437e83e10a214e7e30c841ea73b0f841c047598eb22054024539ba3421a2a9ccc12d0412124439b91cfa39e14c29cbc6e31ab54e4e293852508524604009854321794e3e8c786a5234d4e2e2b79389807e42f29bbc5270a5220a29b7c1e503da149407d81b1038e12c421e8b7aa6db05cc35891a6a6cf11442928d00970714945c18d5b09ca357a9a6c0eb2673188414a525987be4542924c3db22a1485601a80e306c21104705889ca3f7149c252515b8a4a14428a8c5250a520eec1dc80110a820e02872c52521c9446e2938525105d44161e98374a1cb2c1c58484e51539438605992589fcb0b341484fdf8a4a07147e0c6fd0a293ec610189b30a65334666892451aa131be63788729f3f149c29284e309ea353a7c5c5270a4a355426f8d669c174544087483d907a1ff26eac8af069531de3a091d91367479c30249ad8eee1d62458c743069122be8fd87f29113083c3a286c109c62224445d2490dd121d6076842e90cf0ad4181485d8a4e1494418484b8c3e4602418c0ed085120be1b491349053015c1c947e397061f6e2718b7a8faf16ec3e4c56726ed1f1603092148f7f147427a863311621eee8d086868f4f1d2c35b46b98e921ae22d1d28b0b451e2696a91768ecb021c1e68dd48eb73a6414e8e8a8dd70c3c9ca46458a76) (ReplayFast.packedGroup 6 0x203c0384fb9853a3ee29e7cd23093234129e6c13b08591d563b48754a797136426981a322ed458627d916121394f263a08534a78f1d0429653c581e607e2813d0271dfe3bd41e38ef6a7871b84430483f8a8e151441f53c1834e068421652cf82820b32092c12525c1418607992ce9e33424c78c83d520c14e6e96a842c83931ab49cd415b8d5a16ca0abc15b0392055a8d8c10d23614efe0e781b48f371cdc3cd53bd80ba08f27f4c30100fd3ebe14e8f2a9e673fa4799829d1f5d4eee88b82cea7733f6c77583c91fe54ede28486fea76b069c18e53b380c2448a9c8c05d27214ec61ea8ed4a75f0f4476e475b8eb63ab29d6c34b11321a2a9d5c65f0f7d4e7e02f8477072d4b3e18a82949efb49fc9674f5f9ebe39147be539d84f60a8a9cdc6a50ae14e5e7949393853a3e0a9c8c2bb04794dbe107936ea6fb00c474e537b840e126c9b7411d81d204729b7c74524af495c84e536d90d601c29b3c6c922954d969cd8534a6b7043479e53378d4a12b2051c65f0d15027e0518003013d4c1e0199306a2db015c8b6530780e244ce8998868a5d3468429a487d912a21f2841d0831fa20f3c76e508387aa0f1c7704f27a0e2420c1e48f26a5cf03bc14952d180ae0e522d1c5a306e14aae00480a08f13212c3c45155853e4552787c5c51e1d43ce2b390f28fff137c3ff52a5806e4cda3dfc7330f7d1f5e1e387d6a533081c973428d80ba0a32948c737254948be3a1922ea517140c94c5101891e440287dd30721f546b622591ac91c7080c4714b85841a2e127cfc56323911ae619f86b89f173e7c7c5527f89364b4291dc197247545ae106916aa3df13ac8f744b989d612e288ec33b2239399e2808e669daf091476b52198402486292cc5092421226e1ad889a90af088442b450d8a4a1432924c56310d148fe04285bd04a146b62b48372a31f03a40915185807605c409051818cea4aaa8adc57f0b021cba3dfc4950f7d44d632f82b0a20b1d042e791ad2575406e0cf84d69eef0a7c7564e7980be0e4a73bc1e703be071a211c01b0276108a737c5c5078139b62c383949cc7016c0fc4e4f9a12125c57c4e4588a2115c7bb4e21a4b60a5270ec529017607e270dc20702a9238e272853091c32384471855a9b4b080410582071441102624784089b1b125c27b8f7095b736346d28c3d020a2b6a6d2c10d020e2b0a6c6ca99166204245a64d35882213ac7b54b878bda156a5c2c0ab257e4762455c74511550fae05685dd07d52db61ee8b69811e131c1df4a9f8e2e1c7c37f48718e8e1aba41fd0af02f91ffe24488a324ee14ba3f1c2030369127610692e8836f080c0db44098e7a41fa1c2c617050d045614e8dde800f17441ae81e503da14942948593022a001c42584091b42397c005803501f64e840e38e6d036212743f187ff1c9e0eec70d80831cde08841eb80a116de2da41c287728fff12c41e68b6e893b164c0058e6d26de0f6c7274409800e212c24e84092742398a204c5930c7e174408a8007093a118c20483e1093a3812204c56f03e6149c0f281ed0812475469c81c7107e1ffc996817f1b1a052c54f483f9a7207cc29381e5265a05fc6c6814b15f91ffe6d28035012e1ffc9968d8c8fff011c0a5838b101e01ba24ec5d1000e149c0f281ed0a4a164c26e8e4508c612748ea81c70fc61ffc69b84ef1ac51ffe293852509f6139469a47e38a4e14945b68b8509c22e1a24ec43108c6137429381e503da1f8c5bc81c701f6002c24e84b107b636723f1c43108c6149c24e84e51aa11276293852508c610c46a740078b26001c85b441d88c64c62003ce792036375c3f180551bd2389c08a85d10ac600e41b987ff10e21ff43ab8801107e20143c887fb104e1d4c07d862f0c7e07cc0f2852901b601fc205840500fa06042fc83c30026168488286771cee44d420e8007021d10766fc8463273d001e70e8e2108c61074003849d24a6175289ac0e301c23872896c2fb0301441629385250c3e10ba80dce791c4e149c7e047e39c4e149c3f18e791f8333fc2488d029cf304546ff47e381f604540f281f302fe389c576464f8c42193a08ac1151bd21f8c2b78593271234e23f1c0fb227d1d963f18b7c822b39e42c98fc12036360c8828fc11cf239142b1863f1c4e00e40718373100a1ff43c887570b4a1d9408a5105a75634e280dc593203642de0058d94a03700cc2e885631c4e45749b24115821e0bc408a4fc19cf239142b185931b2a002c01a8e2701c60dcc40287910eca043c17681148ecb14940d58fc10ec939e672285630b26378c35288171a72389c01c80e306e620143c891531cf20c340a18765021d39e61a78de28ecb36540d88e048c8b12c432287649cef0ad4719c34f060912ae29386a50955389e7138e331bd2115c70b4069803601a2719ce331c8b212c6fc4e339c4e11046f44e279c4e150c8c08e329c7b0f841bd4e278a4e14947138e330852004c9ce4e3381f637e422184371c2e44fc6ff4e2781f6389c719913f1c7a39e42218e629c7b115421e8e689c67149c292853b0851389e713884b1c6639e42278e6c9c6711542248e709c4f389c224843d1cbd389e73184371cd9374642580fb089210f489f8e5e9b9b00841e04dbb869e219a2e8c5270a5217426bed12d072535ee15a83049af32ad45598489156135de07184371af9)) (q (ReplayFast.packedGroup 6 0x1fb43ec87e120a60ac29ddc1412302438c9d993baa97b16a42d386caa45b208c3e04007800e382208bc743245a0d22088c117000a0442a5dc5830b5d3ec63a08fb0a95f1d0439b8ce6a8ef301c2788b26a54b159c952428d81de0a32880c4df220150e61029438a8531ceca1452378bc648da211c66d084546b601991aca59f19d496753b38b1e4eca688d4af28ee347c2448d10a9370504252545ba8b64f223ebc0390fad3206a4d8c8105c60bd46384c8199020b6c65c4e6d87e639b2a5ccd1d1a2e13945b154b7a006090c7c7446588ca0dc2a5ac2431f2152ce4e49477a95e1254a3b54b18afe15b42d754af9a06341c2478cfea95b3c847a3844d08663dbaa55c4e5196552a60ac8797068d529e02a8eb8a94b13bc27d8d56a947023c26681a8a903528ca408f40a94710fc22b8f36a38715a401c84572386191a729c7411ca64f1aa44d4891d4d528665a949fa8aa513aa4ec589047147a63a091e90c05526e5e08be105be2ec2a4ccbc117c20bdc5565497891a2ff2a4ac49523713a1e5e088ab17b939fe74382431cfd524e7e68eab04823e52a48cbc311562faa8cfd19f1d5547d68fa9208a89f47d41a35355841e080c5a451f5a3ea513a045c08b26a9523e21b844921153dae2278447086a3daaa46c2411f2d522e77482451da9522680482451f21521e7fc8f3b088640327facff510ae3ea2a42c5692021520e5f38491155d467e7ca8245201d40867a68f55087e3d3a495c0e30882408248fd19f1256083c48f503f9f263aa474a82431d353e4e81f824704823e4a81fcf85048a3f2a75fc5670ac6403a75cc58922453abe01991389d273a4c22b8441207d3a4e818844320513a3e30a86171d5d3a3675c8e8d1d1e10fc7494eb99d72115c2208ec09d733afc2218eb8a90311047ff547f9fb23e1c1228e9ca8fb3d14122905ba022416c79e547b9fa63cc42218fdca8f34dbc65b41b7840606daa3bc48b1a1951d625684a3026e1212a39cad728e3125c657546f9a1a123457951a9a3522f5aa36ccab05e62ba2a35cbc126de2f7224dcbe117ba126c556546997ae2f7427b8b1ca8cf2f845eb849517b94fae63c8ce927d6307aa32cfa5048a3e02a31c55f200527ee79c81491f8d27ae4fd89f5091e27aaa30c43308963b02a2fc03908ae44e2a19c62b286549962de808524ca0272a2ec567030d510e16f88aaa83b510ca0e545b8e8226ca457c743115e482aa2cc4e51a5d509e0be8183026e128a8f9c741041247caa0ed4272839515e96a8428a8ab083c1038af2a8a7083c10388e4a8a33dac21f8f5c8fc7063c27287e2a4ff3df493f8af2a89f1d0c301544da3ce1802a25c74123e536360838d8ca893083c3a28535288f446490245ff8e8617fca22d1f52411510ea13820704022a82927c6c1031e13c425d47e9a5761fa492752e98c7a4a8a94fd29f0dd1102639e848f25d210228fbc10d055144d60f381ef012242ba1dcc5c507de0ee283ed13520a7073c1885051841a47da78ec633092a13d495148a19e3a0f3c83e43c5878a414445083d707a6414a9efc82327bd47de04b84fb23ed181e88b92da896f140c3034493892612daa20c5cf25fd30be05680ab185d50fe28284ef0a02356a388c4e70e2150f69df842ca877226483f5439840e07f45194b4f89c62d3aa1bc20f0a6950d643b86e4a2c31d148b053658e7a19742479364a86703dc216438fa8221212031c38f00c549fe0a18f7d24fe126468150f38b7a43ca941c4fd250550c63a1834aa85f153c2aa85f6a85b0f247b051b38b9e46ca7ddcf3f053a3eeaa15c621052550a639e873f19c54eb639f93aca84f083c1018209153150966288c4b09c63122a11c4e509ee3402a10d1811e01507e2c38390a83314fca0c52d796aa13946704f01a5ae3c029f8d3f927e1507657081fd16a112de09684b6a837123c65854198a8217daa0bc50509e234eaa0ac00f0022031aa09c0f3062a0a3aa08c05b0729503e2848a9ea81b09f494d540b89f62f92a04c4f70b7d1eee24a87baa4ff49fc68f52918d864a429b3c51d26ce238a9d5c20d27552d0608281091681501e0838ba2a80b13dc0aa540384564b828e7c737239d50062bf85aea7ff13d42df53bf8a9615442fb47118a4648ec3648710827b0b2c164813d22451e7e281879ea29b06348a651cf8412125c08484f5239d43c68d0868882ab07f42988851109e1e4c89393bf02a91c4642187108fcf4bbc0c687e6970f17c45c3502389ee041c297902302a53b4e31d810d012e3b4a821d04321e240aa25bc207096d4ff628a83e2896f041425b53fb890211f409f8394a7f30da41b2847c81470b7c05153f7826a0bfc8b753f5853a3ed29f9c6c9032e12ea9f8d0b309051a3630f86528d131a343818688a7df067c0e353ed8c661ba23ddc73d0c7613cc3dd5161841e45829f5c22b1e8906de0db852ea7d30f5c78153cd89064f3423e53e79a4e342431d8c50a7cb042459053e38d82063c3cfc6e90f3e06d29f0c63d189d4f7e1cd925ca5074a0c97f537b85ee4dea9eec7d905611eee3dd852c935b067c28584d8814326b405053db8e7a14d29ecc0210036031a9ebc141059d4f5627b852e96ff04bc2354b3ba7aa2dfc59d53d5820a041c6304b7f82122dfa8d7d1af0a654f4e104820514913ee679e8fb9202106de89481b6a7a3) (q (ReplayFast.packedGroup 6 0x4aec3cd85e0ab4304dc23f53f98cd24fe2acfc10d0c7a1e7aacec01f002e01f2acdc5f506ca0d9c06283f8ab330d941b385e907f1565e842905f087e424294ec19f25391eb606287acab2b25ec96d89eca58b4b148885593a672445c079811eab2319ac16491bb0279563e3138426a4fb0bfc93e53b98b9e47a2841d08327714fbe10893eeab1b140c5b8558b802600440de81a8ab13558488b901cab0f1cbc265954ea03308ac80c5585963a1e6c5dd558397760b645f15581840613948d7557f86f6144c1e24b7b89c213ec2798b7a9cab0f541e48e54aafb1d1c25286b6aaf7023c1e053418b1619a49a0438187b60e02abcc4f909e62feaa79d4f31fb955de27a8bee9597187c32a4aa396762a8c0868acaaaeb1d1c35b553daa7a3ce2ab9cfd51fee110479c413b82765592ab8c61f085955be39287170d6d3afe75f8fdb0abe3f62ab6c6490c96156aa97c74d2a5d2ffe24a848917fd0c263348675061155ae7b184471eb93dfeab58f7308963dfaab5c44d08ae4252ab4c18f0d8212f2ab3c66b059d559633484808b4700dc2b1857b0b45558e88b90ee8b9b17341bd5561826e19a42508480aabf16148e3555390e253f43259140a3cf479c88f53db841a4f6a8e3c135277904468e38110a7af19d49eb45f38be6492264ccc9927294b7e10c94c4a56309f495892df25354d0e0229342aa834b5425f94572a8211cc2a89552aabb131c0d4534384824d0aaadc3ed1cf155661f68405880a555e13a8402aaab1a44251555396da07e2aa8c5c7098a0efaaa7c62308590eee04683f1077555362a585430b55552e26381bb0a254e1e30785b287034e1c1f68381001e00449a88394aa93183c20655478ade1952aa2c3c32501550e30f9541897e10b2a6ec66b29b954fe245868aa47713dc45546078c0e43ba422c5410aa21952410c3e123ad0fa636f8332852f496c14b41cb873a1b240cb923b097a21140e5882107d146fe30a80e3237d540e12e9122a39703a4090812302c2472a069c03b2a05033606681cb01a53ebe39d87f10fe6225443f8faf0d150ce619c812b0f4154f6a9e84550892401aa9ed00d089e4002a9dc1e303e205fa25ec53324ee12f2a9cc70906210eb61d693caaa6f0904122868aa8831cd4a2055358a7e152c32a544da89a47629cdc0c50c464e6aa99c2f5213954c611580ab0bbe223c3bf80d0aa5f0bf433586b6a2df177c810c74113664b8a749c4c1084d237e749902091bb237c46e802a81cb03948b754858e4a529c166538f8ac6521281cd38f013d3d46815903908823d42a96c54f0a8e16b2a95d18127664b3a9e2c34102724f14a94c66b059547f635091fcaa4f03a401d918f024206ec0ae4a2d840e082c51655258b7a1752a91cb6b1a6613f46985293a4c64c8a3a8c221010a1d4283ec6a10945397629385291cb91f5694988688f9b185421042d985b209f436186350faa1f3415147d58faa1f8483e552189fa080c9515119a5c64464a1850c589d2228a421c4eb21891e6627585b50f32228a23ec66908f920de4218836aa3f183c35b4e5d8b060e420d2c1a51cb9547609b951b842205fa373c8a90dcd54665b08af3020a312aa8bc6d30ab60ecc26c551584e60ccaa89c61d0c3e406a732c333221e4bcc1d38518915322a43fb834c9c7f39942208e3eaa23160c9a052958a064a5425b550f8ade0de285dcd09217633a2735c30104f139760d1802a9c7338e42258447086a38ec25f8e349c7338e421f84511cba12fc735550d8bd25002a85c1e909b5542636784daa21f069c88746d38da61b5c2ad4d9984ce4eca440c0371b322202a83c74b0cd21abaa82c03d2981477e28f851d0a163452440c5230a3e541220dc51f0a4210fc30a888123be106aa82c087074121264038848aa0703b40154387808e0e1a8b7c619050d01e603c916e874b16ec1d24071805e01c2172c57b008a1fec17287a9046154062ee84f71f6153fe2508074a45b02cc91654fd8c92192c5c354fb868219ac39754f580c253d2a7cc6690d614296852823ea9ef475c0e354f58b1e0e52338c671090553ce798829d1f5953c6091817ea7cf496c1484a1fa7ce4f8462286351a0d27fe58e806d153527f64fe89ff143e18ec4b549fda7c227f431a895aa7c318cc9f046238c4e188c397466d8cda1cbc3138484a9df10ec7e954ed887e3fe2a75c585047953a65748a7500da2f4a30dc61d0c361cbaa73c6a322a553962b69334a877082c39f943b06954a8639b84f50c7a1b0c8f1d2a10a5938b605991e29c5738b471581f8a9c7178c115888ea9c3449c3f78346a4af1d0c1079256a9bf199c332855a8f2f0bcc3cb52078416481aa6ec2ff24492046189881100914b66105806d240f481c068479780da4b643cb909ca9b71e5ca1852e38e824b8aa6cc3b507f1535e3a386fe8d071cec971885110a6225443f86831f5f1c3c3024ed99db23b1a7cccfaf1f314fee324887080ef11ec02f839680eb19a4241400180ee000403a53a387aa4e8a9e6c53f0a864fec9e6842d00360e52a6ac63b0c663142a69c58b0e5d53468af81c6a99f089413154cd802a007403e5255a4aa0b3a02dc05b0725532e105834ca9930cac13c522d8bc64974916825aa98f481c06754c5826a05f2a61c5dd23e921f643e8604a983015c03e54bf8e72222c96450538fe2) (ReplayFast.packedGroup 6 0x1f8497788a5112a06ac18787bb06660d14ad587cb06c60da446f827b22ea468c7a28711055a0bbc48d47cb868a56ac24c95b106c60da4168817b0d0e1a2483f8e8d22ea197c2c9947d12491eee0d58029002e048a32dc9cd0397272c24c81cb2b4a137432d87bb0f9609d4138899504020bd48c9897f142a167c9d647cb8cb6072cad284dd093209c448f47bb83960da428688fc8cb7072c1b4850d2b5e272c32d890d11fe1eec48247558eaa01ca3ddd43511de1eec17788e88cb7072cad795a509ba272c24c865b0f96276c39e8203159a213c893914d12a51f2e4e587cb0e7e3c3450c47cb8396569426e950903121f2c4ca820110c203ec8d793451199218632d81cb2a1206244e585570a8a194c430896120a222ea430c2eb22c23b4c46647cb8cb6072c00b83690a1a569426e95090312272c2ab80290a8a194c09187cb119a46c445d47cb868a56ac04b8ed312c224c45c2827312c51c4649889490456245a32dc1cb2a120624ad789cb13ee274c461873d20a1104e103943086b3272c1b283690e21072e4e5849903960d64507873d04ea2324106853510b21fdc7869533124d0d664e281cb06b23c3449784df09c2274a1acc1cb138a26dc2ab854506ca0da41ac850f1fee51d4329919686b3137c4e591010e7a0fec364851f066e12641b2836906b250d4480890725b623cc32d95ab11d6178c209435989320d648dc95aa86b3137c1018499139623844279127229a44041fd893113961cf419b849906b225dc2f187cb26cd0d6624c873d066e197c9b385e312ad072e4e5849906ca0da450c81cb13f22854508910109be281c96d89830a5a214442687d922560d64ad58945219e24b21acc4990cb5072e0e58a1906b2283c4308499288d2186196899486b30d644e2460388222dfa1acca19139612641ac88c107fa180c2ee85df13be24ec88084df2b5625dc32dc2df0b7d180e50c89cb06ca0da4301865b0e23197432f95948cb71b2428f8337093221849b3884d120a50dc473460394321b2428f83371396126488084df0a5a2134430865f0c06167c4924603893226ca209c861109a14b21acc1970d92147c19b89cb09320834971884d06b219743ff841286b31264971884d0a3e272c1b2836906b227b496d897b0cbe104e43085dd0bbe532c4ef435989324b8c4268841041a147c1e186df09be12f425d84130e2222cc1ac865f10c217742ef89e12b3624fa1acc49925c6214c43f884d06b2238c430860318ee196c2dd859b21f91c4624c92e310b22134106836506d21c4447188610cb2121409387a1015602b443a48e38bba177c43ac9772b3624ca388c49925c62134106865f10c2177c49b95ab05be44620e5c40d11c6279c3888267039617742f189448397286424c81cb13e2283c279827128051c462918a19066e272c24c836506d2274c4ed89dd1272276488084df0d92275c9e392db109a21d44ba41cb8e2213840e54711866e272c4bf871113ed279e50c8337139612644ef89e513ce278c28e910109be1b244bb852d0cbe215443185df1276510cad548e389320d941b488e30e4a51d47da492f8932464a3f1c1050fc5239e197899491c70d941b3883c91c31cf447148d191ce24bc17888d08f970d941b4865d0cbe1f2a46ac12d1c35154e2ab85450aa615341b283690cba197c47092db11a9239eae188e705de234aae1c2ed05f2313aae0c20d2311433e4e390cf12e525fe1b283690cba197c4bf4a018a42147c500497786ca0da44bb92db13c156a6138899492670d941b4893325b624fa492c36506d2249496d891aa86b0d941b4865d0cbe56a27fbc4991fed500e8c9899492bf50d442744998932257c4e253dd85aa500a4afc95f13751f969ee87e4ab7f10dc82c55bd85ce22aaaddc4311eb156e626e9244ab6f079c0c055b5a4a24aea41ec0bb07f10dbe41e836eab3b1ce490353f98e8618124a1c5dd0bbe2794acd894292bf12244db4499936e121c9fc8499090e257c46d52c98f3a1f8a938d2bd24e24b22ac0c7390dc9532eacd893ca97f063cac05345a68a532a9f1c0971709126624c89caa6b308040c781b4a3171b0439c86e8a0f71b04a5f495f86ca0da4ad0488d83da1cba3e5c94925b6257a072c5690c2e03943e5888d26b10b2633582c8a09f036c8c54ff793aa036cace89d49e1b09cc4ca4f03a0f63c3482783cf1e053c361e38f0c9f6b036c4ea4f0d87aa3c324eac3631faa25442ab802906c60d9c1b48fed1fee4f8c4b982931f6a09f44de84b120022754ab989b693ab00a400b89d4a7c725449f195b505ce248aadac9952226236c1768922a7c70da47fb93e3087e26da9f1cfc706d23fdc4a8834f132a4f8c15487d10fe248144e253e3888226da4e7c73927c524e62ef85dd1272566c4e750eb8ace174c8758868a26744cc03955b38e3a1c4c3595447a88e50daad8c36306d23d1c8328f759eea110484355af8a125692a84c36706d25422a56c487295956b605592bf841a033a94ac3fb0a2149de10692bf0a65443e27e82030e6e12248f792770a6125ae0fe896b13fa4a544ad4a1d894a02bc24249bd86ce0da44c4910f137925fe4bf92db140926ce4d9852c943356b450c8741143956b639d873d142956ae1328994ab5323cc96d8906ab4f40347db829b1f9156961b383690ae9568e2ee944a8bc3))))) (q (q (q (ReplayFast.packedGroup 6 0x9be1fa94fe83931d1490340b38bd21d2c06282ff018608dc05d81f503de07840a1852906c60fec1fa83f10c1e0724059826f064e145c326817f0d321cbcac786d50d4a19dc28b957f078a004c0168379001a0a4c2ae886110c64b4ca1f8b3890c7422478a83cf20e9193603e803d078909be193816f0e96145c326871d04dd19360b9874b0d5e47541e240b383920fec1b180c3017607d40f081e90a5202cc18082d1250a01f400983270a2e10a45ab864d18ae34c469d8d37021a34d2059c1c907f60d8c2f4830105a202ec0f781e10a5202cc31786a50d2605fc35c80fb16ae0d943268cc31a62350c69d8369139d193632688ab2476548a3cac4fd115502ce0e4860f07ea0fec1b185e9018a0bfc06182370a5202cc2a6c3270a2d02ce3a5830105fe0b4433b8143064e09bc38e86af090e05cc059958f27d60dec1bc800d214252242ae9523062e0da44308b3484df0bfc0fa81ef03c207a439786650d3205fc32b831c83930fec1b185e90e960c040fa852903921cbc34985130dfe0cca0e4c0170a5207d417f874b0bd24f9c30783f107ea0fec1b180c5018608dc18082d1017e07bc0f4867702861c742c8826f0a9a05ec35281732b1e144c07c8795002a00b48a0855d03920034430886317462c645d4923b1739218ea44919f1d46522c1eb8c4290c31d6c7dc8f3322e61f2e1228f8c8f2b005c015957f135d153600b80bb03ea07bc0f085290a9a554a326ccc119922d2c65e910f197d153600a8027299a53c22a2ce8f1d6218647604499889610d482c43ff888e1114218905c86d313ac28184f71add0d8e1f8836306d20c041f3c6db06650da61f8836303d213641b3c3fb0a310d96101820103fe29ba1b1c5e90e9602ec06181f503de07840f485290d9e136c39786230d3219a48bb917b002601f40bf4277844e1b6c18e426f86020cca0acc4db09aa1b3c28c40b397ca2fbc5f593ff178500a63a18dd4804b081ca6d8e1a802f271400b8741093200943e588c12b564b8c106893724a2248a012c7cb2b51005e4e38017124600a4012897311820ffc13789b1126e02cc2f1822b04b644ac3f68847138900964ca82771181007e06d903e802f00a44b98923004a00a400b801f019201f42a6823d02b256ac49b822b1d290566064864d138900964918159003e00a42a6823d136e00941b289c6804b126403289d5004a0d8c1b486a50d5a05cca3e436580ca1dfa17ec4f3115505660ac8275138d05663ca88da805300941b382fd06ca0da496d8029138e09d44ca820707ce12642a287f10f261e540ac812d13751e56460806d124515164ca82070a8900a601488da8aaf1e0c3f983468a8b0f9c1a34367938e0d9c0148275004a155c2a991752b360d941b492db1246236c4dd812d0a89155e09381ef2b32248c46d8545840e151403688c08a8b0f9c24c81590f2a1e0c4d8913111810d9e4ca95ab005215142a69175209e09cc49685af207d00a64e380250cd60bfc80e94dd10c20d941b492db07ce12642ab802922ea17ac4e289b7052a0c3c9ff8367139a38a435c4861ab5645d2301c6630c051f2e24c94488f7713dc8a6464d9182082c24c87450a6a1eec42989b10f06566c3fc893687cf0f9c01288db12461f2cad5917529ba19323e5c2e712a119364b982d512a10f9e1f382d10aae00a414a87cb0c9a0094335854d2b5604f23e5c7cb122e0b5c48d47cb85da0b844a447bb815a1e923bfc60f207d1c463fc877f111d1a1e85a87f88cb7173c72943e787ce193617982e9122d154e33582cc8a5b1cdc29843e7863e26521acc63b05d650ea0e5c033226500960e58025064e26220e5c9b71396072c4e289cd004a26f424c89cb136e13d41ac884f10ee1cf436086e886cf26ec20889bc86b31cf429642df808e01ba0e5c6331399051696d84a2804b072c2ab85450c9a00944fe836306ce3c9c7899055079e3c2a012c0250aa6272c32d890d120a1a1cad588eb132a09cc138890f11d24b0445a4025938a009494e865b1396051416f89f109c60f9c4bd82d912b50b7e4e5865b0e661b0c24c863309ea478a0a2d29d0cb6272c1b2836913a6276488089d725b60d62012c36706d2072c16f8511028a272c32d89d313b61a1c4ca80290e22009409a82fb21cd009632d89cb13a618cc4ed8029003e009400b929111b91c4616f89cb0cb60d664ba82d912a50b7e26e89cb0cb61ccc36183370932142c1f3871106b227dc4bd851d05bd1c464e5865b138a137436186330e6612648f146878d86083c78e42df8d0e277c38887f510c6178c16f893c87cf272c32d87330d860cdc24c836506d24b6c50083e706b227dc34389df0e22218c2f1893d232656aa388c8550a591a1e24c959b07fa0fec49e88c313f24b8c2ef914a87cf0d941b492db1402272c32d87330d86155c2a281cb0c9a0cdc1b386330d0e28144bf8a0f218a10443f5907720e6218c1f3894313ca0fec50a468786ca0da496d86870cb61b0c4e58f1d041a083cad488c68d0f280432d89cb2202197431987330d863c74374820d041e227c46495ab26020ff44a085e313c50b7ead582df2139154e0e589cd0aa6140c4db4553936e272c31981cb0e221ccc36186e9114e1e744528895031a12643dd92bd11a2154c34347bb92d6234a388c5570a8a072c32686c313961ccc31986e9113e) (ReplayFast.packedGroup 6 0x10be00e801f00f6250449b8225044e4f5c1a7894f0f7a10240f38559044e009c1128f831e52038443e842f06661bcc37e917709ae23547c8442f844a089c7c18f810ab2009c1878277272a10bc3db8f8d0f8e24f243ec5590a8e4d7a3dec07b004e00542d681210aa916b61128f97044e08949c94555844a3ca2204c027002a048200ec9c9003e0d3c182801d003e0d3c112822727ae01ec11282271f060c3416885550b5a25344cf89a1041a1024247829d1f1e05cc79445ad8aaa1cfc47987f510aa2704a5993da8aab231445f401d844a089c9eb801f069e0b4403d801d0aaa153c13a952d0b5a04d410b82cf0e4a036c06b893b0f7a0ff4a59839711e20fe44d08b6d215223dca4447bd84ea007c1a782d12852251c00f834f00f6228c4d189991c5a1ef48f545ada1a2007e112801f0b5a21f200fc227044a0b244b8807b044a3e1446582d5116e089447f801e9197032443ec01d002a01f41128951207d01ee112822711c64f5c03d834f05a2228c465899f1342233c13a89a30e8221f446b890111ba04b49218535048a479a43ec07b069e232c4d088cf04ea268c3a088a30bbe089411388e327ae267c168813529ba0b3c4d28659091e167c43e868a919f01ec1a788cb1342089411388e327ae267c16888a3117e02ac10688cf29ba269439e848f26ca14d41229188919f268445f820d114602ac4cf82d111ae237492048cb80f60d3c45188e5044a089c47193d705a22364a6e890b118a02ac0e488bb142d231646588cf118a123ca24490b91c60894113807b069e239446c8135059e1c7438a865929ba4f5c168824512a6232c107890a92a7082c1a387f1112a242c50b8a030e7e4eb4a9f89ea92170d1c3f888950e8a512492284dd1216257450486850c5e18d437f8a0a921712244f548d9844a089c9eb82d112020d1c3fa878511b2228c485806d0ff1242e46588c509225122472c8e300f60d3c16888a304ea254c1868901126e0d1c09387f310fe242ca2488e51426250c12289349217089411388e327ae254c48589c092c3047c199495384ea089411388e327ae01ec16894dd128f52cc478d4491426285c458859f1f5d238e451822b12e122f631e84f50dd101ee451822b00f6251c47188bd12a60b9c4b7832b04e60c7c19688f1130225b44c281ff0e6a0634361959f12f1256e27e8c7692a701ec451822b11c608944a88f9312a6228c11588f1128e009c00a812312f2255e0868f2e92a7228c45e80ab06560cc44b7959d1309254630789498a8e2522471c07b114608ac138896f128e0b9c112801f04e225bc13a89810e860d243f9887f1146177c471407b844e0894164807b0b5b09d4a96801e80f7089c11291a3002a007403d903f0a8e0b242d649498a9e16ba4a2d4651d2d250e10394a892830d3c181493f84863e9249ec619051524ee1418dd703f124e61418e0704863782446c1eb111924de11382252acd247e101891e8927125c24947bb84061eea24cc447093124d62ef93f891030f2444042e584820b92499c20f22310bde39f82f692631d14a1b46278c4e3a4a497c2fb25bd01e60998078925b083c51649298cca4fea493c745295d24969c5913e817b005c12b88a30179248e10191ae923f1cdc941449383fa408a17bc2f7092512de0fe84b6923713e488247898c3e1e2248bc5012949243e227948e921b08042da40a38e7e028a485c8d9092226e2484c559004e45dc05989b4920f0b6c45548f791ee13ec4cb49058bbe47d2481c20322892406a2989a10412235a47fc5470a9e4d8a479c227044a0d341a49205040e0b4449488f311c923f60c6959e91e70b6c8d1897c914724d413388a291df52dc7e348eb84823e3a2d6c54f0b5923a62cf860491cf04dca7f48e38b261812451c8a304d224d2451c9351146102a470c20b005123764d088d70922267a46dc0ad240d235646d8a0d11aa242a46dc8db1212137c48148db89ca13dc4f748d589d627d2469c20705e600a2468c1e9119b0c7419948c9a91639f2463c2f325b1228e06285f5299d20de41b88a29187041403681568b5b183c2d642b1aa720ac213bc1a704ed23062a385590ca922ee39f92068ddf082424b85348ddb1bbc38086ec916b041c0848b348d0f1a1c97248b3807215a48aa48a5848a3e3a445c49111a921d6348869d0e5d21866908b6109e2345241dc453088240ea3efc7250e2e1aba2c8c6670b211f7601c80e31c160dca388cd01193633fc9588c7a81673d1c79094ad1ee9003600b80b3001a152c2ac852903ea1d2c2f4861b0c46496c332862d0a861b2c06180bf248e1c1436992948e0b07840f481c6801b02cc06280c3017602fc13783fb07ea0fc4006446b996231c465992b11921003600b82ff046e0c0416881e103d2029433b8143001a1f74923846b00ca05ec0e387df196a2f7453c8c7d1846481c11587050e211f7e26e88ab195e32ac65884891e051f764e089af13220bf44da446b86020bfc16881ef03c205fc24386a508d64dbc61c8caf19562f045328cb1182e31c4279820d27ba1f7c297446b9896340c5ee8c7d1a1a308c097822b0cc64f747a287dd081e20ec235400d846e193499891d706f60de4a7b950f2142004c2ae800d09ba0a4c8bb886110c7312c4558c388c9b00f403e43638e72222c1a4426f83de09ba059c1ef0166)) (q (ReplayFast.packedGroup 6 0x1f6a0f6c7db124a265417287210cc607dc0f981e503da26343648990932b183c29484b493230614040899513320bb471549258e421a8c2b586530e421a8c2d847cf8e4207cc0f287cf124a26440bf89950fb626744cc8dfe933b382440b80069333149c78086a3132e36dc0a88d7e932f052c0a68d84932b0b9433190e48fb70b9433185250fb526469898720924b4e2c3904817848a360a3edcb2117ee13945fa47cf924a1c82172c7210a4e0b9421e84310f9e1f6c83e856f271237223edc7210f9e0b94218843d001624946d047cf85ca10e46f446c98f861c82172c7211096198c4b783c30f9e38dc22984451b8a397c40b80811c5205c46c486c91c12001c17292488f9f1c84425856f0f9e4e246e247cf9ba21c8638c872109ba1bfc33187db0f9e2e0a3edc52506d21f6c26f84e917191f6e2928369171613d45c447cf8cc614943e787db16f91f3e29287ce931b198c2928c5f18ba139459b498ba58a0d1a4b8c5271a21222e3598f008f871a848d346c990ba469c350932b1cd2114471b46638cc613740f281ed038d198e198885d01f6198c3e184e90d92149c4b88c6b0656367c005888b1c52262c72f81730d5a129a4c5c5271ad2122c2238d730d4639a2445cce505ce301a3e1c6c90cc613740f281ed0a4a0c941958331038e319c66e87c305ce30023e1c52518ce35bc31e873910ba03ec44587c3086238a46cf8e690d46002a3e1c0fb0a4a319c2938d6303ee07cc0f281ed0f862c544c58d971c5638bc350800a931714946338ca905fe05cc9568c8d04fa387a3e1c2070f85222e29385251aca194471792871ce11b26331852509ea137c44586c906620cac670488b8a4e14941988d668d93238c331c5251a0213740f281ed131a264419883250656071c6538c6319b2198c1738bfa8cc733642938d5518c61d14364820f0cc6322c07d81f30e4e42743f887ed0f261f844459111161a09ec165901d1316123c6b049918662357a4c6c4e31a05262e07d90b71bfe05cc356830c92e3149c2928d691ade10446af496f92de0cc44b846638cc60b4c13e9053069526261348c26930737fc4c18db0930f36dc69c86ad1b91260e0b98de292e325c4292897d92fa260c69d498595f62bf424b8d2c9307350c2748d3092fb25f427a84df1a79260609692f492ff25ec5b984e316dd25f669984e31a5d25ee27284fd1a7904566d881151c2d25be4b8852512de25e64bc84f728b125e65b784df16d525de02280470ba125d66038635180925ce2b08e1692e325c44b98da9079a39624b9c3d7079636724b8d15112e239041eb8d9a92e30f441e98da892df14944b78b7d16e2139c5c4496f8a4a399c48b8d3092db1254566496b852a0b3a4b3c37b06f2003c87f49638bea14a41a1939a92bb18f428186e892b3198c5bf495589f222aa4a9d3b32301193e2b586a30c9d253636793b692431dcc99148798cd21aca412c7571dae0aac4a647c3825a1e8a1c4c35d0711005600a89208f0f3dc48518f5c8edf1d0430243398156203212dc20d01561d0428e85df104a207c3e18787109a21e48a4825b01a2033c29993030c0a011401783d70b7a157c12285d510da21cc86987a90ede1dec9ca8ed700e64c8c0c6833892a313ec9f1494faa4a432499f494d8b4a4c84039494b84de05fa4a3c50b033e240249ec56b0ca924de6238c4b0912311202fc05f1cc5238617588e08d971b2c0e3490b9196071a480c213038d23fe0e881d5003d23f6061802a91ef14942848891232e1cba47ac20d1e3923ce36188fc901b08348cd4389901a0e22478c319066523b630394f5259d239639287170d61238e244944891bb13e49dc48d9807e4c5a46bc5850b5d23560189378906f161ca694603906e180a00bc0172ad9034e00b80d2919f005ca8b46d3802e1b4a0d2c0170349232e00b926a918b005ca5e48bf802e537a45bc01729f921f600b9134908f005c5c347bd802e4bc23dbc017248d17be00b85ee8d97005c94445ad802e41a22adc0172349155600b9140885f005c88442b1802e1b2a157c017216109be00b90ae80f7005c859402b802e00aa013c0170ab5007e3f887ed0fb21f84158401d9db23bb200ac07b003e0d3c00e82ab04de0c141578559004e151c112801526c23ca2157c2af085e2304193894b021a262a217c8c1064e0cc447a42af844a375c34f869305a2089c15788c1066223b413e8f82855f0c3c14181ab06661bcc39785d7055e2534086899c855f228c10083470fe21fb43ec912b04b60754157827d129d09be00e82ab003e0d3c182801d0556007c1a782d100f6151c112801504de10bc07d85ad128225344ac88ed04020d1c3f887d925c2257425090bd1e86407a217c26f00f6009c00a81230aa909be00e801f00f60cc413785ad085d09be155894104220d3c168828311461564013894d12ce1ce41a487f10fda1f6489592e11c5a25744aa9561085a067c137882c885f007c00e8331064a0d3c03d82250f7a1edc2178f948f6f089c11289a9130e1edc4ce47bd844e08944fa898d14361ede13e863d202910be03d8555038a06e400f801d055625040af821106620a0c4518225108e1fc43f687d922564f74716842f1f221b8c7c58a0b13d209bc0fc442f80f608947cb401d803a007c21782ff12e110be03d82251f2a10bc03d82251da9) (ReplayFast.packedGroup 6 0x35dc3c58769268620bc58242e587320b440f981e505ca03ec0be91fa85cb12ac33b8d83018236c432784171c121a849958e171bd20b9421f8eae89571c9c2558e091cba190c6d8885d28e9190e1cc82d11aa512ae1cc82d103e6149c0f2841702fa129a20bc59313190e6633e91a71bc619f43958de9082e38241cc8ded1b2a002c708855f0956121c33b86a51c2e0b941a78e2706ba18fc0608643110e216c4f9936f13351cae6ca8d830cfa378c060872b0cee1ab4352800b1c2e0b9422b8eae8e57469c33ec5d11bfd198e293852516e9193e6fc885d1b6117460608527126d1276a378489092e2bba20fccb109222b5a20ec7190a4e1c9c425888a86e715a44b7436da43a09a48ce41158a96194a060c36d03da38140608115038a4a5a08ac0c106e60db40f68e050cc6385c6d88443022a19dc3568e0912e610746f483e10b99107631f81ed1c0a14a401c8f9f100a1ff43be87570b4217e4205840301920f746ca8e11062637ca08ac1150706030420e872728e9105e29386ad09450e662938529073104561b9866306c2149c2948e1705ca37b42e88db11cba4ddc2218e091b0625cc08a87fb113637a41cccd470a7e35f208ac63f043e216c2558e1081830dcc20b8dff022a03041cc80431c2e37b46c185d11b6200c40a58e5d1c1218fc4b982450cfa45c21ccc1150a4e14a41c98dec8183030424e4115818237fc20e837303da381470b82e51bf2118c21a811510161d7420f80e323a236c208acdff083a37e408a8ddf01820db43958dbb1bad03060f68e0503e6079420b817f038a03ec060878d01d6048c0078ded1b2a0e6400540c183e6079420b817f1bfe07b470281c501f610741b981150182149c2928e171bf20a8421a84630fa6353c6a892c916f112760f691d11c09105e20b8db106da07b46948e04882f10742948df91bfe12748b6841708c637b220bc41d1bf210dc20b449d8e320dcc39386af1c120db470b8dff069e19f41b9841d1bf2385c22181ed19ae49146ae437386da07b4702884b27061bf43b6849d0f1a193c70480071bf237fc6f484410072158c1b987fb100a1d4c3b8872b1bda4ddc40b8d8312ee23523c6c1151bbd1db60f68e050dfa3f7c1b681151a72193c6da449d83da4e84702441d881e212c42e866286fb00fc091436d8182378a08ac0c11bc60db407080fb04f607b4702852506fa382408a938310961bf40038dff1bf210dc404841d1b06205c0188045029623543b6878d1702043a20ed3771bd90df607d827b03da0df4702436d84f603040f68e0506da36dc69c837da9ce04521b6c0c11bc607b47028fdf216e385c0e2836d23a221746fc843502de360c1be8de9235a1fec413841d1cba37b21bec1ed06fa38121b6c0c113060202135d1a917fe3012060c0c106da09ac7048243000d09ae1b687c31bfe0db4425848704d603044178529048609047048df91b06118c8b68dec84d70db406082d505da0b440f9852703ca1c9c1358229059a25c40c08ad284d70db431780c105ce0bb416881ed1c0a07cc29381e50a4a14a44c881810dfa2c445878b0115ba2c4c36087370dd2229c44f8855225612747168a2b04d62afa4c8c97106d920be6fc84630ba10db64ce882f01d6030417781ed1c0a07140f68e050a4a145428981230dbe0f0c016803f10ba37e470b8de906da10fc8e040c183da381429289950182267442e882f01d637e470b85d1038a26448c280810a26048c6c18143078600b401f80471bd201cc21f92f6932303044ce81ed1c0a071441780eb05a21c643938dff0d6607cc29381e5132120be4178dde8183265400387c305a21c9c0f980c1059618844d081ed0dfa3812060c995000e212c16881f30a4e079429489710302375c06091e1132e37246e28dbd1afe118c0a88ab2932f265400389711bae478416881e503e6060442585271bfe37e42e8899708c62aca4cac2d1132a267c0f68e05133a1bf46d882991bbe18844d0c7190e4e194449e86b6933f07b4702899d0dfa212c29291530d42145469c81ab053236546fc8ddf006a188432a856f1c2237a46ed84412745267670b829f1b612656168872703e608a4166871912e22654358932b12e220bc42e8df91c2e377c6f492ad087e0c3c6ca8ddb22b238424cac2d10e4e07cc11482cd12e220bc6ef89952559266601d8122932b0c7c54649919e02048c01d8184931b03ec85b497183da3f7c702496f853a3d22322c807104e19121ccc5270a520e62417c29b1c2d0e662c183989013118c395934f26311f763ee82ed05ce2b5a3eecaad05d22f020fbcd2103ee2be23edc8091a311f3e2718b248f9b00e4088472b88c6441a390c6ad02e60c2a364c16f00fd198e2928527022a20bc6fc4577874a00243e642e58c2a185c1728df8895716f46ed436d8c2618542bb8df885cb446c6ef41f78922344a0f6c1f70e420b9425581ed0cc50b9639081ed000e38241b681f70a4e12943e78e250e4207b40038e0905ca25bc1e181430d92361412292f88d93050c0f68e090f9e38942b18721109638a40fb82e502e234e43ee81b11b2d0db612187da83ef07dc4b88dfe83ef1c840f687190e4e1adc36482e50cee001c1148e090c7e1f3c4b783c31bd2158c1b687fd0eae16842fc872b03ee0d3c06d892584c609e2364c1ed0e42198e0038e09102e))) (q (q (ReplayFast.packedGroup 6 0x2b2a336cc3b2892315a242c135068219d496d866d083a03d42424b13a7ae53d48c049f39e0227cca7a93d69623400c1238ea4899f08e42678236961f121c585cbc128922f72267c53f26ad12160f38485099e10b2580cbeb28922f0a57ecbc117a62f748b08b1c95f733bc67a8b5709fa0ace1598cee95df32bc9b78d0295bb2f045e98be312aa2f72569cb3309f6312a566cd31115632f2565ccab26de33ba4e3c9c7246524ae4958bac957f06344914ab3a1ba05fa551c5c9004d2a360f181f102f928b637a85188d171cec3454a2b8e7a1ccc6b84a298ad251748094a2393963dea510c18f19291b5639287170d6512ae19f841d09561b5250dc8bf0d5d286618c84c92b15285e27e8b4e847f46ec358866b047d285636d93b4942706840fc80ef063928463119176941f32ec61c86351971283659d8aa31615282eab190e29413001c1cb4a0790ea08da502c71d062e0b3a4ecc6f513b1280e9e584269403271c20e49fd8e3a0c5c165429d9f9e3eac14e8f2e93f70c3416649f98a9645da4fbc1bd07c527d63a386c893e7121ca1049f18ba208f24f7c2bd083927b6229883693d720dc22b91988dab1b5401349e99e724fd480349e7895a53e425247bf841a23d438487be93cb327463e8d2105b2347a4f1c4df09ea33824f0c2091449053600b88e482930524748814d1d85277e77f8ef707963bea4eec62313b718fc8bb49d98df610724ebd42d1ecd0f1e7648ed1078e3b2a4eac211038d274e4e9845308aa40c24e9d02d08ae412a4e7c4511ea5273622b845520bd272e226844f089241aa4e4cf532096110c81d49c78ce619bc01349c58de610722e3c5c7083926f67bf906293771cec39e8d1c93731a4c34f841c936f3f5479c84532001107e20f8cb4936b1a64355841c936711d420e49b19a06508c5ad415182c205b40fc414982a205247b9415982b2144a4d7c71d0e261ac24d4c67b221a14424d2d4ab1691268e108882c934305d40b181f8919705940bb81f888cf232c0fc41cf90a2213441c884108ce11a438481cf0975267e2b78aca933b26744cf8a23021a28824cfc107021228c24ceca2914a6041451b499b9e124d724cbc213033a071a158c74705621bfa4cacc5b167231a42ee88ae8b5709bc87a41a5834a135a2a9c553059a16042d5465f8e521c6c35941258cbe04924c8d35d0ea21dca4c6c6630525261e26889838b8e0f024bfc4cf1119217e3518e32902b1b4c26c475d8d9e06a22bbc5650b760d7c258861510be14f440a875d0aed0ebe0d283af012125de180874d0d6525ce20e86ff067e0cca4b8cedb1f9206c4797496f89fa138c5af492b97522e8c9d58b98824b08ac1718124921b078491e489f868204d40fc46d787661b5ca8583f89137125c08482e90e8a5012445d2b92426477223cc4790982130c4454891a502475c0bf488b883a001c73643858a060e12443c0bd04c521d602e805903f12176010812087330d0c1a083990505212e33484a10d6520de41b884b1ede11447ac484b887210ec7b14837a8a23dea413c6c32a41017e02f8827105f05440a58f2e904f3a6c0a68e8a80bf27ec7524007800e017a40bc007106d1b2e00386ca9017001c43a4809800e4f9a08ec00702391f4e00395868f87001caa7478d800e472a3c5c00721bd08be003822e852f001c14b476d800e5502397c0072a4d1cae00393c48e4f001ca2b466d800e19b238cc0071c41188e00386228c37001c30d46d9800e4292366c00723e11b2600394fa8d73001c8c7415d800e057233ec00722b519ee00386b88513001c1444663800e496a327c00724cd18fe00392d480a7001c0294613800e1b322e8c00722fd155600390fa8a53001c89e4527800e1552292c007112112ae00386d881d3001c074441d800e1cba0fcc00703f10e1639993ec850f0804a70890c83e7084473b818083db0bd424a85be83cb35e40f28bf709222fca0f2c497292d044645f86b28183001c02f839480634b4c4bf400b806a3cba003c5d1000e00c429384a303ca07cc00580fb030219ea005cda1270e002a027c0db0d9100c600385d100624ea46ff40078ba203040f6867b000e0b441808c4b0b7e30e2003c67b028619dc255803101821c6439380070d6605c402781111256159c2b48e7a822312ac0608dd3087e1854327404f806219ec3938719000e1acc0b886b1028619dc294852710521744255835b018207cc2928111223610a421382cb01be0084309855123c20f041438dd3130e36f43318db31b82088c156804f1b1e0e1401b841c850f14a42938031105212ac1ad80c10072517c7238e2f1c46386472d8223055a013c6d58287083b021c9364111895603040f68e050a4a39a46e28569238600e422b86df17020442003c67b028619dc2e884ab0062030438c8727109619f470486b7000e18fc2b181711a7200e4495841d1c52367c725824307924a3233ec84b0182149c29286a11cbe311c6248411188919ee8f280308c9f363c01b91388c8708ac916457d892e3192255cde9006207b4702852907c219ea20ec03103da381429483dd0cf5105e2a585430b5d0e6663e822b18450b962be885a806307b470280311b623f7c1728dff07320b440f981e5030a1c642938727111500c66c1803105ca37fc1cc815105a207cc0f281850182149c20e8df9086e) (ReplayFast.packedGroup 6 0x3bc224fc019035221d21b7c36f093d3b4609e90d69d9700cc0374ec984ae435a761c5630ace4132740c44b089a3d52323c6b524fd190677e8e81048a3bba29bc6470a6e1902757c3d51db536ae2ef8daa8a4f1a6c347852685c306e443a42d785c23abc16b4ec18cd21e9a293c5270c3624f257bc66b0f4d19c6a958237276608e409f867085e32bdc1784eb38bbe512a57bd5c3158a570c1778af685e30bc45f04eb18ada52ea5d8caad17ba125c5eb42d7955a0b5c5d84eaf85da0b545674e97975251245ce48eb91d63a92170cc35158a0b845cf4b8793da0a521b4c36909ea2e1a68dcd1b1a051e1e8518787089256ea3c3d0a32b7e1e1a737c69f0c3639ba749cf5b1ed210e47b84e2f8666285428a4d4fa5e638ba583cd4f160d288e51189ca9a9f12446a74e919b823fb2747ccb90b3e32da73dccef0b7e32aa739ccbb196a138c6594e719a0622ac6574d1b8b7e32ba644c4df09ea346a5bed48128f5245e48b8b7c98632fdc6448c310c863512737c6dd1371355615b831503f110d67ee8fd5086a3f4a6a7cd5509c6353a734c1c3037a07e2733c6f30cf9398e394871b0d5d2ed614a93bf0e3127b60778bb481d303a409049eb9762560c5f0483793d620dc22a89ec9cbf19ac35749d793ae2ad272ec10512452aa67cc8fa893af275c54b42f1973e0bc455649d7954a2aa43cd8ab8878f0f1c4eb83cf07aa3d5a44ec6171139396e5ce936f17513966625936f1871392e37886cf13060f8a723cc7125b53596261851292ff25fc6b24e45a41a445a5c5d42b0c4203ce07980ef17160a42720cc4f173e167c6264e378b8a0efa717d01b0665382e3a386b09ba73d7c7058dd2958f30f456382f3174538ae5768c45020a2d6a714c6550b8f4efc30d45c58b8a171a713cfc115d938964c18e6f0d91055e08281569c4712fc2144e218b7a266a6cbcd8f0fba365c61c4e1f93ea0c0a70dc6f31bbd386636489f0930b2614677457d8c96149a246c48d0af9385ea418bea9c230bb45764e0b9ebe391422990989c131c2c9254e0587da4d449684dff83c20fe2500c341140137e68bb80b29be719cc910482797c62eec5ee8827163937b62a485410b5d37a6a368bd29bc713dc27a8b6697e700dc5f94ddf8e3a1c4c357462d8e4a1c7c31688469bb710e48434b79978e4dbc5fb4a9d96fa2de42488a9c9baf29a42df8a8a9bab2f4c679859f19e12b9657294989ba741bc22a90669ba3453c2e84dc98026461a6e2cf39006a3b926e0c857219a4cfa4c0c491130125ae09a896a86b3122c1ac48bd8e6e22f26dac3d51b69301627d8c04939b113c4e6497b89f625ea459c457116536f601b93a29ac318a46b04a2b8e7628aa36bc5ed0dad0f7e25f83df0a820efc0108543085936ee00a80268ba308a42e84db78b1a10723eac0330fa936d62de90ea9b67110c8df4db181b622923d1c2070f4536ae27d8fb09b5319d49dd4da7842253426d1c4ff1719367e5b98c0516f9288e2228a229397367c4e5956a9b433d2c22b90249b3f417c83284551eb536766ce8f4d086e40a2551c0151545288e2258a229b3b10cc2268f4e97db004c36642f7955e2f0c5f68be7163e0bdc5d04d9b9b362b8461f82ed1795366e6cd82e905ce2ad26cdcac905e62ea26cbc2f3158936563d7824a998f365466382eb1a7a2fb2663cbc305de331a6cacba11a7a30ea4f6c43d13da41726c7c7dd173d31c631593c1222d22864509094979f2fac9b78bc2976b03cc0fc4baf99823a1a48ec2e705aa31c248cc91907a20f4c6d349199ce60f546d1491392262464169891c85b332045da936f179e2ebc5dc8bd105b22e726c6c3cf206936266a0936f198d301628085051abd2ed65da8c071752301416c8bbe9aef35dc5b24d85851e108c1484d839dca0f3c7f6439987322f726bfcd2116c2312c9458d029afb32e424a8cae9547156c5514d7984122b62115cbc1182e08ac6384d77968a2d9c16c8b3e93d746644f591b5106d2dce9668b72921323044844d71a4a632ca6b3c7111889359631f87c296e7548c27a84f716e5257e39b895f0a65358e2438aeb19ee36345ac40d98cd255d206ac0d901aa07e26b0c3170521357643a91229aa71304288496d8e7a18ec878896c9aa3035c44f4d478c3649e269ec2e705ea313a452cea5114a400a200c40121ed34e639f83489a6b0a0c6f082411b0134ce89b8eb29a5308a411c85d18506174266bce7919ad33969eb93b325b5335e9d992eb07213326262851092a7254c9eb4cc197c62f7427e8b1c8123079c04882ae997f34246818cbd89fa2d6a586caad17c62ec45cf8bdd17ae04ac8e74b098e6e46f228dc5630a361682583cb071612138c5864ca9997a51246984ca7845638b264ac6b102f621c2645c9791a7634c42758b7092f32dec4bc4c6598ca2c7c2798b2098cb13dca054b9999d62e646794bf380723b1a572d5c317e60b9c1778ae497e72fcc6274bff84863e1a5f9c2f905ea2b0a212c425023d2f662f594a69733123c6774b8b867e07e2430c86112de508c5b34b8789be2e2a5c2d3130d612e0e137802b01d206025c0ccab28da0b6ca6e8c7896ff315c2df8c3a96eb312c8c98c3896df2f045ee82fd17ad2db65cf8bc105a62ec25b5c2e7195d2d3e5ec8bd709122f725a5cc0728922f4259dcd21166b512465d4b15890e)) (q (ReplayFast.packedGroup 6 0x347c685c59f1a3929be4558cba922f0804014480f8192245c3ad8fb91e660b7c40780b085bf1d6c16f8f3293c32d846118cb50fb7177c457448f8fb6123c5ae84e51a1517ee2fd93c2925b24b44f04205925a355c1028a6e9ae7300c5f585cf180d03e60f780f9017d13c627884fd180135be305898c9abf2e749228ba89aaf24b44f08ae0942f285c96b4cd7a91223241eb919e98ab315454749e1841a27824c6ccd7131913b66af84ed1aad1f2e19e90168b871f2c75142559e563b1c79a80850b8609526a4d47d1d192a666d28a98971b10f48144b898c7635ca5b8cf13066513be28e85210a463522219c4331e6d00c6277803116e22e342768b8898b308e4a4e914f1b6d1e5e3cb8c5f18d613fc62b47978f2e314c27a8c588f2f13cc27c8c62825b04b43cb4d5b9f163a9a511c4e109f2356a4bdc4f309ce13fc6b74577879615da3c3c487144513be4bd84ee884b121c3c341a38346109264ac60f02b5261e0478986961b13741e242d785ae2c3247bc74711ed15de21d857692db12544b647658e8e32521b4c76506d23eaa818c8650a6d0b86170854322f53fde042932322d209426edd0a72061315662a8ddb18bd25e67fb8c0912f230fa837c0bd04f141ae4f6828ea0d31f6494d44efa82e13ba248cb6116ba124454d506580aa1932812cbb70f5a409282fcf712122110c84242e19062067c1704beda8262fb4147505d862a0cca82cc3411cc60c1282bc66927e141560df81b900a5414e9c78fdd0ac23f62827ce01036236b275ac47308e23ad266bc33f051d3056199833f182930b6682859f1a0d0d461a8874e9857127c8914c1583f223c420e4c11a7ae335a301cc11182a30b43018c2aa0870c042d944ef9a8613bc6b7504197c656145ee50358e1647a2817c2030a69405e1a083029f6b00cc01c8e8a9d6714042798b6095a7405c68449799d66310248bcc431872312c56988aa8b8f171c329481592f23ed448b42e1a2f620c42a58814855f08a411b828305c24452075c85d02420abc07582cea0570adc15c831b111a07e2812d3b3046e527402c83f8930326046584fa591562e726bac38d230128ae51587370e8235d247ecfa5083902fe05f88fca04709c41864ff7a6de31a47fb8c0ca03f2294a354f4d96d23d320e0c5df022d06ee0e081bb03f12176008885c9f4b17442fb4c19915635f2321cc1918ea190c6654f9199162b3218dc1f906362e1a6e8cdd122453e367c68f911f49406e1478809052227b41fb93be8933188c8bd43ff87fe12627d2d4ef1fb93e3680694ed1fad3af67c682789bb731742708c5287ff0ffc6ed84511d79376e1ff8ddb20c931567d28c5509be315a48bc979122e322a80bc4e31a0140565768bd700da29da549d56121c60c12547cc3d1156317a24cd597093241ac219908a94c7298c52d8a930c062a3a7fbc5df289d3f7e2cf86009f83167c88f4fb59916139c2808b88978b2f1410495a29f5f067c26a4fab971a13a45c44d9f9b3e548a7d4cc3d26de317a7d2c4f309ce319a7cfc657052604c40bf4f99841a494207ac0f529453e4e7569011048a3e5a7c8c45108723ffa066c097019903ce07982929f1b39fc5db87ac9d7b10ec82b4e899cfa091c7744c6f98de174a4e3c2390ba21b443ae45498a7e15242a593a5138d1d761148283047208dc50385d10032006c3ae4e839d123af41eb8e829f17091c8044f7b837246427bacc4b289230e2046c08d0f6d2f965f5957717c91dfea2489a48b471dfc1398b0f0b453dce58d809714813dbe243946a9ecf2dccac68d429ec708448c881c69ccf0f7428c40c19cce47f2003c00703f2030405f802a9ebf03ac38c4f5b862a0b1a211c42301820e5400c81a88fa711c43e94f59a18e43da7abc2e917a13d5600d80c713d93d3e0a6867a9e9b0fc40fc45e7a2ee237a2f2c6f31015053600a85e50bce05327a5ce690a313d2681f8b0a8dcf1ce43734ef98cce3be2031c13f00c53aee1ea8eba9e870f547a14f47949216fc5204f4594824dbc52440638186018a4e7c9d31e9a273c7aa4f43806e1f22790c5bd0f9102460f780909df7301c9b78bd095132a2477d83d307aa412277dceff07a23bea3e7c4fd0f9d168e2d1860f04d209cc7908e271f8e183c2d182691e4219c46884f2780325542790c74b2ade459c3648d2897d309a49d945a38c1e09cc5f4874b2ade459c36485a3207e2db278ecb4f1615168e5f4874b0c1e1adc33485f90b4640fc5a74be984e6389c5f44ef584e62b925f4c60f0bf2168c58fd03f28cd2a465ee8bc1163a2a445ed4a9597d62f0c58f8be9152313944554a89a05e40b41eb8ef485930b2416e448b95122a44547848b15293a66756829b1d313c4e50a85169e1b003c1cb4e279dae2f045cf82eb85d62f8224ec49d1c4d2a4624a848915213c2e8eb8182893f006c24f479983fe1e622c5d4f50b153c264f68292976700fc35c42d397662f1c1698ba297cf2fac5f3848917c93bf60f181f103093be638e866515453bde0f091c49de3160c5044eef8e8252fa76cc6d50ad6500276bcd3d19720bbc61c4ed3ab66535a75ac97f03f13a06061921c9cf33a047a6844f206123ae4758fc68b174b3c1c88e790b160b3273fc5f51cfd168e8218eb5202e410477c902b048a168a588cb111f8d39fe06282628c83190473f82470482) (q (ReplayFast.packedGroup 6 0x32ac1738c42911b146411589f5222a3ae2268c4031a6a05442688ded0d2a1a9c1e2808f87de023a268d03f222a08da047c08f09a222321ccc0d704ce018c10b8399113e128c83693b31c8d1bee6ad8a891d06091c78f42f599e6307c6ea8cab19e22d5c2ef82f5122d0df606b821706fa227c06d80630df6537480e94c504ce203e88a8ef322450dce65a837319591d7644e8d1a8bcf25cc4f0437d8bce1bec250837d04ce09c406d83fd01ae018c13a880f0b26105c35090d722f603ec24385c71a6a05440c4893b0eba24744b9d06720fa5124a808cac927734cc577906720fa27848539072901f179c133827101b6018c243880e923b32d416d8c7c913b31ec16d8cae901f445411b903f0b8d179e37d837d01b6035c13380632322085c5468a07094246ac098827104ea179a301c6031851179e24385c7207e105c35089db0bce2df43aecb6b1889179e2f38aee8df70ff406b8063042e128c1cc858b1c8e227a1ccc275042e018c06d826704e2509c2d99115190208dc81f8f6e86fb035c06d8063042e0e6437d94c50e560df237dc39909420f6c1f0826704e2036c06b8063090e085c13a86fb0b26105c99586a12622276c8c884d50b8e1d7448e877f9872512459c475d8efe272457746fb81b6099c138821700c6108c58745c796da51aa211d03f1a6a281c11c91910a7e4e221ccc26704e2036c06b8063042e509c01f839906821ae21ccc063042e509c9c4853f04ea16cc2438239207e3204a35422b8992144a031c0d704ce018c18086a505fe1aac34c84a102ce05cc1688487042e09d421186fb08060f94115839903f21cb43918c1507f2535c28984bf0b8d0e660bd81732142018c18086a505fe1ab416881432826203a115c7c507e60fb460a875d03f224ec1cc8acb20ce4584115475d83d622344bf89d90d9e20dc1e28f908df7018c35686a50846414c0bd81732142035c133830105fe1aac34c84a102ce0b44243821704ea03241e183fd28d61bec0fc872d067e364460a875d0dbe265237dc17305a2121c83485c796fa2bba211c17b02e6428406b806306021a9417f86ad09420b4410b814304ea108c201837b06f20f94007853f0a860e5c079880e8847035c133806306021a9417f86ab0d32128410b827507fa0f841c884231b56358439689728847018c18082ff05a2121ca3586a50d561ab40b9817b042e050c0648e5920ce2bbc3ad8fb9113a140c27b810d048a34844e38f2887230e4c6c3839080c709c403182171aa20c12031c27104ce018c2118217094607ac0f4950f05a2121c9c183050ca204542e393d7064e4ecc61592db159613341e245c783d636da211c27104ce0ff40318275060a19441a086f90de6128c2e3867528322234211463993064ff22bacb1d16ca167c5b1406380c6108e13882750b660b4424380d71e46381c11743739692540465b40638aea0dcc1388305057235ec638842303d2085c0f589ed044e05cc0bd82d1090e09d4251947500c60c541f983ed052a1c642a186290e9e0de402086fb034a18e41e28a948aeb555c211c1e902f6085c133827109460dcc18a817321420ff41e181eb13da09d42d980c9060a31c414a8d7b176a4b6c2a5874f08461b7c284857507b6414c41b8bd7119226568cf926512890dce851899504ea05cc243814304ce09c425185b305a20c149eb93b325b63c8c7dc83731aca374c7898c52a14726541bd837904ce09c4007853f0946448c9eb8304a0d307ac0f49068932b05ec13883fd078605cc24382750b660b44a3589951b4a4dbc7dc8c38a12b41f48338fb113c13bbe6818d0516b63bbc680508b850e3452616cc2d17ad422637b86f1111928a67dd9012830f28a40c34f8ba9e61d6c7c58f32a0d318fc8345085973a464c5d4507fa8325002620cfb90eb63ccc62091729ea740b441d8f52a0fb32dca248d1c877b023c1de46d984520a0ca6291910db141de7d5817ca0eb1a842d94d5b9ab63f22268c4d1077d41ce3a08922a0db4b3ca6e84a2a0d3276c9df8a10822b14fc08a4fe38db63f8a833d06716c1391e72390eea0cf51245a4501789ee248a7f1d2f31cce136a7d5c04110f927be12f89ee9b5727b46d54f8b808e3b2a79ac1332ab60e5c2a7887c96bb41a442841259aae347c63e8c231a1a50a409249bb96ba2cb45b28b63167e26ec2cf81249d973b2c019915c9e13491461c4dab9e124efc4c64241a26e09049d849e193c234725c8ceaf1a652c6e3ed924516362e445e68dab1785355e6ab8bdc9917322c1594f2580c2163c1fe83949e0f522454a4ef38a964182767c7c504c639fca0f43739e0e3b3c79283731de53c8e6d2946a9e3f3c4c7838f2307a23c7a789cf1320da0f4c84b4f1387ae0f548334db793da0c5499c4961a5e625826c4cc41201e15948084c418ac2157c8094c09988222ac634489d9d4e3b9c7f19009005e0d742bc804700de3edc7d1900b201a22743b34b318a5216ca3edcb27172e2f2c3ed8c028eff1dfc4f094b88c7309d41688da504ce42842d980c916623ee47548d7b062a51944649489233e0ccc1eb86df1b12499431c901096632ce49b78c3b18122cc46d58c409673303461f8c690fb62ce26d2cd5726de3a3a4cad0a104ea16cc0648d57132a3ee47548d7b062a5194464919f06661b7c93285651f2526564ca8c3e9aaf) (ReplayFast.packedGroup 6 0x46c10b819b058e0e2c8559157224a099c1388a07207e3c72163c275017202ec77b87bd0a8e1564a1788c10ca6386c4dc426b8336018c098821704ea035c1c590ab22ae449435a826704e2281c64082c70662287c81f826b20890e2e031821706e7057c1b9419b80c604c408d821701ae1e32098c063042e0e440c192fb02fe369c098850f07c20f74484880e8263085c1c8817f00c6369c26e819b0306457c97d93f702624cd499e90a10a7e150c50493bd1f3e10c41c5413184ea100c10b839102fe018c0988da722be489c97d8435268e1bf446095350a220104504826f076a536438f81ae886b085c1c880631b4e13740cd818306020b448af922725f64fdc192826720d6281c7438431914a205c49b43e9a9223524566439184e2099c243821707224644a628a071e910e460318331033609c41338325090e085c13a82d105fe1aac352901b07224fbc62c946b102e5094a44419b842e066c0bf8183069e48020cdc2170336509a1c8c06302ce035c734419b82ce018c10b8275064a099c1958331060a1d3c06b81f91cd206640cf819b07fa2ed425193d70cea3c94a3a943d0909066e031819f0332066c1928267066209d4195874f0ca2121c25186751c6e0e441bc837b0a7e150c007912312d50e461e28dd51ba632a21c5c3010cee050c6208d5e86e706e40fc42e38e121a12163cbd71a0e31ec17182c6863b36747a842c797ae3084616901918f504961638df3246501d62b88a1a80c7036c092806300ea37ec0f88217028609d4064953b2656379416f82f5830e0bd42258e1285eb379414184d11b010b7e0c281f58d460454890412581b601d439181eb0e52018c10b80c92a7604940fa803f06f642f41c083fd07c20e4426c93cc83eb07c40c2953b05a237949b98a5f03ea0a0c114833d26fe24641f482f483eb0cf482c4125842e01d40f88063030a54ec16887230e360d043948343067a09d495381f5007e0dec85e938b07fa0f841ed85431cc64f2c37f8861024907d610b807500c61ca495380c914be07c40c2953b26e63794168833d20b249a4141822903e21cb40fa871b03d61ca419e8c1526fe047c48c83e9152101d606d807484831ad4aba865480eb018c03a821703063bdc13886b904ce00440c2813100f209d41c58417026a0a4c89289db29d6455c99580fb04820ff483f85b3082e0b7cad98593063a0ccc47b94d709ba2784777924506e50b7e49e8e4b0a49090613882750b2616cc16f949311d610c4ad9831d0666535c26e82b31722090444e9461086910c62d984170d1e15ac34d893d280227121c5c21700c601d403c8185026a099c11b903f04e2449478e42df963631943ed407580c6085c13a80750862164c98794e50ada105c9c48379217a16bc2d9904325f6489c8af83c307b6004c2b9858327ee1a8c4ed829309aa085c133806325f609d43bf893704ce42840a1827501921d6c7998aa9008e278416f87670ed61d4c3bb838b26ba122423189b11e291dfe4f4877e8863036c138807500c6085c21881e91766457a218c21701ae07e40998267113e08dc182813100ea2ecc85082d100c610c47cf910b20d650ac2a18929061e0de499a8baf1afe0f0c4b094891192467c4a29423193110c610b81f90266227c11b8131105a01d45d982d100c60bd46d88937102e4cf49a38961291226c421884490b863db240bc75b1f7209149cb8f928ebb205c1cb45e789ba39c217ad4691d0d01d606d8074824b3444743875d13763694092923b06e501d613a80750b66085c48e911504ce1aa434b86a31bda410c2c9815f05ea0ff405d8e1d011e245c13385e6922f0fcc98d897f2ac1179e1fe80bb07f21c7c13a89e10bce1374a6b8b728bcf420c15942f584ea16cc0af840320fe14a410b80d70d7207e44c38a1907c501d610b891d01ae1ae4016815f03f209c4133827505a2018c064807507fa179c9fb891715fa344417a8da51e31179e88a82d1046e3afc57e88c9233e0fa41ea83d72106552c7eb407581ae085c48e86b9005a057c0fc827104ea3afc88a826705a2018c06484030786179c9fb823707d2252c03a95610cd239b41ca897f0a961d1c9e0833292972d3c80f43e9928a23248cf85bd1336499418783e88bcf0b4418289171a223c8c2f38aee92773e2c622491d80c6085c0bf922704e204d4182813300824bec133827505a2050c0648f35002a252c407839b123a105c3518f9f13b6061c059893b07fa0ed47c58c549277100c5eb864318620ebc4d888aa923b018c10b817f25f6010400a880f129604d4133915f140e24741fe83b50a2620548009489169d247613a8063042e05fc97d8041002a203c4a5813504ce457c503922704e204cc1688403203e0ebc1ee8b4f0e4e522421289b0922f438c6388952911b553493c480f82be3eaa268c0451d95108e8d0868a87334c3c5c2437d9a32167c68b406380c6121c10b827501b6099c13880d706fa0e64585842309ba144c28c86cf0e8e134481f89c7298a223444f44d1890e1a5469a85930e8e10742eb90948847018c133839901ae036c10b8423298a4074a6e880f113d108e13a848704ce09c41be839900c62c2c48b84a101ae036c10b8423123a24ec20b86a109a22a344ed88369277121c138891d1d66018c6ad491d96b6340c27d875c88474cc421149179596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39a439186fd035d31be84481d898cb1bc437b85d098ab16147684b918cfa1ada087d2ab021d243e2cf8be2887b2e444878455087a421a623c201011127364e589cd0f0e114c84849ff93fe28d2620c07d08590b961ae82e498770aec5034c318e82063472e4c2980020bc21bec37d17b523a639d88e885c71c041714a23a32e21c2509c01b002643b21efc3df266926567f883cf1dd10ebe305840c815f146405789d8804707ac1d7401980460062111c361044515ce019934289d713ac2b9497f867e284a279c4f314450c6e391831a8a5b13d4296492d8e4a265247bc3dd2ab1149e02c9502840b24b410244098ad6149a075c40901d51f4e3e98a1091870f747a640c18df203022b3c56718dd0ebe0ee897e803300641d746298d9e23da2a7c2ed11850c6e314831a8a93153c2a44c1f884a3a4a608c01729ad2ffe24b92a091ab162c8c0452d8412125c296486b90d623525f3c03f217127ae4f58b9e944b07f40ff820114492f36a438bcd1e8210f47ff4bcd8876115479b4baf9b2e2eba5e2c4872471242e108890a8e7b2f1439e873f19692f1668f8745197129567b38d9e88db29542368a4e9773128c0c04b91921e417a5c2d1672ade17225bfc03506e220143c893a70012043a59cc3db25012c6e1e1837a88030f542b38400961317e46da48938002408a412c3dd0f591ff62f482888f531ea428284f916c11ea69658d208ee31b042718b0880b71f1473f805b1d9d18b631683f88447088c9b8443f887e376c825443f8ee240ec21f902c8ee3429c21d90288d8f1fec40287fd0f521dc441244b38966224a142c74b0d650646363828503212b36634827514ad013601b804c958734bc6518c85256234b254ac0011cd510ce21995728107020c62b4a8d951649145344a5fa1f2021c9924a1b969e51aa4f0d535237527561218f8893932ffc7df419d833a27524e2c07d052926ce000830c8cc7000413a89b31555190e3318642937726ec9f28b1893770414a0349b3979a2f145e542f58e3a1c542e882f4932b1c5415c898c92f3459cab78e1883c307840f78180900343a414f9031100125ce5d8946a92d701544a5c03d21d924ee06d94c080e3011c03847b58f6a48fa49bc66b1c1524d618292db1253445c9eb491da22e4b6c6c247c39c6e00843e1442f883a202c93d842e92334b3c9d98606922f2ee49b78bbe9227168c13c49099e5e3efc2208fc4913b0c3425342d3913a0b4a460c26924391a1639f8684894f2b9478084a71f8d1f6e1bc837b0a7e3c323dec56d11ad0dd65f983748f6f1eb473f85f513661f1203cc07903f11e5e1ed91d68f1b26bc37f477f8b164b6a3bbd32324c6549223fc48308fe1c5438e84d90f851dae01d81808e5b3f24a5a90088e5345dc1ff428d834e285414681f88e4332fc738470980020c0a351ce7115a6340a32fce7f0815190e81580f2886f150c29f8d58886710dc2268432886f3f4c21b8f308c1b442c97992b68afb00042064573831e47b2268c229050608942be448584ea01fa1cec39d23fd118e68e85bf196d10d62bd857684a716f412942c985922b92218d4451269083e1078cc3040e2bfa107c20f1af10f461e8909e87d3083495143d187a24fa483143d187a60f4478d43b58d5218342d943918c7e550a1c5c41d057220221adc9e91f510c1e0bd91e480fb004c00d807c818f014406340f983d203e217ac2bd04710b7e9d98c1084d74e241f1422d958a312c62894252732311a06fc00104ea25e406f8ac9040e30fa10bcad725ea32d20cdc0010101061600084a482631b8c68440df8412083c56140b78e861e8a05ac0010959027e334887080f311cc4ed4063a6da1692000c0db013e000413a80791dfa41d40008063013d01e6000809f00f20c1c0008275042e07c404f82df00c701e403181ab019207149c58de514be4dcc6c889192071027e000834100f20cf404f816f02e2197c6408de0813f000404f8efd090e34d419e8b0a813f000419e80790682027c3908dfb0286032499582f51bc9027e03c800106820cf498a930919023784000407980f200040f8821701b605fa03cc0db0002018c0f5890103e245f49c1827502b60b44243828304520d0419e81ab01920c1425090a100f20f0c4a383e128d637946c88945233e0d6c04f80851b7a16f43b98d4921a610a412880df045a264203cc341067a0c1425084dd05a2121c03c933506f617342a1801322ee37d203cc28304520cf46f28d911d0e467c1ea8b7f07d24cbc40b400181b609d409885b3082e25242c98063042e066c9fb80b5016e060c0c28079224a099c1958331064a046c99581c5274a53ac4ed893d10fa0ffc1cd800107fa2f5c618864319ee31ec610912f1a09000603181830236085c892818500c606ac13a80c9000242eca4940b7842e018c13a81311292066c05a8373026209d420b85b327ee085c7cf86a3129202d403181430192369c97d915f29ca3bc44ed80b3030e24ea05ac063016a02dc3db9226833704c403182750b661ab47bd82171292035c0fc84a11de2054448094e5066241dc02083dd04de100c1f7819a8107491461d4001828609ac1638a890002244c041826e858f2f9c580400180022a22135c7971abd000674c90bf00021dac3bb80991dd64ebc773419b88065364288413181b609ac03181310232) (ReplayFast.packedGroup 6 0x36ba67fc523219637c2679c51d1a0513be23783ed09dd33c66f88e0307be37da260c51f0a3a12fc1ee8d3a80f3130c03c44998c4612648c684710982107265fc4191b152e0622884571b950e1e2918521070d0c6e38e831b0595193616e952915c9159e2b38ca32a91159e2b382d1127a19341398b81198d193665194c88acf328ca82807f265a1934108854100a2014c85485669953000413882dc994709c40008d96990b02140438fa091173efc1ea8fcc85070a0c3284197832e222a638d2032a352e4610594c6867f211419f493d97222722347c9e1238d1876347893d0ad61a6c30e950d08391dae09b821108ce1dac892468b8b3e23a4387868a98df099c6104c59890e5122629c20715d930ee63881f895872b0c6294c2b84e232ba5fdc0b1008e4f42446cb2117ee2f1c3ca8bfa850722343a4828297db183c0fa4bb38de6107221ecbb3087a3dac7a04311831a0c424c5ccaf1a02262c64d4bb3887a417c7a0843b1ed12da65d98eda8ac710145b4856297770f0c1838bbb250227264e48fd897770c1c5c8cb9117660f545dad00f04863e525d9cee904863b525c8ceaf1f99018e0318c3a815f018c0574b8780c62e424d0c06313411ff603187fc81d3018c0744b8380c64152217c063085d035603180d488ff018c23f497980c625e23e1c0630f850a36031828c8f6f018c3db438b80c60e2a3aec0630eb9190e031864296ff018c6aa439180c60e421b9c06306e52d160318bb293df018c4f74b3180c641aa584c0631ab92c1e0318b3095b3018c62c4aa780c63ad2552c06318552a660318bec8933018c24c48fd80c623f254bc0631e9506ee03181ba8fa7018c3e948c380c6230a533c0631ebd179603185e48183018c060400780c6001a525c0631cdd102603184089423018c5084a3f80c62e1a515c0631de1127e031849e93db018c4f64a2580c639a24edc06313b528260318bb48b8b018c2e24a0780c638624f8c0631705276603189d893bb018c504415180c60542465c063119526e603189f0936b018c4dc49a380c626d24cdc063140d24ee03189a288f3018c23c487580c621d2314c0630c511b2e03186ca9017018c405480980c6202208ec06302391e2e031878a845f018c117429780c60a5a3b6c0630ed91cbe031872e8e4f018c393471980c61c62311c0630c45186e031861a8d9b018c366493980c6387235cc0630d7120b6031882c82bb018c0ae467d80c619f23c4c0630f110a2603182888c7f018c31f405380c6014a309c0630c2514a603185288a4b018c292441d80c610720fcc06303f104b653b8d03195e2bb467f849d025a2f5a490c06313b901e6031807892270e9c3d648fb80c61d24367867c90bf16c48e94857863e2eea33cc6790656215a33cc85717c22f7c5f18d57145614742ba8cc1257621344278877063e2eec19b86c325fe1ba433c85fa90af2f046ab924517c613d45eb47cb89fa080c95d912923f10a0622982808eb345dc329c063277e188a0d1c02124f6194c0d183c08ea3018c5da80211ea90e3e0f7838e8e4700ec40c471b9d1e2f0230fc1ff04022b640008a6688cf018c10884668c2f1d44490457780c638a22b9c7b910ad159e2028563875e0fe229cc03d12751006031800102ee1b321b4c3a707f10d0e225844d1e810d061e981b116fd0cfe0318e6f0ca10cf630787bc8507018c6a3428188a23d0213fc25f2439088e0f38f5a83d7084410a830283c72a5c0868aa480c7018c11193751bba4c4c7068d9100c64e2c6c093531b5a4d2c0f181eb267a380482781c707ae09fc703855f00c60a0c10f833f06822d5c59f88fb168a0f6c1408def010e16ec8a342c7a712150c98e42239b22384c13f8e070ac20a0c2bd822300c6087c70682c71c020f5c371833d07b637bc1af85bb0aee37d49978ddd0c2e43f219ec37b00c50b1e71e806284473834163827f00c600fc01e802d0506087c20283e51b2236046d68e07269601141118def070237646f5808506ba14e2163c0630e461c6c0f583e107b61bfc26c806303c600fc0f581c71b22413c1b48e0084ff4ca400087cb058d088e1af80870eb107c636f924509ea2c1a0e5ca2528722a62038c99b04fe2642031cde51b2200dc03180db269217e47068dd907aa028a031cd811b2207c400080c91bca01c49b98e070396018a0f8cde500e24dcc703806503e2072e14182450af601141a0833d1c1a0f542f993210395018e14189391bca0d0419e8063154e37820f8c28304520d0c19e891280c7011401985630af6018a0bfc001261501c66f2834106860cf46c8930d1b0201c469a8941000237647068b0904f1028e2de856680e3028c6f28d9103e205fc03841f187aa3832038c2831b0201140388569260d01c601b8283067e0d046c08dd91c260114042935d10be4d343b987751bc237743b482230ae601c46fa8dfb1bd6187c98e40a3a61a37945f98d9106820d0c19e80a31a6a05fc0f885f904f200044a041f19bb2100470640a3858e028c0bfc0c92651028e2c981f103c60d0419e82d10f9600040bf8a41147e121c3568a4b1a72226405142c7867a0d0c307827900020d0416e8de0835f543c47b840507e60fd40d79555094612943e28c6f0d421a942be85a31196379419e89391b22395416341af880a0fd41f988f708de11dc23a8c6f02b2)) (q (ReplayFast.packedGroup 6 0x9d4133907e876f0edc20243f787f21eb474043bb8d6226bc1c5c66b1a510c8e305841c85ef1c74334875c85874c4c35a42b987c21012113c671207d086e02883f883473ce422b9006828b360c802411f8c8a1dcc99d40ef880a1b5c28940d5975203bc1988bad09f20352077cba917562e3c58c84fb12a228f41388d5e81ab2eac5c785df0cb5008631086fd0df21bcc11380210c961474364855b108e0c9c14a81a3002642f41f1840280431474310906105ee4b0c2b5802108720b0c15c8145064e0cb49a6829501aa03bc03e818281df3c045728fc681ab0004780800101aa2c44572946a80430bdc07785230662188483086fd0856047c1938621052a008478783e3078a325c53a8ceb16ae310c676879919d103be17b86f900021884379821b064e1c9414a801b01de147c166834f13f5086e00086210172227410d8323147d0bde0a290e3064e445a0a2c1450aca0c9c99c41458c420c9c14a81450dfa564c19685230662147437c86f3044e100410e89ed07760f146e483f70d9210e41c585c90cea0b0433981b5207e0bda1fbc60b07ee09843a844018c420c9c14a8013028a006c01086fd2b260cb429190610df21bcc1138401085e17bc13c87b7080d17be30582690716147c2d145d182a2232c020456581ba035c4f6442f877e0ee42a0842e828b051428ec327264d051628e864b0a461bf41f1862120c2159492c83ed286605122b2c5230dfa0f8c19381a38dfa1be431082952b26068a28ec5230dfa0f8c37c86f30c42089c2b2851d25861b242ad840a8acb148c37e83e30c421be43798227052618340108f0f085d148e3108327052a004c92645218ad619f42d7451f8ba2448a0d1c021078238942a081a28a3b211c1d48a008a1b42d497144ef802a156a23ed0c300264d1a238c257114617ba024c0490bf5119e02490d883b701240ed444580921d8a220c0490f4110e637c8bb287a701142bd86c68793046c2334391a3c22aca140c787139627341408f7086e3121c3234215935e281a0ebc3fb16b1074e0e68d2116c2140c68141cd9bc632f468441b58ad6186c01340c1919612b2057c3dd097e0eec1c8409381824cca024c47d036a0dc428e8d030092024c284870d03a60734383851d1a42567c625409383ae01260da851d042a024c0248b60812709d428e8a788093364c1e4851d012e34c4024810d18ad012628e8d93012e0f240da821504ea11041e98d310a4234dc2f48093015e0124317870d03a607343838dcb0f3e11146a186111b8e1b3c238841c87a7364c04b8093015e147469883d31b9610e46e143d3815e364c0d883d28883148c28e8b771a56025c54343d3888239821e4c0af06d634b210ac3c90a3a08521e4c3c90a4614741fe8cf88793103427783a7081506d61e491df036a0f24057836b0a3e147469783e2879314740eb821587a633ba0ebc51d08fa33bc04980af06d6364c28e83c907aa395c6e784bf1c7e340a0dac4050a3a148c28f8d4b033e024c0da83dd038e085466693ef160602bc0eb87071a8a14346e584450f46316a286c51d0a46351428f8d4b01264fbc581810918b506d628f851d0a46352c057836b0aca1012049c0af1b26024c28681b48acb142c1f141b59702024c057836b07c611f4285837108fa142426e80fb009218bc38681d3039a1c1c28e81b50f3a229c3748d208a1b0f241ea8e5689df02bc1b583e281271474049852319f11306a7a92da8127024c1e9851d08fa0e9c677447d8a3e147468a40938a421474686809309820fb4024938508f9024e1ee954b09820fc41f78151012513061ee840488fb11f48a943d3815e364c1ea83d31ce912660df81f888371d7423a841c870f1bcc4da40af9bce02bc02485230a3e148428e856f0836126426e83871a2a33e468689c12a26067c4678847038e0e346ff438787b60e1a24cc049267a380a20dcd93070e0f846d783710362380a1c3d50f00910dc628e8b60815f01249c58de68127012428f851d1a2a12b4262880a8093364c6798cff1c0602bc7078e150092024c4108de6812737f42278dae80931594225804907ba2204726404988960f5401b836b0aca148c28f851d1a7638e4726804910361df48658093267502be70a8e0f0aca148c6788d1b06e213bc1c384991c6a110c6dc84c1083613bc28f851d07ba0fc41f7954b1a8634ec0a8850d015d130670784ef078634641f883ef2a9605440e280ae893312641e18d19097e0fc428981c30ed9126629184c10837432c71843879a360dc470a8e0f0aca00dc1ea841b08ae12642608387110236fa24cc3d509322e0628e8cee8933148c1ee8d06870f346c1b8838709de38545c4849907ee2e025c4c0010a421474308840d171212843a38d68971314746338509171231aa633c51f0a3a319c31d8d6c9703147c28e8151098634521c3c4ef094a0e1c23981bb010113be291851f0a3a10146a685091a950e1e256851d07ee12643a38d2086e333c467f8e151c1e159471d8b81006e0f5420d8e61197e0f5401b888106e239443fd84ef0ea60e1c7214d2d87c6147c28e8d2d1a5f0e9c68a4d2d8a46147467c4d1b9c2a18f428e8c4a9a330f3c1ea8e309a2f232c8f24cf199fe383c70183e10b9a147467883cf19dd33fe70a845108aa33fa683d0cb1c9133fe7078e150dc615946f38cff0f2e) (ReplayFast.packedGroup 6 0x1f401d90ed1706048a002c0db0c1e1034072841700fe01f49878131009e001443c83dd0e5104c66fc80b30502239c425842d02ea11e2072c60f082e036c03f807d261e121c0b886a10d5a0594156840b026217d4a42829316fa488c98780db0b263084163829d01ca291c5fb916f17f104c606d807d00fe183c20b82ad0d4205c4987878b02621b6c36883250a2a20dc43084a12a22102c35684870b260c641f880c507ee0b1ca6e898d2b4d0c6618c8d1682631e2c06d807f0942183c205807d082e0ab42be86ad0d4205c42438ded052a00d480e91e108421b7473f91e101b64c3c2c98131058e237c0728b9e858f0b1c6104131865a04c2210c0db00fa105c14a83c32a22102c1d382bf07f202940f484d509ba4c3c5be91e1261e036c032859318420b1ca79829d14522aa40728f21148e20345fb42c794a6317c8b78c60826353cc14e948105a50016027803b21da106425a8ed900ad000e01a812100664e2c2588eed096200d41f281210066000c771861523ae1e5c41083c31dc23b9c21d80048007150485f84b1006a0f9409084210066000c1638ddf1dca3bac4108ee729ae111c09842c7a3ae1e5c1638eeb07863b8476f85bb0de1150625881211cf912c601781211d5a00d41f284211d52158401988211d563a9c37191d707b6432c7504421a65600ca1d0c15f02d607e2002c005000612c4210882b074100ce0198e9d005e3b72090ca13002a00d401680bf024205740dc812284270004040821301d100d68508bf311662a0401a400b80163b6a01ac03521422fcc45988cf1b8a0dfc2a3931311824c3c4d785410a7e30442a19281005a0f6c47d84a12796218448580551182233c6e288fb17e622cc850906d26264c3c4d7928107b60dfc2a184a114062f349e580e30a8e150429f8c11006a218419582d2806b3b9c01a8f3a91f7479485048cf97e622cc850930f1182121c5f988b305864282460d0a101b6233c460840a919f233c5f988b321424c3c01688fb002a01f405f853912262ce41fc4913a6261f7a47dc0db2141233e18390a0918342845f988b3250242845f988b3261e09d401691e502ea43b4028950511ce3fa490d82d107b60f8485e85430ade276c6ef843d2206134c35148b39dba00d479848a99a4216fc65d43e9948a2fac1f48bee914f49fc82b849c9147082c424489d8c7e194e329842c910317ac2f493d890bf037449c407b80f607e2424c7391152462a41dc18d255d20961ed8404902742b435a421b85fe479202bc05704351f6e00089f10f87102c20683ab07f11ede09b80d30905195631080210ca91e8e35091fd10be55c447d85b28f431a848fe85830b0251d23cfc583273d1e6609a92e68f1f074c53b8d0322d632ba2b4c0811e5e156e2ad8e2a88a3020456d8f2e88134d541b28b5086db12747e342c581023cba141c2d12b4d089603e8998836b44544e8405d9ea620ec5c6404d80ba23041418c45036a0134aaf81ef03be08940a084a50f7a10042a188d6844b0174a7541b5836a017490e82690f7906d602e94eb00ba09fc2b5805d036a1a6c1b641b5858a161411281b50b8a0244026955f23ca010215fc40b12261032141c58500ba08f415f921d21ba097c141829d009b017490e825f050616148e390dd03de077c07480811db63e6c7e7803f035607140428fbf15123f24228856900990a0e2c2822508120a0a24cc1b9093100e601c937c8f0f453c33e476384ea3ac21a8c6ab06a11d764ca90968ea3107418b87188e1b2f9427fd579180e13fc5fb4707a76652221c0c707070217347fe470788de1f6a1c0d50f0b9a259c1f283790a7e0dec007839708de3ffc23a939f0aba3b8c1c083f507e63fac37b8ff90dc6432a37bc9d9152d193670f830c8c330a54326410f8ef61e3c0d883d7021d141e24f823c88ab266c0cf8ad8886b2ae455b85cf155d0ab6250917681cb47945be80e51e523e1c7cb88b31f0503960a180e51f5a53cc1568c3681cb03947a08fff1f7a186415682992285039621a8f2d1e6e4e1c156829b0cee039221ac56900720a7c4598fb3270e19dc6d9411fa52643da071cedb15023f3494083db01c655149898fcf01b63cbc7e489711f861154371808706fe150c08f8dc9085a12bc1d288490a0d047e1bf854301c6036c5ad93ef1881038e01e8b1b2626038c06d9065261e3f3c94083e107b63f147e48fcb1f0a3f0c10f843481c700f479793131f9e0dec81e8443006a0f841ed8eff206e40f482480e30362047a378c81301611ba631e8f40806700dc0198e7c8d8f0d0c6d045ef9d363ddc745455b8ab617bc54d46738de21bdc20e465b8cea4b6c20e84cb0f85191e0ee95b68c8b090c7cb45ffa84a1cb22e8c0410ba202022fdc9af0d9117be083810d1589156e08381091665148e02a89d0880f086409a912c88071034412840a81a7000400a8137224a458c0c0805702d2034a06ac0d5174110064ed80b2813b0324642809c841f100c13882750e3e1c5c2eb87250b2600041338401270e52c429083ef07fa0fcc359820f0a3a107c4c28b0d248a51542038d1c8a3b4604384420f9e06083a201c40107fa0fbc13a848704e2175c2c994b12106083e0008275041e2c042018cc31a7e234c57f442f87ba0fbc20244078b2617fc21888af0b9e2cbc1988c328807516ca248cc48803))) (q (q (ReplayFast.packedGroup 6 0x3d40ad95648e03005446285248367032c0d946e78dce0cac5ad46e78dce0cb468446f1a32e1aca373cd050e6a0c7c1328c210dce32945308bbd041a56d2373c6e717ee1e6c5d146e784ca308437386f10f36340a378c1ff1a0a1cd4ada8c5e8dcf2a2c3cd8a528d8f02045068f2e85f30be45ef412b841644c200fc18d05d20804095827d003e0d2c38087030fca20ea350c00722f91a360008aed18de32bc30785931a0a177c4698bd68d0f1c0438586048cdf3fbc79d87d72015197e31e900c8c8b001c40c461f91b2001c5f345d1982e4dbc611449f893e37421abc3570439132e3e984cb1b9916b61408c6e824319ac21c89d9065a0c9c168812105321ef488b8f8d16d62f5a1d5c7bd07c60eac00280150352174401545458dea102c20183dd07e639fc4fa90248a030c6c36444ff800e369a0fac15b03ea0a0227cc8ab164d04463a681108927001c4cc43cb879620220f9c00703e511fe24a8d0887970a3c27c8b308793001ca8d4225800e000411243a5824a4c121d0c60f0009078e4dd81e286e71b0c1b1429d8e3e1d2401086fe8537445c5894299853a0a6c14c40d396e6034c52a429fa60a0a7c09242e185c20cc427f42e1963a14045eb42d9911e4a3c12c42af89260754406428383aa124a135c6070945046e2079560823314149c040bf8666524c7cd830f1c4102f67418e851d763b12046c3cb0749008e3278b30800f0cac108811b02320c940038023011a07a405e85ad0a92266a046c08d000e09a41088499026a0aba046c0070792008c08c811b0422000400a906f04f2097c24c816102661f6a011c0070232046c01190bd0a7e16b41b9402382be001c0e28211002a008c1f180bf10ea02341d040bf83d21262011c3730232046c00a8644800f046c08c865f0bf2000410881b90d9a071419281ab002a19bc0f780bf050605cc003860f128a2324a44919f0c22182c20285bd07ae299c16c938b217a0f6c2ae861f0ba600bc4368e9504d611fc170854500463a7a16ccebf0066187a003c28302e60b4400a81190236197c33780bf03de0294307811b0232197c2c885f9066206e419282110356000400a82d928ce2d3c47395072a6a001a16ccb4b16f2245c7a28e5b0d8618f49508bcb172e2fc41058363068e1b9c92f959d09fe1fd4a31802f1046297c92e42838002046408d865f0cde07bc10881b90d9a0cc40e283250b463bdc166938b217a475c8568487255a150c81f83db05b20ab426a946b17ba2f5c5cf944913c60a0a337c0010422046c0dc86cd002a12641b9887d0f2e168a32fc0010cbe09e2322c0bf0809187e4a288c9023e467a002c0050b650b36959922484d7005400384050a7e09aa089c1130599187601787768c2b0fb41f143c98f8a04dc08c811b002a0184a7a80bf079116462f5888685cb283c31a936f1a3d03962c280e480c7079c03140f18cce2e1a011c21f05c900660f480228023004400c407781e201da2b0cbf3116507f60fe861e8a8f1824a5845418ade1a3228fc2711fd113e613a888089a3058c40744b5834e3f8a258cbb51f990b2616882c888f31d1c3c6408f8b8a023a092c1350249115e553892086e705ac1b942c188f2090c22b89c8853f2634160875085370a6c14f8f2c88f7218439644799f9e191480842439e5e3cf41218f2885333d047de8299053911365ca8bc717ee1a1c52343938b2212841c9443b87e2232a03bc47b13f201da210c1df03de28fa1fbce0923e90e8e27c91b2809318bc39a85930092196435743918e763f021bad2811e150c665e9928126620bde81f837b06f2003c29f82cb84d2448a163cb9904d219c212ac183261e1ad2128d33125020934a8791d7006a0e041bc837b0aba004c4d788e5090e19dc6778ce9188617bc12886c913ce31e44c68143053a3ee479982d522e509463a3874d19ea4734655424da66207eea8786b4832f0bdc35741319f8e1134797412189a2382a089d1a30cde4e92072c66718ca382a069cc051b46367a05bc6f30df226e44f7851e80ff2f2c05b8c0280131c744fe8a6705950016002860f261e1a9c34d804f00120a043a380db00fe1c5c354840d081603943a6878e8013036c03f80050e2e1a9c354860f081a102c02780e503c204841f283c30d361d343a38715261e1374733851507f212bca8885832976034c0fd800904f2095c08941239cf23f1a089c1230225002638980db00fe1a9c354864709b6103c257930f0d36061c0f0874d0e8e1c5c398860f00ca164c199830f124a08a49108257001204c408983750ff6434c7fa829f04a904c6446824d0f661ec442a87f30a660d1c66a40e58c8e07840f9893b07ba54441fc40098aba1aa434d86a70e9a1cc406d807f02864c3c307867704f2095c00480e5137a3dfc7b0844f20e10026089800902471b1c1a18e90801300241ba41139f3a37047e84009a1aa1fec40290d30f22048c00481131d8e48fc7954123900e434c12883a31f4103967e68f3f1f4e404c8ed8ff31b8220040cb8896800b183c06d840b000a1484379861c800b183c06d840b01ca01fc0278005043605d41c88e7f1cd5001602780050c1e036c205840d01ca37b403f807d002a078408895b30daa1acc29f86c9131a4d041fc839b07ba0e9c0f98c1110c2569c5298c5f18c2317459b8c6303fe1d04ab4404f81b6) (ReplayFast.packedGroup 6 0xff446a957d22ce09c41f083db01ae0374395934709a6027473b886101b601e41fe88d507c200046ad81e52001027639586b52a5207e431083150c3101be0378001095a49fc802406f813e01bc168807907c2000405d86b52716027405889011cee251c0cc95712aca1272058c0b101b601bc16880bb04e20004a0e8079013e1ad49c583fd07c20274133814904ea2af46b185e315ea47d456b40b18176036c03782d104ce027c35a938b029209c40008aa101622b8206fc9f505b902ee243809d813a01e41fe8271000209d45ef866328922ad45f88207298502c613a8d1d245e308a04fc59300de0b44000827504e21ef404f92cf05b9027e04e827517be1804441885500f20ff400081e50cc624c45ee409d80de0b4406d8275013a1ef4a49409da01e036c03782471d5501be03c83fd01b6000413a806f0cee027c2d980b104e20c2c8cf82b513e6369404e40b184ea01bc33b809f0b6641341388d0b0b3e148204fc27100de19dc000827509363c8c04ec27500de19dc2d98001095a424a037c09d00de01e4138827517be0ff40008aad013e2f04a2785dd17a9027e103814f0cc5027606d8eaa80df036c75580db00f2027406e80d707fa467ca7a8271013e0f841ed83c300020324775802f201e3fcc8058fe71b12021c037809b035606c479f803f023901be2bc8047000203243b987750ea61d5c3b4931f0162168403784610bba527c20f91f31969027677580db1d563f3404e80b58ada09d403c85af076a0f849c48997128e0cc43c3409d813e404c03c8fcd04e20004a0e8593217e15b413a85af12923ac43de83b502b6083c04f83e107b60ff41e180c90e12460406b80dd04ce190c97581e7027202740488779007e21943ac8a29087a25842a280df187a07c429b409f9f9a027c9c580db04e23cfc755814b00f20f841fe800104ea2bd45758af315ae402c2ee852b289d027e0009337200901e6a87809f01ee093400080b504e2036c181933100f2377c3ef864d05a202ec12891810a32034c6cc948884a300044c2825103ed02ee0008405017602d41388079060603741ef849d01ed0f7e0a0864f04ce36a204fc09f01ef02d40008271266201e41268ddf0fbe1934168827507ee2f7c1ef82e101ee40121fbc0b5000209c4998807901b60c0c16884050176229415d82b501ba24e472c89e9007e06e408e43df97d6495c5e142518002107c4aa8275283a1244128850507ee347204fc0b505a209c4126933100f200040f2809f15b90f6607b949084a309d42e787951a39093644980b480f3000403c84ac81ef2f7c2e78d7311562f4203cc079016a121c13882d128d501e600080b504e2036ca87830323ae121c99880d500f228a415a919e80f34cc405a84872a1e475c355869901ba000420280bb070209c406d830300f2035485082d107ca032456580f710220f5ca4482bb1272023c7f740f791920ad400e40d584e20b4472c40799c7a4cd40098543094a4b6c03c842c816b4cc406d8001049a02d437480f7094902d6202824d07024cc4a8780b511ca20f48eb8487000209d4128933507be150c2528a1d25b6099c973829901a9094606d9331016a0944170827517be101412683812a1e239441e839b135e475c8508271090e0f941b580010192535c3158d9b278e213c40e83d90b9e10d47ab8bac816b02d412646e9a07e099c267424d81b64cc400086e9049a126c7808267044d1ba699881fb18523f1a315d04720662fec75b40f7aa1e0e0420280bb26620004877814125b603dc31584ad085a23941fc84cd10bd1a6e1138f008d0b061c0bf8ebe8c8b05fc35b41a58da60692314c03f0c89038607086288cc3081c1fb4629810a198491f456ba3fe4ad48ec434386863cc42278fdc8a8b30fc56689051819148600082751a4632dc9bd8af4876f3fbc80583cf1dcd0ec61d883b68a0f183c6f644379d123b6a213c1090dd10ffe5638e1115620ba45e343ab80fa1b340b481a8863752347e742338e4e10f2100c88b1db505fe9c3860f02fd07d657c8af110922b5a05fc0bf1db505fe34d856b0b5e14843799534825b1a1444c808880bb017479741218416080451d403980723cc207acd1f197246e45b24043a49a1e8400987a280130024021832d01ea0c342d48279041e002419680f5061a010c19890d7064e16a413c858513ea1b3c06e8aa481eb010c196817e81db1ca41ff80ed0501010e00485850086149c133826904be2c1c00482bd13b20cb4193856d066216cc17f840d07c6020407a81f50259010e0048437065a15b42a1855d06624784181830529d62edc2d4801b00861ab434b88e70286097c4ec8b070e521b3c6818c45222a1d6ca798ecb195e26c48b5404da22a53aa004c60f0b660c6c3a38121065a0c9c2b685430b0a0cc41198a9f232e535c35986cf04ce00241488507043a05b44e78299188900262d9804d001254a44e7827b1a064d544c542338b660c6c3a386f50476099c119423b976e08ec36442338b66100c18d4121865a0cc4193860f270e0c6c12f82670e8e1614293856d0a86103420586290a8a535c3788233238e212c21383ab1f1a0b4c00481208757121c381423385ba0874119872b07551c0e3a3884b084e3e34681944918790c6e2a18747243a435cac8801b064e0a5207ac1410b66562410e81f90636)) (q (ReplayFast.packedGroup 6 0x48c08e82dd2a56105c4ed4117805a00a4140811701bd047635a8ae50245045e06d802d0082035c06e863f04ce007c13880010606045c1998da9144a276c71185590121045e00082710606037406b801f064a2dfc717402984e2000413a8d0518de0ffc2ef8c2b18a600a4000827107fe007c08b83250e41045e6158271003e0ccc13a8d0518de177c000827107fe045c2c980df04ce037406b801f04e2000413a8c2d0d6a0c0c6d48727128e42ea06fc271005a02cc06f800107fe179c000827107fe007c480819f0d45037e0008271005a02cc1ff801f066612d428a886101be3cea021c54b0b0a3f92012d51915b6365c455401f8086224c1338001004a0cc404080430d4a1924138802d0dfa0c9c00f83c507c633a457488b50239007e193802500861a4c21c86fd0de6000419880810d4a19243a3802105a209c401682750b8a0fbc47e855b003e047660f80d701ba276c6d48302803f32bc5ad8c4515da2bbc64d849d003e4f5c63d40dfaa3222ac56d404384e200040218ae5066209c4000812908a2023693f936e80870094324864b008611c43928001066209c40bf808d00420b74392813d0b120b22021c0250c921d1c000833104e200b406d80d701ba099c0bf8043083a1b4451f808d05ba43bcabe408d8e8e1adc243811d26de04a2021c0810c921d1c33586910cd20b744e389db1f8e3cbc0948451063a07944558a9d03621902012c001004a09c4572808d0dea000401282d104e2010c06f408d8e8e00941688271000209d48cb86b3094a0b7423c92cf0012235a012c271005a0004012808d07fa0cc40408327029e1c244d9866b0272535c36788151156052456d8f791eba0f547664139864e000404083fd04e213744ec88ab029210bc56d8138811b1014198802504e206646578271004a10141988001029e26cc3a3894d0332269413a8cb70e822b6c384866b010200b40f189d9011a121c5a4815515ad078e3a38a9f07c6535c41b82810b8a132a0ccc001010200b4455936f213a13742438d630fea0f8c9ef85ac829f1144455936f09ba121c7698f7c829309c4000827515d22d5c4558083198a30c4649402580020cc40948271066226cc0128747129a312c6818cb521162d82012c02519dd04e601683c6804b0cc41388001025226cc3a39519010209c44d987090cd60f0c01680d701ba0f1c2e2813903f2049c15b8141004a28a4a7983d500390096138800104ea30fc5648c6918be1234012413fa93607e209cc08f077904a604095191e5d0476198845081fb09c4000827517962ad460382e10cc22f7a07bc67f17c103ae0168b0c8177074c92240b999824912058c4f51a09027624e901e80f32fdc9228bc680e350748338883110a21543fb93c9241632d2037d00b1dce0f547eb404780663efc81c8436805b00b401f80d70425010e10788e4805b099c058802d0086224c355807900de09d40ad8d89000209c404e830301b642841f083fd0786032405a875b05be2aa479985bd06ba011c00e807124ca3edc3718fbc816b037406b82750aca2dfc50440b180860274016827505321594058820f0b661a9c34a87508163010c04e829901ba035c138802d00f20f841fe8001094a02d4a09890103f204fc058404381ba035c138802d00f20ff400082750ade4cdc9268043001e12b4252869d0aee0cc405880b58b16050472381f8816300b424380db000208dc16e903f1e5e078c5bc409f895e51dc3e784e516510276138802d090e3dd203fcb2516962f2460084f1248900b604e8271005a1d8c28e8079013a09c4000802d17da02d4a0e83b5215a004c995820f0b260b441f08275142210f46378d050bbe00a420f945b19a900b604e827100020c0c03f807901620ddc04e83fd04ea00b4328869f04ce15da016c07f016200b403c806f07c20f6c1fe800101921b7c0108b13093a518c8008fed21b621cc3bd83131dc901fe03c809d000201fc138870907fa035c06e80b9093901fe04e82710e1202c401f809f13d23b9415a807e8173438c5898141187502c605d80b100f242f404e924d07c20f6c1fe8ddf0171035622484471e8102e62a1853f04e20004384866b01aa280c21e936901d6084c05c912281ab438c5898e45279902c603c90bd0a8614fc04e924d04e20b441f083db07fa31bc12b80b129ea08e417a91810176377c43893cb0d4502ee449809c8163027406d827105a20004058927f114a2de2058c09d00f2493413882d107c20f6c6ef94d70162485c35140b180f2027413882d107c2036c44681d32911026e57c8a9b15ae1e54579408d841e1f7a03fc00100f202741388303055601bc1f083db0786036c13a80c9114a3a945ef802f20023fb48018f8f06be021c2fe821f008a15ec1188aad0f561dec3b0875f0136023409480fd297e01fa04fc0d5013b09c40008079013a3f1c1fe809f11aa127204fc09d00f20ff404f8267196a00045798207068e1fb48958c2319f231f46538bdc813f02747e3807907fa027c058849704ea31bc6828c7b19ee44bc5eb40b1813e02747e3807907fa000413a826715ea2bac5678abd225e2ec204fc09d00022b5ca388fc6813b32a403c83e107b60ff413a88d5185209c404e856d0f7a154c0f381df03de05fcad984d9013e00fc119868c813f42b404ec07918521ad49c580010cd6) (q (ReplayFast.packedGroup 6 0xae40018a811c7a0f8499e9335001e004c20683af070217342ae8543055a1d2c10a903f1ff63f848b98ea28133060c98782c2812326bc501407f831a076a03dcd1109463f1a038d05b1d1a091c6a482f511bd01860088278808f20dc2f5826d04ba184403088f7008e128c96d8304808f20dc47b83dd0d32268c02389a9098a4e44254914e80c309742f5826d00c21eb4038804702ce0aec181404793461a6441b8a1d045e13240234071894613041824061906e17ac030858f00b60e5423a939107f61bda023c9d9144a1452016c34303463f52014c03708c900966399449190d007e48c84a48023007c0148025000209c418180dd01ae004401681d9027d00b600884050052037400f8275004a0d4406b804708ae0b44008848704e200b41f783c51595011e0008271004a0c0c00f802904ea0d4413380dd01ae011c25292db19ca0fcc321404780221012012c2710002365c0088029090e09c45658029090e099c00f8271005a000413a8a8909ba118c2e888a90bbe173c72994a08023011c13380dd01ae0044012819b093206e40a0899a804b004406b819b093209c40008047004a4b3c16e802900224744016847300fe05fc21f868c804b011c1fe802904ce007c138800104ea0092008c04707fa00a4133801f04e2000413a8071002200961a88303016a4f5a008c011004a01ec038807f84e200a424380db1e9101ee014801f04ea4e1c20b8ded041e1b743c5407184e2007c01283330022011c1fe802904ce0374016800104ea366448e807106060b7422a899b1e5e1d3c34e81bd13a61a8a038c04707fa00a413380dd01ae007c13a90ef09820d4444e40258022011c1fe802904ce007c13a832500e2068418a807b004a43bc26083510ca500961928011003e09c4000830305ba3cbc430802480f70c94038831504e20004a0e801101b600b40198047078600a4243801f01920b249eb8303017e3a5c5a5807f0532027c360862f10924a8c5e5407184e2000406d802d0066011c1e1826701ba035c00f80c903f2050418182dd133602fc5d7401181b600b4020804701ba035c00f8271128e004419981a704ee01ea023c1850053099c06e80d7003e09c406d8001005205fc0388099033e07e402383030282024404d89468123037406b80710132067c0fc800104e2011c181814104ce018c014817f01b6024424e88a48123026406e80d700e2067c0fc800104e2011c18181410122385c580409184ea2f7c02382d1005218bc00f827100020b841ec80fd11560242023c0290c5e007c138800104ea011c04e8bdf01be366c6f482e1248a02461708aab17a2173c04840df813a011c00f827104ea1c341ec8fcc813b011c014817f04ce00b406d800119463f1c113843711162612023c071035600a40bf802d01b603241e18685013a328c023409d805a0264038850b07c60e6c1fe826704e2036c0008d9717822f5474d8b9317ba2ab494c925c8133000404c8267013a19c496780df003e0b5a06fc09904ce0274014817f01b6089a04ec09904e200046cb836c81370b44a9a93692246027204cc09907fa01c40148267003e09d41929535108a17dc19f409984e202641598099003e25f204cc00104e20c3401486930d3e01c400f809901d60ee42e283251495026616880290c5e099c138800104ea0264455809b01be302458b907b1ad5037e45585cf01be070456040df8826081c3f7944f10ee1c2cac0409b803e348204cc271003e32ec014862f04ce007c138800104ea026466f8ae319c61b044938209253d02662e787350136024460d809919b90246104809081371cd456f8abb01331b042ef887b0dc9024681a895e80e300a40bf826701ba035c00f8271005a036c000807106662ebc04886db142a0a344bf942b056e40fa048cd97002a2ebc43080250132474428b80411e5e0f7404883028133356c031948880e309c400f8333005205fc06e80d701b600040fc8315013201c45d7409984e2007c19980dd01ae07e40d3818900025074014862f04ce36644308d9710c607d4012809b013219c418484828137000479c91d12001026620f81f724e21242038d03f061a0c0c34982ce805300041388117060600a406d89b30cd6026c0918141013201c48cf8138813700041388117060601c44d98e5f0e62037c01480fb04ce037406b801f1b32219c031918103f2062424c8baf0666026c50a8861045a047465a8d2124e22d8208ed5bd1301026604c800104e2045c181826701ba035c08e8139800209c403880df03ca51aa091c0dd01ae007c1388122813302640388db08133036c138811713660004181866b00e2377c014826701ba035c00f802d019200cc464811d03ee2514042812303ce0adc46681ab038a0264a44877d0dc620149528fdc824707e424c905d059d04764a981411b520c540fc4117800209c403880df06e23f1a06fc2d10d6a2b92038c26704e2000413a85b301be01c416882dd059219ac62a407184e2036c13380df00e2254c384802d0d0a032476d8fbf1d3608043ea80851f3501c613a80290b2603ec13380d7003e09c400081170ba22cec83e8735223e221403887f7093222c40938216822f000424e40df84ea105c01480dd01ae000432b8a3f062a07e40a082b719460db2014c0df04ce037406b8271005a000413a8029022e) (ReplayFast.packedGroup 6 0xe944e48b6904862ed407992151ff5008e00b850b04ea01f4242860f01de239c214874b07f6026c1928169000e04f499c901d037a09a406388cb086609cc169400b890a001c0d585f9015e014c02e81170a1e142c1fd80230c1e026c1ee800b1d7e3f347e18a5f1db504f603e82990273239438c4023890a059413a807d0422001c328807b053250cc3bf82930046152c312838e822f02bc02e805304ea01f40b48485000e038c1fd84850422001c00a832506621b2c04e83e3130e3c3c1e08551052a0a64405936a80bb014c2438485000e017408b80e3139e048a08bc48500a6121c091850b09ba01740038331064a09cc13a807d01c60fec46f8429085a1284476854b0b62313c8c182c112563d1a02ec485000e0194029848706620c94139816504ea01f4317931302464ce432884a12a5209a41fd805d173e137428581168247317c9b782731879014e13a807d02d212140038f2f0422050c0d580150c8e07840c08fc70b56014c44f876b1cee00f46888b4f0a161d2c30783250d6a25e4ab88ebf13920c7438887cc815f12141088007002e048c32381e1015d048e1398b14823b083493a9130822f0474091936f022e2992091ccb50246298c6eb4123985e5674454411d823a32d416d8c8f14b6228c646411d822e464c5324117841a14bc42987832262034405586028207389ca3540f3939227542bc851a81df12149a083fb0f4e128441440af919620b45cc8fc6802f183c9408405090a03cc00b816502ee02bc28980ef0766230a077c2750e960ebc00b80f3015e144c28c86cf101603bc20e40af890a005c079874b080a0cc40ec88cb07e202bc35880ef8ae23be2057c40504ea121400b80f30662076446580c502e20c940778ce90942121c26e83af10161aec313862f04ea01f499c83a507d2159c484401781e603bc2428275075e10143d386b52682005c0f083f902060844057843319d1005e35a8ec1000e49a400b40f381e6121413a807d092503ce077848501e607cc3d3866522ce3b0413a864700fa33a48bb842509ae205480040f381de121467484a102e21d2c13a83af00fa28448bc40ef890a1d2c13a83af080a0194139826900fa03bc1e283ed07e2239c079848702e2232c508808f0e3a19ac3488555106e2eec22640f38e9603bc54482730f4e459c335855501e503be3a5827309ba03bc3d391670cd6155449e8b6d1d0d03be242840502ca05dc841843b080a0fc41f6876d118603bc19881d88207144c25f8017a2ce1d2c07886b5002a144c36b801706cd01764e7934700b903f61398cc681f3017467440f3927a2db2075cf59247d02c668e80eb16c60cc469280b1248903ae68e924509ee341206fcd2304e229ec1968d250e6607fc18f8c9f189a23cc68240dd863e327a06dc18d0d86140c39b84892b3e14c4a908851109a213c41c87e1224e4bbc8db827b088640744ac8c3481af535410582d101121fbc43b87f1112a1f4415589c3137e2f7462580d71e221bb41b982e30d7e1af42af85990a7a1f1c15482a302060a2a06bcc4b05a213740e9809d01ae340c2748d1481af18d43df88891a01030e3618384817f29949678229195a235471684870f8221549ed409f800e3d8a04ec00727dd02665128fae812337e46744079a9621f7a03bc0770602027480e8001081a030c2054077813a009c000840d07b601dc003938b00f212849c4932b02e2150c4d78479279621846ad95a701b501e69c5803f102501de04c8001081a0f6c205809d012201dc989809e80ef128403c87c50002009c20583f3013a10341ed817d232239dc3cf8077207e135405f869d10161bcc06b40bf853211e406d4079813a0004013840b081a0f6c04884a1090e0dac00a87ad07f21c7c2f685f1182202fc317809326261e240be91910db2135c73b903f10c22f7c06d807901ba20cc41a884110a24f1c5938bfd180e47bc60040dd88be03740868b2280f30004373807881bb117c22c810d08222c9206dcba716322ea45d28ba3221e2eb205fc027000210341ed840b013a02441fc871f0942005405f809f0c5a464426c8726812312840138015121a00f41bf9313261e03e42a1809081af186caa3409d8c520272061c3db1d79027613d8027002a0274061927d01ae0954168830101e62cc4306910b0a96150c1929561087a0ac46828d0310c249149aa914519a22d7463a40d7a4fa2e2a061c0c30ade1952061c57d07b6000420580c306020bfc75e40c3813a15f4000840b013e0f6c250817d2322030c515854707f1030e000840b026623941fc83970a961e6205fc57d0002102c04f9191094214fc2b6837713ba23943e1883e813f0f6c250817b06fe4c3c472853f07f2015c1cb409d8002102c06180c503de2a544a5817c804f027c009c027002638f2013c74b004e026c17f8d6e804f026c04e809f07c2009c0b386990dee00342024027813a539404d8015004e027c1f0874b01ae475c05f40d786f6003c0cb40bf802a026c04e8027013e539401a8ddf2a0e4cd42ae8a810e960f840a1867706f617340078013140e284405f8b9f0b863fea05fcfb91e661d6c40b9172804f1a4c34f856f0ce6186c4229535004d02d67d28ba8813f0f842be409d80020f841d7409b8136027435a938b0ade0dfc0c1409d813615b49c480988137539400081430cee))))) (q (q (q (ReplayFast.packedGroup 6 0x32e461c8269182e035c426912b1c5a09144b68cae81af35f481740cd80322d240088cb514ca0fec6558097257e0326055808984d2305a03ec01100fa2992023c011003210245a48a6517822b5c036804700fb03348988cab07f632b2023c01915ae2d2465a801114ca2f043c08793187251c42a7401980220d1400c807d05a2011c04481cb17ba29e4579806d0aae04b2044c07d05fe00646258d030032011c68f807d05a22d8462387f10fa218ec8fb404780fa0b4400c801101920bfc0038d1f189629e410580890fea1fb43f587e101e617a41fd8cef01ae34843a48329193a340c1ac8d0d0cea10743678d1509ce44449f9827b081e17349eb916319ca10e402340d785fe347c00880d714f103ce0088019019229e41a2807d05fe1cf468f813505a233e446d80650792121c07980d78dbe035c68140f3868a1cf4690810301e5032600c8bdd002229e4579806d00fa0b441988d21022e567203ec01901921cfc03e808d00222f7453c8af3118e045e055811680fb0d1406486771c4e1cfc03e801900220474912923314f208a413d820b01121fb489587e116c2046467c8e2d022d046610585e907f633bc04b8b9103a2046469087490cf6107464e86bb062104b68988b6119f203341fd8cee819300640088a7900fa006410580c9011a2f7468f8af306620bcc036860f1a4256743d3873903aa2f12064c07d0032032408ec01918960d143ee85688193347c5ee8c4b015e0b9c5b080c912ae340a064d2330e9648940b6860f0d6209a49a68f4f062a278458440af8e96547a046c135027901f61a2866b1c4e19d403d401980fa006409c407d81924dbc2438019025a01f200cc0c926de121c057801905fe047424e401981924dbc24388ab09ba02bc1a28011027e006404685eb153e00844a98d10811b121c3a4867b083a1b3c5bd848f1916438c1fd829a80fb032404640198e92182c93f8487002a04d410883c902d201f468886cb0032438a09fc0c926de004409f413981924dbc24388ab015e00440968139027f19d4079848a8273121c09684dd246604e414e867a8273121c5058d10825b183c57b40c9868a0b44713860f0cd60322057c12d015e04d409c82d1027b002c3504139813602be1a280af1c4e0232057c66b015e0b4430780c998b21e9a057c0110e8a02b445584f512aa17e467483fb015e032467b412d80221d140569235068a014c51a8139025a27fc54d82f312aa236c0eb8afa82730d1471381d3115504b60088745015a04b44b79244825b026c16880110e8a02b491a8015027a04e43358c59025904f6adc809c82730d1402982db167d04b63a586b7050a16a42d386090da6149204dc8ab09ba04b404d88aa815b02b453f412d813a074a064c0c911b622ac27a9014823b0cc4307866910e21e9c30582d1136a22ac36794231362137c5af411784d2308a081c20b068a389c1a587ed22561fd4411936f19f2040c71382690ba248dca718e2d070631f411492cf064e24d2079c3451c4e34449b78d1f1a1a340c1ac8e58815b2f8c05682e718a102b60568cf51a420bf468440ad97c60fec67e80ad118e2be469080f3022e344c4718d08822f33f4473813709423424a7a94dd19060b6c08e88ab00ca0f246f140f39a4e0d147138d2108fe4dba06ecd39068e082c53e40db841a32d2063ccb50f7e32ba058c09b1a2a340c2748d20815f000413a8a76800302c468e8117000229ec10680af018e341407780f31a1e2d8c1968d2501b6037208bc1171a3a031c57a81390d8e34141978321189a04b46924139822e341468e8af5092e51e208bc117189a2bd41768bde825b2ffc64f41179a3a045c05880f39a0a00041988d2509ea0c9464f86c314f6083407992e91899045e68e80b1189a02bc6828b6309ee000453d820d021a2f7c16a8c7f203a0cb418f827b1a4a1f9c64f40ef8432128407740f3843202bc0638d05090e122468780ef8cd21eda058c0b1196d02be6828d2301de2d8c0578cb7292a3472057c0af01df34146918d1d092a03bc692832f20f903be6828d2301de347424a800114f613d447a91930d8632dc1908c9e81df348c57a82f915ea4f3c06384ad1f8d031e62680ef16c60b4468e834f196e42743f78877018e0cc469240ef85a234741a78cb72476341206fc70f0259031e68e8d05117a1b0c1928c9e8173004420640af81be2d8a04dcc8915a501762378831094a130c0a8405397ba02e45e040238bf219bc7eb400b864a014c00583c3080a17a400b827500fa008c242800701c618443078719151224f45cf91530531014e00583c3080a09d48328023204e0fc40b48a892aa212143088555026a2892011c00b0786005c192848504ea008c13483a52442152c4e24023890a09d4011813500fa0b32011c2731901002e13a807d00160c94029400b8046002c13a8331002e01f40b4848504220054365809d07f6017498988452af60f8a02ec4850c1e0cc40038269074a07cc243809d04e60a642ff8e968017002c2428273190209a40924023801612141088007004601741398c81026a43bc5dc405d864a09d403e8053890a0a3c14a8135059a152c02a82ca804709d403e874b0c1e0c9401193390271008e00b848504ea183c07788e70016008c5cf809b0a1601f42148485000e158430786770016050c0d585f904d2) (ReplayFast.packedGroup 6 0x1f64a068327038d053e3258649042e08540ef847109de341461085d70e4a3114198862f0dbe02b46818741043e05541a689050862053c3fa87ed0abe02ac91887852256034412c83d70c390556a24848709ca13ec90588af245e1fd43f685930abe208c8958241048a055492e894f21c10916168920b0fe21f44055923103620aa210fc1df195d08560ef86490c9611c42778d051842085c2eb83310cee1b7c10a80ad1a064914145825b12a21d0463b890323d2332c8ff83eb0abe49442dd938d10de175210ac33116b5083e33483ad0461082e5a08ad083bf09cc15c41c795aa04145a341a18422509a0cec135059905960bc82ba82b7001c12a40db8416036a077c30101dd018e0ef8062826709141e941238e960852089c1e90535043e229834081bf3a6474d40c78342340c4998cae800b004c5f682d10422001c2d9815b00ee105c00292270792547402081330802179c13c40b3800e31c2038c01305a201c419880b317be031c7438be309ba138c04e8bda818f2f8465a811302722ea4470820b01bd02ce198867880e30cc400982d1017201c40098207042201dc5a788e7026e0fd41f689f703f101c61928efb1cb6245c3618b790c7a4a8465a836309ba13a404e8c00804709f447f401380f6008c0de8211002626841138269001a087a009c007069e008c009874b037a0844038850b080a00342f4822f1276248420285e909ba0b441598e71016626d4262908280e3183c0118331000e0c9400980710d4a0f24305804104ee292c1d8820e80e3008c0de821105fe0cc4003834f064a09a44cd874b0796004c26e82d10a220fec0389227055a121c250946b08522df440b8a8e80e31d2c0118007069e0c94134801305fe06f426e82d1042208bc49d86af0e4e286c038871110c500d630883228047008c17f807a80470d3c01182d11c661a942508211000e1c1404e8727179a0cc404e86a280470274198819d069e0b4409184ff05fe09a403280230a724a041fd80c7006a30e2063c8e707f611ac01ac09b1a420594617959c8047067430780070422071c091874b013a0bfc19882d10286182c16b8023149601d2011c023108a0a02011c5b7006a1d2c33b85f9018e118433485c5078a008c08787c906de4012087cebf1dba3cc47ed85d3021e21ca063cac3018e01ba16bc74b05a20fec1f1957b130e17144da86690502359a091c611013a001c3828211069e0c140ce82691b520cc416886511a2208cc09189e90c16190a0cec00703390b565e085bf17b90b3e00381828563143495f40ad849a02b2045cfc301163e6a056d355015a0ac20fbc3550ea1040e2088102837f05b41a981bf03ed0b26ae092e28587074493b42918e9a191210ec6690439044e4ba8ba881130224089428f82f201da034c28f00d20a4212fc33b015611020d2caf917c601b40cc411784be0182056c20b022d00e67da80388023004405640dd80220372090c0110241005600a81a4858300441d54111802a044215fc011073d0aee00883568573004437342b7802a229a03ac01500e90ac60088408855b00449ec42ab8022100a14ec011057d0a6e0088562852b0044a64429380224052146c01113fd0a2e0088a8c850b00442364279802a242a13bc01509a10816008820484eb004454c427180223dca137c01129d109b6008919482d300440b44267802a12aa12ac0150b550946008899c849b00441b24231802a22fa116c015116d089e00886cc843f0044a0a421d802a4fc210bc015108d084e00893d2841f00541374209802222e2103c011081507de008821c83eb004452841f1802229620f1c011149d076e0088a568057005401541d9802228f20ebc011145d072e0088a408383004452e41a3802229320d0c01114ed066e0088a648333004453f41898022290a0c2c011144d05ee0088a7482cb004453c415580222a120a7c011146d05360088a6882930044245413f802229c209ec011150504e60088a48825b004453e411d802228c208cc0111465045e0088a388207004453540f3802229ca06bc01114d9002646b817f001101fe19b807e819b40fc0bf831b1d5903264ef83d71b19031e4bd84f309d902fe6908cb510923452057c44b1e8502363a587a722ce09a41c54089a22a1524891407d85ce0baa03dc0191c65011e713807a803309cc03e82d101123bd4335801900222f045328cb5008e2b5c102860f066201b413487a71976305c243873701561e92044c07d05a200642fc8011011a09cc4c7899314ca32d45a484091c4e19ac80e8089015e21342508841195e32c421580bf197617848f78c91096a32ca05fc60f126e05342f2407d803201f413980bf066232ea05fc07d04e6006405f8ad7011a0bfc65c8011018e299205fc01900fa09cc0088a6501b632d45e0806d066232ec05f80d10f06214c2968cae817f00440648a6480fb09cc00c8011196a2d24204804700fa1e0c42980890e7a035a044c0190cd60bfc057848727aa32ba03ec047002200642048b49196a033465680f300fa19aca6e80af0452121c65784f70a5e2134895810280fb033407980191692004465a8cad081201f439e8cb9022e02fc044411780322d2406b884d2256214444a8cb91782506c658865d2a6e040e716808881e700645a48011196a0334656840900fa011c5e082ff0e7a)) (q (ReplayFast.packedGroup 6 0x168c04682c6802f009400785a3151209a430880168197009402b848704e60c6406582e11d0e07ec71340cb804a003c17b405784d21844012800f00ae168c0658019002d03ae1228e96819700940078057011e1bec037c273026232aa02bc08f00ae1014012800f0bd240fc58891d72a1e01bc0e181bd10ea085c091942680df1014012800f207e17a404f861100de09a4267406faa1e17ec2564057804a101400785e900ae023c81f8b1107021844134865b099d015e012805706ea015c0128319001e475c037808f086e356c1eb8f3f036209cc833408f84e62c2a037c0270945015e1398025001e12945888b0a804b006403780250c1e01ec139826905a2003c18184cf0026009c66b82e100ae3b9a037c0250c1e01ec3a5827304d20b4400780190606004c57e806f002e23248cf83d528fd01be20280130c1e01ec1f8874b001e335c17a806f011e1ea4117801510e1009630784050bd201ec3a5827304d20fc40128ebf17a6032c03182f5011e10740fc8019060607ac1178e1b15f5032e6558335080a01ec001860f07da0b4400785f91192467c4a28085023e03ac87b81fd10da21cc1a390d30ef61fd43f6825326ba1e140c687f9019609bc22282ff11ce31e40978cea804b10141398cab00f609a41f682d1026e0c0c00988e7004e02b41a387f10fb204f49b7866d004a2f3c61393dd1a6d04f603d84050c1e09cc2f48487027a26d4a6b8afa827b543c6ef4137880a183c1398cab00f6000c13482d105fe0814574826f068e2f4c3f88793026e0ad409e848712a6261209ec3470fea1e149b78943227604f209bc74b001e17e4464919f128a543c72f8d89090e047c0ab866c81fb1634910405785c2015c138809709f102462d1808d1c4d006e00d8090817b0a4c05e4057839622ac09c40179a523c9c11b400f8016015c01e800f01fa0804139800f002e389a07ec0fd001e005c09b8273195504de5cc8131a89233ba07ec00b16ae003c00b805700764794032813701fa3cbc09881811db608640a181b1115632aa098c00f0016015c01d80fd1e5e0194071848719d2114c1398e7a81fb003c00b80fc818304c4071400fa3ca05a40058057007600f418384050182003c0ae834f19562d5c1688065043e050a0aec1750e9600344d08e05011e239c3328693080233a2007c4050bd247941a783070016015c007815d02f61d2c006860f032e4d0420e89a1002a23c20bdc34f01820b44032817b028732ac09e8143015626220bdc34f018232ac0058b5705a2087a0aed1e5069e030465584050bd20b4403283f9014a00340a181c902f5050e6a088bb027903060058057007a0304841410f805a39c2060c60f23ca10141f889a102d23814183800b00ae00f45098611011e03041e8810f07661334ad08d110d2601d2087c00b00ae00f40b48a1303520c9c018806e8183131c2a681a8816b02a406840578c1e09cc12d80171c4e43b402891e500ae057402a825b06f63afc0a1806501c63cbc76d8afd021e24f41594057a1da015412d8017080a015c0b480c1064e069c18a822316e20efc0188c8126d61cb4ad380b4818343b420280570bd20144308808f00aa284c2c8825b002e0dec0b491e50352131ca8a80c1232d096e876840500ae014430891e51342023c12d869300f5096e20290ed00a218448f280571342023c0b7830706f605a4509825b0a320a04069806f19d1096e8cb83272ab9015e2f4805680174794009800a84b332ec69087450021095649490e2848b34f461c42419cfa0f3c750423189ba03244ef83cd206d08b6009809e844b4e2c0c1421fa47633a210bc331080a33243fe4215a3ca3a6a107c0ad059e08120dace9b23ca050c07183db1d7e0f747e48edb021e013c7974037806e3b6a0adc3a11d35038e7df8e9b01c6106474d80e323ca00f40b4815b0369037e9d280de8417034c28c8d5a835f2654774875d079a42020c8c0150d69062e18c85a280e702ac0c6818b05b100be2de8085005e01cc3aa876721a6216c0c88252822713ec04b82c320a103e681093c90e1e108a060c1152442082c32882730e9249ec71380c11f8e519c49e89c9026233a2060c1770182115c07c81af022503e654480f8841702041129115022a4e2c16585a283d300543a3860f13cd079e00a847883bb121c1968331002a1d1c5ba8b331896137427286ff0d9e31220aac20701720f6c3d6401582fe0054103822d0bca08b400a864b0e8e1bcc4da841d04622e141d480b8802b192432584ef03ba055438087471c3600544da80f107b62a8a0eec64b06f200560aa86490c9613bc38080151c3626d40e3c08d0b450556324864b09de179200ac0150bca192c324821709de081a00ac01502aa0054324864b09de11c454a91e481b305d403b401582fe0e1c00a833101b24c4c0da8a13268e10ca0aac17f2add040e08180d6829f49cc5ef412983ba079c0f481810e5e455a00ac6fd0de61d1c0a781df0d920b4c32586f3029e26d44058747083a199c19881df188a1b243348fc702520554324917b222a00540e38fc8802b135c00a803b22ad071e19889b082ab0cc4379814f136a05544d88fc882ab0cc40ef8c450de61d1c0a786c9136a1074334880b1f8e04a432386490c96083c26b8ce908fa2a22094c08108a204a454e8f2f213a041410587f1160a) (q (ReplayFast.packedGroup 6 0x349c5f182ef18a1043e13280f797c6241c65d40f18422001c0c040ed84c60062075cb9d246a2c62005c00b051d036600580d881a7002c0a740cb8016045a064c00b02a9002600580088003002c0004079801601e203bc00b00ed02e60058120815f002c1a840a38016341204dc00b17bd024600582aa811f002c14e408d80162a5203dc00b052901d6005837c80df002c6ab406980163c8a031c00b0ae90186005871a80b3002c72040518016105a023c00b124d00de00582068063002c09f402580162d4a00dc00b19cd00660058060802f15ec022886b0b49004600582be801f002c05c400d936239c2005c01104d2003c00584ad001e0034005867104e6129a007c01104e6002c00c86510032005c243800b0036389c00782e51f9d006e0128e58803309a430880190036005c243800d00160c9c0188c81138e34a403481bf0de60a6472c4031802e09a4193800d2766002c1354025801603aa00dc00b004a07140d040198c2200345098bd904d20a7a00bc27304d20034338800b008d003600680110c1e40fc0478011001a002c3078b1e801b183c00582731c4e005c008800b001a519c7e3400d8022003426e8273002e121c16a400d80ca038c1b5800d036a0f8a00bc065002200640ad8016803309cc0058ed6802f12c4032800d078617e4071803701463e6a009c1f103b604743f481f4802301ec005c273003200440058331002e183c3a580130d421a3c81f401980221d2c307801904d2002c1988017060640fc1dd95350471004613480110062183c305874b00360eec34c8063003208dc181805902f2271c60a401b802200c43a580150d4a00644f08238802300c400b860f0c160064008801b207e268c81f82d1090e396494b8d61102d006e0088031002e183c305874b23ca284c18384a129ba28444d7801b00a212d414b8e2f1a9d006e0ee898d0035014628a847a802300c400b860b0c1e00443a5800d002a1a944058691207e0e640b48639101600541f3403180ea183c018808d038e1a4c00a862f00a2182c3a58333221a01ba03ac60f0e961abc33280310d6a0b44a838ddf00a2182c03a8e71001a03b41ee85c8811b0144018860f23ca023435a82d102de043a046c00d0c1e182c04683dd142647943a580911d82459c04d8a110252136a04dc0150a29024600a808d0436284ca158e2e811b05a40288031002e183c30580110e9600341f18035011a02441f3898281231b244da85550e5902368f280310c1e284c028874b0bf21ad4357807505a205bc49685b7005a40347eb8c4506b63b9c0578fba80a3183c26e81d3006b00545114031802e183c3a58011001a20941f0803100a202346ef86af2a0e1bfc33280352796218201ac03529110236018800d07c20044412862f002a0ccc906886100df0b440568019017e09644a0809b1ae22d22028c60f0c16252c01891e502ea05a429c803d043a01443a5816f02c60b4400683e1002220940378ddf0dfe0ccc90682330d4501be00a8693182900c6307860b002220943a586b522ce186c2b780f115450096005822c8037064400a876502e21a4414c4017802e00645b640178036002c00b80528037183c00d80250032171a012c4870d6a3b0404681e5044a168a00dc2d1002e00645e0806f17b9005e3a5800d002a0cc44a68a9080230fec006400f9a4e32ec39f8010801b00941a780250196006ca8780172106003c012800d090e005c0188277079100c6012834f003601ec00a8afa8037009403d801b001e00941a782d10062009c5b7874b001a121c30786af004a335c01ac26905e900c600b908280371014305800f004a0d3c0068487002e004c048922722be0fe400d80311c662e6433a8035145a19d4305800d090e0324069867b17d20952064c60f004a0b44a4882690e0d00c601280130c220d3c00684870c1e0b4400b80271bbe08ec37f84d90061006e00b860b001a121c0078091244e0fe4308860f0ae20324a8386af032e199400d40c9804a004c3058611069e00342438e3317322a4c6ba86750c4636ec1338613066502460128611012201ec3078571001a121c00b8ef90d5d0246012815f02d600342438890806300c4783406f81360c0a006c02500f60094064869900de005c202860b006a0244009800d07f208bc1c0822b0789024604880250197006418140c980de005c0a24091869e009202bc18d1441009600b800f004a015c0c54025802e009404880cb0a32032c0078017004a409c04886110c1603dc99881910192060c8ab861f02b103260078017004a409c308860b01ee09a40648fc68197003c00b8025204e184430580cb01ef4cc41c0950f23ae10141fc890d13cd032e00b80250122409c998800f059e032c99e86b4819709a40128fc7002e409c064d331001e1a6c24d4091846203248244025802e009400785a300af101400c9024804b009400b93310122032c123805705c203dc99e90791e2e0f3c84740f791421ad407b40cba662005c4ca900e81234cc400780170702475c0658995035e10142f483f90b9a2434048908c8197475c1c08025001e005c12382e1076e10142f483f903de243450e8091851212b40f48d52804b003c00b802480af1a040fd8be0804b090475540178c1e00940078057090e09cc0658091023e006400b411f804a003c02b84870196) (ReplayFast.packedGroup 6 0xc1988b49000632d4198801b014e02a405581d1015a139429781b7109a213c04a87e11082449c65a84e5066202b4193801301fe264c4c78c910ebe48a42b9922a8037000c0308331015a32d400d80150e8e32cc4a686cf1956535c26e80478a5e214c3c180cf012e2d2200dc06100060cc40568cb503a232cc00a8747129a1b3c65594d709ba14bc427912725fa2d22001c0a1196a011c00180ad014a285c29888530f06213440f80611782035c00d89ab134e2d540688ce119b2034c573808319b655844739433070640741f58bb71cfe333a041c8530f06020c43f884d108213ac25c813f0d0e1b142e0859d0b2e021c1c440d7814a32cc0018b490d8232d40238003015a029450b8531109e21dc07c40d380da0abc14180d2814332d40238003015a029450b8531109e449c426884100c203cc06b8119249e063c207814d0206558425b8184800706ac0528cb5008e01845e0819b0002263c4c980db004639cc65986c1001e00dc07085cb0006066c00092e3109a210406d82b1115a074403691dd15ae103c1929561192232bc3ff8cb080070f941e192e310a61e0c04180a1097a31b440d877d00064cea050c1d1032a064c164806b014103860cd8cb501b61dc2052ccb5178202940cd806d15ae0384007809d8a160272070c20d008e000429a925110a621fc4278877224e21343f088510fa2008c4c9898f00ce01ac5a480e119222854009827b195e257431e810d0d0e091c15240e189fa247c8db87e925de03843e540d1808e006c0798c1d1f324b8a052c1011692003c01b819b196a011c106853510a61e0c285809d23ca00640cf80d103aa029442888390bea487c1b4840f070611a4658846f1d4904060cd824d196a011c29a88530f0603440e88caf008e048c00940f9995e257400940878822137c8ec88530f06020c43f884d1082207c3a0913124de15ac1ce92dd00d6021c0a284eb0976064c0504061996a32e40cd820d00262f041778061000235f407c40ef821a18ec259868881d71c1422b8836818700dc30a800e816b0f8400740739cfe00da02cc2990025012e01b83a7001d012646e870b074501163cd8012805f0f0c00740138026311200bd16702fe56ca009c013187200bc9228c4a8027005c009832b04ca2caa00bc0f1065a03c4625801709ea004c1958b3c805f312c27a801300460cc4599401784ae006400980170656047200bc00118961d0410691d924a20cac58c4013989613dc061832d189613dc05a8001040645143a0801324a22eb405a8c4b09ee0004009833900b2080c3a0914524a2177c429887f0ede2544426912b111e15ec2f993030f0656b48a480eb189e030c3a6833b10a220d4025857b0be6157c02282210fc2121c24b8017009200bc1b0845c809713dc19c80650406451442987832b5a025443f87412606213489591490b7a021411092510bbe214441a8859035601cc07d8107035a097c09389d704320c040be401381d6312c27b8059189e02d40618203000245144278877224e21343f0912b10a220e40d5820903e2004c0fa818d0d864bb43e591b72882459413d82510202042c227901d01de26440f1828503b2012c88e40eb989613dc18f80c280e713dc491845b06c201ca061cf09189502d660580b504ca30e46258203000213dc8a288590fee45ac61c921903e102d61968c4b0406000427b914510b21fdc9028c388107019c05a40599896080c00084f7228a214c43f805903b207b41c8813118710166625800109ee030c24a808300b2166c31b8682818716542ed8fb08107312c101800109ee451404183c30242213c43b81ab0186050c07540599896080c00084f7228a020c1e180590242245448884950cee04f427b86310cfe51347d885d921f90486625849510b21fdc429887f000254cc2cf8fdf11d230e434185db0bb218cc3188637024243f4196896482430cb44b4405998961254101800109ee4514429887f10a2225402c868b03b101660008c4b092a080c07c867700b1020e6258495010630e4a0480831896125433b84f7187234f48424083865a312c24a8083029e048461c414fa812312a041cc4b09ee04840418677187234f46258001175a18cc48d41218356312c27b8519040600048a2885310fe09940908bad0722303a090c6770ca200043198121270e173c84c859f174105162dc86c10d8a43f20a1c31f173504fe20881ce827b01643414137802a2532098c265034504be73f8010825339fc00c4123821a405a090c65127c2426a08fc5df12b5045e0718ec31e5e03048e4410f9f0224fc7cd40f784c208ba078c257003102ee6908023804606940118af90002066410680bb27920b2442881d50f26054c684810918a102ee0118e4e80ff1e740c681b300fd008e01184871676008c05d81d316ce06641068001090e4f2442791271a120c7c650914d18a102ee1958023090e2cd2011c19901e2019400080230672309405d810f1905008e0e9802309ba07ca011c0f100ca02ec641811700021d040cc82d10a3e073465d8c51064a42749038023194103c607884dd09fe074a078c11701e20b441808a6e81e3000405d8c830e820b3c0c18b6701f603dc18f8abf194102ee08b813505fe03c408f80bb1975047e17f866b052225da08bcd2708fe06640008d27041a045c48780f8822f)))) (q (q (ReplayFast.packedGroup 6 0x4340634027801e00b400685090d9e012c26c40218002004c1688021090e01a483380c701de03d2010c2d10026002c01c801b00c21fc43e88027060a04d400c9227010a008437c86f313de4952042c0390026021400e40278ca2287c9ce801c8017004c168809d004e002c00d803503a622ac7388f3b021a2d8204ec00100260b4404e848700d2419c9ad80c6813b0c14007915f013a0b4400d80610fe21ebc00c803707c204bc2fa925904520af40068a91049610e4a9e806f01aa306204ec1d30ca2287c80680851c5d026e75f90a11d163ca479f8f3d1d8e3cc409992a4803b0074a798a291552025c95286df0ff60ccc86986ea812f0074a798a2915520f54879409582ca27640578c148127175c3024089825a04ac67d40878666495450288d0810b35ec097803681072b5c9228af280ff150400a899e80f706241688065069e04a400d88db17a901e61968265063e010c4f5405583120b44032834f0036036c06e87f50f0a44c45ea8055025101ae00c821b28262684062803680ab015405b865080cf04a401b4061868e22c405c405f8e824982012c06100be0094022cbdd01762c74022885680c30cac02fcd8f12e50096012800e80bb09940244025865a0cc4556801300360ba404d8743042650c43fa88550f3a0094186805d00be1bbc590405f8e8e04dc44d87e317e901763a3813700362c9c60082871a0500961968327155a004c00d82e90426026ca1887f5066208540128139164e2efc082807f028e015a012caad00260cb400d82e9042a0cc404d80250296041449981d6804b0cb41988aad0026006c17482c4803f0cac00f8265004a0174087808500920d4c032832d23ca01dc0218ebf127a272405d8001274e00a439a81ff24a254c495d8c7c804b4c1402191e4803f0c7c196874d04ca0d4c81f849f04160094a978043003d01761a78b6880af3f1c0018f2e80930064009832d06560c7c6118c25165a1e6c6094043826a010c4978125290a284c02480fd03ed012618f819c8087000c889812506561c8a018d2190fea1fac3ce85030d8221249ac8443108500460bf8011270e012434b86a9008615b403c805680234e1c02486a90062010c19e932b0ada4c3c00890c100f2098c33e9227046a0c0a024d38700864cac02c95b30daa012405d8747064e27d44044049800200c49958043261e060c024805d105e2b5c3a1818501b60d343f9887f0fde21dc2c9801315e61a1c45e8aec80bb4cac98785ef002501269c3930f26560cf402180490d5215b403c8697002627a402bc53b0ea101260c188eb00be2ab2018c0430ada05fc01840438ada430464a932b012601642a5857f00860c5c3c5938680871604210804280630d3c9c385070221009601b903f074e4092011c59f04d9000e01180250102000c252847703760fd401b4025804a001c88a80030062161c2c7858300920fd41c9404989460e3401b4025801e00dc0039115000639b4011800300ba0544003816d0d72445450c80490a2a39941aa841a8047008c06180028047000c01f803707ea00940df80e88007008c04080230006187c96380e71439000e00980230356015c03080670002061c168848701f60cac198807b000602ec12b88b10fe21f4415491e5006618f404180bd00d5020e77386e31dd501ae0358fa70dc63e8a035c0851fee4e9c2de8fda80cf008c8f2833100c2004c05d80671d363f3c31e829280cf0cac6cb40618046004c24380fb0c5e0cac00180011b2e1d0c1a487f10fa20aa202bc02323a1012619385092b15008e0b6816102e6001c02480230b0a015c9c34023809205cc003911500460184033806b03ce039449b823c80d701ac132833280d7445411f874d0031019e0b9804900460184003831f064e074c033831502a2097400c4067802638bcad34061800e445400a9535047a40749a683150a4e0542011c1730092001c88a80230ca20454251823d064e181a011c001009205cc0038013090e008c03083270946181c6408fcf018e18ec07a40618092008c0b98a1f1c4e3f3a011c007222a0994011823680af149c353911529d609fc280404980e605cc0b880070026011e2438019065a0c7c0ef80bb0c7a0334413403187ea5042012c00702da2d12011c13505f6099418f8088803732bc65a819b00c2000c00d80230002137c24491d9109a2104012804701762d24658811b249d009665a819b00c2000c011800109be47644268841091251cc192802527e63242012c40f2ac232c2011c001004a32ac0118047013a32ca011ccb50036008c65a819b000600c4428884f0fa2449c65784f5041a32cc5a4804919221b0c8db844f2551012650a827b002618f408682a6808f000ca398cb48063476495d84f51699009665a801b004632d40cd820d0091006e65a83310036046419380130382063401887410246053200dc061066232d400d800116921d0401281131955009600a8747129a0c9c669801300ae048a00dc331196a12bc05689a5195e004c00091d9109e449c2da8b488007000c19880ad196a006c018811927920c9c42780130382449c3dd814c8037000c19880ad010632d400d8bc1008e0094272852f109e449c00985b5195d0096257802511f24b8c16482b1064e21340358067168626945a687e110824fcc91584150c2d011e27080468107) (ReplayFast.packedGroup 5 0xb416880610fe621fc2c982ff1ac2028c29487430125012613d82a0808f01cc024404384ae011a020c257008500fe0488048807b023c024403980b6012201ac887009100c612b93048057095c4cd402784c6012200cc0c50091003603e801a80170d3c000801b0e860b441a4800d00164794038806505a21fc43d782490452019a006c34f0016004c0068019002a008200cc00b060a0b4400d8001001a02b4a1887f50f0a1fc43d787430032019401386f30df227bc03d8129049e167c04440278016003419382d1060e009c0098305003247940b781750056158400e8d7b04aa3442015ca13007a25ac0078887281e0b02006c00b0026003410d800100361d0c16883490fea21545098333004218bca158a15015a218429980be8043479406c816f0ac201ac00e400d8016004c182800100361d0c16883490fe21ebc05d801923ca05bc0b1817500ca00342b08021003a021c114824900a90086000801b0e860b441a487f50f0a1fc43e8806504f635ec15181290c6a0222006c333003200f44b58227062a021a005c34f00160084198800d00260b4400080bb0056121c00186a5018e109c0c28ad712662bca015c00b00420cc4006801305a20c9401584dd23a2020c00780b51ce2142c0168109067e032c04d402b864a0cc4168802b0062217405d82d1001e0f8c0258f0f01621a8c19f865e8063010400780370186483c15b89b715dd00ae198803110ba4da40dc803f0c3e4e2c0158ddf0276135c01a40318e0a39dc19882d1001e0f6c018869300fe120404c8035893a02c48004031866202ec6ef89ad0d4602c4213808280430c34006c00b0002084400382d1001a023417f807700e62edc065825d0042121c0b386a50d56031c51280ea8043024427f400d80160b44038801b003202cc06e8073090e1fc411480691b29002e005808105a2002c2ad8f3d1e7e00840188747001e00544a6800d006e0aec36f8019060600d406285f512c619ac72f8141012a2f32018c55b0002157c745941d066602ec8508ec7061e3cac2e585cf1e0a32643dc880310d23cc400d8019052609bc12b80310a060f6c1f08dc11ec900d6009801906064284039805b056a032404b4021861a002e009800b222a000c07d82d10042023400d80610fe21f44154862f013a1d1c01a8197012100860058013000603ec01082d100360c1403087f10fa20aa450f8327004e344433a82552302032c4ec80c2804f01a48014021801605ac5a293890a7e149c033400b80260b4400580390042023417f801b013a1d1c00a8327003a504c40480f7004d027603087f10fa202ec0e98e71115618f48fb8b60810b)) (q (ReplayFast.packedGroup 4 0x540c886d50012009a005c01b00a6233417380488007001c009800500060cb4195831f20820e8400f4003800e006c078800b090e000c2508177007201dc006400b81e2284c0328007000a002c01d83a10a4655bc01a400b81e2001c009800503c20064005801503221b5400480ec8033078432381f3127600e401f400b80360ccc187805305ce3f3400580e2801b00dc01f803d28920064393801c8017030476d91591f35001e003938700260014005848702ee0084196832b00ba010401880bb00060c7c6bb89e5208209d427e805922a61cb2005c001000e4e1c0328013000a00ac32381e100160cac1968407063e01e402e8219006235dc4f28b6911de20b412182030362017c0a4400b801a03c4005402b809e001e9c38005002600b40019157000e03ec015800d0e7a006c7e5806300de003c01b9245297e1e5426e8075242202ea015c005005a000c8ab911300f2017410c802b207d00b69c380050306121c8c88013004201741958219065a0104015903f0089008600680691f9500768bc8d028017045c7e68f9b0f6a3b6a002c00500160d3c01280f10036164c1689455068e1fc43d7824b0452011a002c00b02fe4e1c1a78013000a0084005938705fe0d3c00280f1003600740268046803b0044019800500262fb4008801d0d5a) (q (ReplayFast.packedGroup 3 0x4c001802523ca007c18f8593002205fc028802f030e002c000828d034a0034176806d1db63e6c0148fbe801b061408f8af28017037c2f740098006001400987dd1f9a03c476d8f9b247e1ee44018761254a3efc01b800f07ca0f0c1ed808a800f00049c38025042a008c7e54003800600040038013000a0024196832b063e02ec02e90410e6a0cec02085df003e164c0bf8ec90086524c06689770dc2196423340098036000c00080070026001400484870016419c58782e7010a015a005c0f1000e004c0018009094200e4002803f013d0026078801b0002001400b82cf22ae3bdc0c1820f01f648243f887d10016) (ReplayFast.packedGroup 0 0x2800300020bc400340018012017419680050656)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31360 : (runProg 6 (evenMask 217) (s31360,get4 s31360 0) p31360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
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
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h84 h86 h88 h90 h94 h100 h104 h106 h112
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R (R Z7283 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z761 15),Z4676,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2072 104),(R (R Z5303 u84 84) u112 112),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6218 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3830,(R Z7815 u118 118),(R (R Z193 u84 84) u100 100)⟩,⟨Z1248,Z4870,Z1248,Z1248⟩,⟨Z2238,(R (R Z5615 u36 36) u100 100),Z2238,Z2238⟩,⟨Z3091,(R Z6719 u70 70),Z3091,Z3091⟩⟩,⟨⟨Z466,Z4160,Z466,Z466⟩,⟨Z1439,Z5030,Z1439,Z1439⟩,⟨Z2366,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2366,Z2366⟩,⟨(R u63 Z3232 63),(R Z6993 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z614,Z4458,Z614,Z614⟩,⟨(R Z1763 u106 106),(R Z5176 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2622 113),(R (R Z5962 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3394,(R (R (R Z7173 u18 18) u82 82) u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,Z7387,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4733,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2108,(R (R (R Z5466 u36 36) u100 100) u106 106),Z2108,Z2108⟩,⟨(R u113 Z2947 113),(R Z6444 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3874,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1309 u18 18) u30 30),(R Z4917 u112 112),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2278,(R (R Z5671 u36 36) u100 100),Z2278,Z2278⟩,⟨Z3111,(R (R Z6756 u18 18) u82 82),Z3111,Z3111⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R (R Z4214 u36 36) u84 84) u100 100),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u94 Z1529 94),(R (R Z5066 u84 84) u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4538 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1893,(R (R Z5226 u84 84) u90 90),Z1893,Z1893⟩,⟨(R Z2668 u36 36),(R Z6084 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3460,(R (R (R Z7194 u18 18) u82 82) u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3733,Z7679,(R (R Z87 u70 70) u82 82)⟩,⟨Z978,(R Z4773 u84 84),Z978,Z978⟩,⟨Z2145,(R Z5539 u90 90),Z2145,Z2145⟩,⟨Z2988,(R Z6564 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4012 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,(R Z4962 u112 112),Z1382,Z1382⟩,⟨Z2327,Z5720,Z2327,Z2327⟩,⟨(R u63 Z3127 63),Z6873,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4352,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5120 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),(R Z5812 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R (R Z7052 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z710,(R (R (R Z4574 u36 36) u100 100) u112 112),Z710,Z710⟩,⟨Z1923,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1923,Z1923⟩,⟨(R u49 Z2717 49),Z6140,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3542,(R (R Z7229 u18 18) u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,Z7760,(R u65 Z130 65)⟩,⟨(R u88 Z1165 88),(R Z4842 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2189,(R (R Z5569 u90 90) u106 106),Z2189,Z2189⟩,⟨(R u63 Z3036 63),Z6659,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4098,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,(R Z5008 u112 112),Z1402,Z1402⟩,⟨Z2350,Z5746,Z2350,Z2350⟩,⟨Z3182,(R (R (R Z6909 u18 18) u70 70) u82 82),Z3182,Z3182⟩⟩,⟨⟨Z595,(R (R Z4408 u90 90) u112 112),Z595,Z595⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),(R Z5852 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R Z7135 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z744 79),Z4628,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1961 104),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u63 Z2824 63),(R (R Z6186 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3589,(R (R Z7259 u18 18) u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R (R Z7287 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),Z4686,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u104 Z2080 104) u112 112),(R Z5420 u90 90),(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u104 Z2891 104),(R (R Z6224 u18 18) u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z206 1),Z3847,(R Z7838 u118 118),(R u1 Z206 1)⟩,⟨Z1260,(R Z4883 u106 106),Z1260,Z1260⟩,⟨Z2243,(R (R Z5634 u106 106) u112 112),Z2243,Z2243⟩,⟨Z3095,(R (R Z6729 u70 70) u118 118),Z3095,Z3095⟩⟩,⟨⟨Z475,Z4170,Z475,Z475⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5038 u106 106) u112 112),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2382,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2382,Z2382⟩,⟨(R u63 Z3237 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R (R Z4476 u36 36) u100 100),Z618,Z618⟩,⟨(R Z1788 u36 36),(R Z5183 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),Z6008,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,(R (R Z7179 u18 18) u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3699,Z7646,(R u65 Z32 65)⟩,⟨Z917,(R Z4744 u106 106),Z917,Z917⟩,⟨(R Z2131 u106 106),(R Z5481 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2956 113),Z6472,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3879,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1314 u18 18) u30 30),(R Z4925 u84 84),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5698 u112 112),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3115,(R (R Z6761 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4238 u84 84) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1536 94),(R Z5072 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5789 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,Z4550,Z669,Z669⟩,⟨Z1900,(R (R (R Z5231 u84 84) u90 90) u112 112),Z1900,Z1900⟩,⟨Z2684,(R (R Z6096 u70 70) u118 118),Z2684,Z2684⟩,⟨Z3498,(R (R (R Z7201 u18 18) u82 82) u85 85),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3742,(R Z7683 u118 118),(R u1 Z100 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z4780 u84 84) u112 112),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2149,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2149,Z2149⟩,⟨Z2992,Z6607,Z2992,Z2992⟩⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,⟨Z1389,(R (R Z4975 u90 90) u112 112),Z1389,Z1389⟩,⟨Z2331,Z5724,Z2331,Z2331⟩,⟨(R u63 Z3140 63),(R Z6891 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,(R Z4372 u90 90),Z579,Z579⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5138 u36 36) u100 100),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2530 113),(R Z5824 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),Z7067,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4582 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1931,(R Z5263 u84 84),Z1931,Z1931⟩,⟨(R (R Z2750 u85 85) u118 118),Z6152,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3560,(R (R Z7234 u18 18) u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z149,Z3794,(R Z7764 u118 118),Z149⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4852 u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2211,(R (R Z5581 u90 90) u112 112),Z2211,Z2211⟩,⟨(R u127 Z3050 127),Z6672,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4124 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1406,(R (R Z5012 u36 36) u100 100),Z1406,Z1406⟩,⟨Z2354,(R (R (R Z5754 u36 36) u100 100) u106 106),Z2354,Z2354⟩,⟨(R Z3200 u30 30),(R (R (R Z6914 u18 18) u70 70) u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z602,(R Z4419 u90 90),Z602,Z602⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5157,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R Z5859 u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7158,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),Z4646,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),(R Z5280 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2840 127),(R (R Z6196 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3596,(R (R Z7264 u18 18) u82 82),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R (R Z7291 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z785 79),Z4700,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2084,Z5435,Z2084,Z2084⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3858,Z7845,(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1283 u90 90),Z4892,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2249,(R (R Z5653 u36 36) u100 100),Z2249,Z2249⟩,⟨Z3100,(R Z6746 u118 118),Z3100,Z3100⟩⟩,⟨⟨Z482,(R (R Z4197 u84 84) u90 90),Z482,Z482⟩,⟨(R Z1470 u30 30),(R Z5043 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z5777 u36 36) u100 100),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3247 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4514 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1812 u100 100),(R Z5211 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2645,(R (R (R Z6034 u18 18) u70 70) u82 82),Z2645,Z2645⟩,⟨Z3420,(R (R Z7184 u18 18) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,Z7651,(R u1 Z37 1)⟩,⟨Z941,(R Z4754 u90 90),Z941,Z941⟩,⟨Z2137,(R (R Z5490 u106 106) u112 112),Z2137,Z2137⟩,⟨Z2968,Z6539,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z317 15),Z3885,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1364,(R (R Z4930 u84 84) u106 106),Z1364,Z1364⟩,⟨Z2300,(R (R Z5711 u36 36) u100 100),Z2300,Z2300⟩,⟨Z3119,Z6817,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z539 79),(R Z4316 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5104 u90 90),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2477,(R (R Z5798 u106 106) u112 112),Z2477,Z2477⟩,⟨Z3264,(R (R Z7043 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z689,(R (R Z4560 u36 36) u100 100),Z689,Z689⟩,⟨Z1907,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1907,Z1907⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6104 u18 18) u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3512,(R (R Z7219 u18 18) u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,Z7744,(R u65 Z115 65)⟩,⟨(R Z1046 u22 22),(R Z4814 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2153,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2153,Z2153⟩,⟨(R (R Z3014 u90 90) u106 106),Z6615,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4056 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1394,(R Z4984 u106 106),Z1394,Z1394⟩,⟨Z2341,(R Z5732 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3154 127),(R (R Z6899 u70 70) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z585,(R (R (R Z4384 u36 36) u90 90) u100 100),Z585,Z585⟩,⟨(R u94 Z1645 94),(R Z5144 u112 112),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2534 113),(R (R Z5839 u106 106) u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7113,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),(R Z4593 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1941,(R Z5267 u84 84),Z1941,Z1941⟩,⟨Z2774,(R Z6164 u118 118),Z2774,Z2774⟩,⟨Z3566,(R (R Z7249 u18 18) u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3813,(R Z7768 u118 118),(R Z164 u36 36)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4856,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2218,(R (R Z5598 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u127 Z3061 127),Z6688,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R (R Z5016 u36 36) u100 100),Z1410,Z1410⟩,⟨Z2358,(R (R Z5758 u36 36) u100 100),Z2358,Z2358⟩,⟨Z3209,(R Z6929 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z606,(R (R Z4430 u36 36) u100 100),Z606,Z606⟩,⟨(R Z1735 u36 36),(R Z5161 u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z5870 u112 112),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3359,Z7163,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z752 79),(R Z4656 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2007 104),(R (R Z5288 u84 84) u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2849 127),(R (R Z6203 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3616,(R (R Z7269 u18 18) u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,Z7340,(R u65 Z24 65)⟩,⟨(R u79 Z790 79),(R Z4716 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2096,(R Z5457 u106 106),Z2096,Z2096⟩,⟨(R u49 Z2932 49),Z6292,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3864,Z7850,(R Z268 u22 22)⟩,⟨Z1291,Z4910,Z1291,Z1291⟩,⟨Z2258,(R (R Z5664 u36 36) u100 100),Z2258,Z2258⟩,⟨Z3107,(R (R Z6751 u18 18) u82 82),Z3107,Z3107⟩⟩,⟨⟨Z486,(R Z4202 u84 84),Z486,Z486⟩,⟨(R u94 Z1483 94),(R (R Z5059 u84 84) u90 90),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z5781 u36 36) u100 100),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3251 127),(R Z7028 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4522,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1817,(R (R Z5222 u84 84) u90 90),Z1817,Z1817⟩,⟨Z2656,(R Z6062 u70 70),Z2656,Z2656⟩,⟨Z3451,(R (R (R Z7189 u18 18) u82 82) u85 85),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z7673,(R u1 Z44 1)⟩,⟨(R Z965 u84 84),(R Z4764 u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2141,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2141,Z2141⟩,⟨Z2980,Z6551,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z334 79),(R Z3995 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1371,(R Z4936 u84 84),Z1371,Z1371⟩,⟨Z2317,(R (R Z5715 u36 36) u100 100),Z2317,Z2317⟩,⟨Z3123,Z6842,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z550 79),Z4336,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5111 u90 90) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),Z5804,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R (R Z7048 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4566 u36 36) u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1918,(R Z5247 u84 84),Z1918,Z1918⟩,⟨(R u49 Z2705 49),Z6131,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3524,(R (R Z7224 u18 18) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7755,(R u65 Z126 65)⟩,⟨(R Z1153 u24 24),(R Z4825 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2157,(R Z5558 u90 90),Z2157,Z2157⟩,⟨Z3018,(R Z6624 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4082 u36 36) u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1398,Z5003,Z1398,Z1398⟩,⟨Z2345,(R Z5737 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R (R (R Z6904 u18 18) u70 70) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z590,(R (R Z4394 u90 90) u106 106),Z590,Z590⟩,⟨Z1659,(R (R Z5149 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2538 113),(R Z5845 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z7131,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z738 15),Z4604,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1945 u40 40),(R (R (R Z5271 u36 36) u84 84) u100 100),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2808 63),(R (R (R Z6174 u18 18) u82 82) u85 85),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3575,(R (R Z7254 u18 18) u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z172,Z3826,Z7808,Z172⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2229,(R (R Z5608 u36 36) u100 100),Z2229,Z2229⟩,⟨Z3073,Z6700,Z3073,Z3073⟩⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,⟨Z1414,(R (R Z5020 u36 36) u100 100),Z1414,Z1414⟩,⟨Z2362,(R (R (R Z5764 u36 36) u100 100) u112 112),Z2362,Z2362⟩,⟨(R u94 Z3216 94),(R Z6977 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z610,(R Z4442 u106 106),Z610,Z610⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5172 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2597 49),(R (R Z5886 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3376,(R Z7168 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z757 79),(R Z4664 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2029,(R (R Z5295 u84 84) u106 106),Z2029,Z2029⟩,⟨Z2859,(R (R Z6212 u18 18) u82 82),Z2859,Z2859⟩,⟨Z3620,(R (R Z7279 u18 18) u82 82),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R (R Z7284 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R Z4678 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R Z5307 u84 84) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6219 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z194,Z3831,(R Z7817 u118 118),Z194⟩,⟨Z1251,(R Z4872 u112 112),Z1251,Z1251⟩,⟨Z2240,(R (R Z5616 u36 36) u100 100),Z2240,Z2240⟩,⟨Z3092,(R Z6721 u70 70),Z3092,Z3092⟩⟩,⟨⟨Z469,(R Z4162 u106 106),Z469,Z469⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5032 u112 112),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2367,(R (R (R (R Z5770 u36 36) u100 100) u106 106) u112 112),Z2367,Z2367⟩,⟨(R u63 Z3233 63),(R Z6996 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z615,Z4460,Z615,Z615⟩,⟨Z1765,(R Z5177 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,(R (R Z7175 u18 18) u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,Z7391,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4737 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2125,(R (R (R Z5469 u36 36) u100 100) u112 112),Z2125,Z2125⟩,⟨(R u113 Z2952 113),Z6448,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3875,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1310 u18 18) u30 30),Z4918,(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z5673 u106 106),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3112,(R (R Z6758 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R Z4216 u36 36) u84 84) u100 100),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1530 94),(R Z5067 u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5786 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4542,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1894,(R (R (R Z5228 u84 84) u90 90) u106 106),Z1894,Z1894⟩,⟨(R Z2670 u36 36),(R Z6086 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3464,(R (R (R Z7198 u18 18) u82 82) u85 85),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7680 u118 118),Z88⟩,⟨Z979,(R (R (R Z4774 u36 36) u84 84) u100 100),Z979,Z979⟩,⟨Z2146,(R (R (R Z5542 u36 36) u90 90) u100 100),Z2146,Z2146⟩,⟨Z2989,Z6587,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z344 79),(R Z4024 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1383,(R Z4968 u90 90),Z1383,Z1383⟩,⟨Z2328,(R Z5721 u112 112),Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R Z6876 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z565,(R Z4356 u112 112),Z565,Z565⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5127,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),(R Z5813 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),Z7058,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z713 94),(R (R (R Z4575 u36 36) u100 100) u112 112),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1924,(R Z5259 u84 84),Z1924,Z1924⟩,⟨(R u49 Z2719 49),Z6147,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3543,(R (R Z7230 u18 18) u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3773,(R Z7761 u118 118),Z139⟩,⟨(R Z1181 u85 85),(R Z4845 u112 112),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2191,(R (R Z5571 u90 90) u106 106),Z2191,Z2191⟩,⟨(R u63 Z3037 63),Z6660,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4100,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1403,Z5009,Z1403,Z1403⟩,⟨Z2351,(R Z5747 u112 112),Z2351,Z2351⟩,⟨Z3194,(R (R (R Z6911 u18 18) u70 70) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z599,(R Z4412 u90 90),Z599,Z599⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5154 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),(R Z5853 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z7136,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z745 79),Z4632,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R (R (R Z5276 u36 36) u84 84) u100 100),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u63 Z2826 63),(R (R Z6188 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3591,(R (R Z7261 u18 18) u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R (R (R Z7288 u18 18) u82 82) u118 118),(R u1 Z15 1)⟩,⟨(R u15 Z766 15),Z4690,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R (R Z5421 u36 36) u90 90) u100 100),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R (R Z6225 u18 18) u82 82) u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3848,Z7839,(R u1 Z213 1)⟩,⟨Z1261,(R (R Z4885 u106 106) u112 112),Z1261,Z1261⟩,⟨Z2245,(R Z5637 u106 106),Z2245,Z2245⟩,⟨Z3096,(R (R Z6731 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨Z477,(R Z4174 u112 112),Z477,Z477⟩,⟨(R Z1445 u84 84),(R Z5039 u106 106),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2383,(R (R Z5774 u36 36) u100 100),Z2383,Z2383⟩,⟨(R u63 Z3238 63),(R Z7000 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4486 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1789 u36 36),Z5186,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2634 113),Z6015,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3413,(R (R Z7180 u18 18) u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,Z7647,(R u65 Z34 65)⟩,⟨Z922,Z4745,Z922,Z922⟩,⟨(R Z2133 u106 106),Z5482,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2958 113),Z6474,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3880,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z4926 u84 84),Z1341,Z1341⟩,⟨(R (R Z2293 u100 100) u112 112),(R (R Z5708 u36 36) u100 100),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3116,(R (R (R Z6762 u18 18) u82 82) u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4240 u84 84) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5088 u90 90),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2467,(R Z5792 u112 112),Z2467,Z2467⟩,⟨(R u127 Z3260 127),(R (R (R Z7038 u18 18) u82 82) u85 85),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,Z4551,Z671,Z671⟩,⟨Z1901,(R (R Z5232 u84 84) u90 90),Z1901,Z1901⟩,⟨(R Z2694 u100 100),(R Z6100 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3505,(R (R Z7215 u18 18) u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7684,(R u1 Z101 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4782 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2150,(R (R (R (R Z5547 u36 36) u90 90) u100 100) u112 112),Z2150,Z2150⟩,⟨Z3002,Z6608,Z3002,Z3002⟩⟩,⟨⟨Z354,(R Z4034 u112 112),Z354,Z354⟩,⟨Z1390,(R Z4976 u90 90),Z1390,Z1390⟩,⟨Z2338,(R Z5725 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R Z6893 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z580,(R Z4374 u90 90),Z580,Z580⟩,⟨(R Z1629 u30 30),Z5139,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2531 113),(R Z5828 u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),(R Z7077 u85 85),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4584 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1932,(R (R Z5264 u84 84) u112 112),Z1932,Z1932⟩,⟨Z2755,Z6155,Z2755,Z2755⟩,⟨Z3561,(R (R Z7235 u18 18) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z153,Z3799,Z7765,Z153⟩,⟨(R u88 Z1216 88),Z4853,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2212,(R (R Z5583 u90 90) u112 112),Z2212,Z2212⟩,⟨(R u127 Z3051 127),Z6675,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4132,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R (R Z5013 u36 36) u100 100),Z1407,Z1407⟩,⟨Z2355,(R (R Z5755 u36 36) u100 100),Z2355,Z2355⟩,⟨(R Z3201 u30 30),(R (R (R (R Z6915 u18 18) u70 70) u82 82) u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z603,(R Z4420 u90 90),Z603,Z603⟩,⟨Z1712,(R Z5158 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2569 113),(R Z5863 u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3353,Z7159,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z749 79),(R Z4650 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2002 u40 40),(R (R Z5281 u84 84) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2841 127),(R (R Z6198 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3613,(R (R Z7266 u18 18) u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R (R (R Z7292 u18 18) u82 82) u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R Z4710 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2089,(R (R Z5444 u36 36) u100 100),Z2089,Z2089⟩,⟨Z2912,(R (R Z6230 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z256,Z3859,(R Z7846 u118 118),Z256⟩,⟨(R Z1285 u90 90),(R Z4894 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2252,Z5654,Z2252,Z2252⟩,⟨Z3101,Z6747,Z3101,Z3101⟩⟩,⟨⟨Z483,(R (R Z4198 u84 84) u90 90),Z483,Z483⟩,⟨(R Z1471 u30 30),Z5046,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z5778 u36 36) u100 100),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3248 127),(R Z7015 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4515 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1813 u100 100),(R (R (R Z5212 u36 36) u84 84) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,(R (R (R Z6035 u18 18) u70 70) u82 82),Z2647,Z2647⟩,⟨Z3434,(R (R Z7185 u18 18) u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,Z7656,(R u1 Z39 1)⟩,⟨Z960,Z4757,Z960,Z960⟩,⟨Z2138,(R Z5505 u112 112),Z2138,Z2138⟩,⟨Z2977,Z6540,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z320 15),Z3950,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R Z4931 u84 84),Z1366,Z1366⟩,⟨Z2303,(R (R Z5712 u36 36) u100 100),Z2303,Z2303⟩,⟨Z3120,Z6819,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z543 79),Z4320,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R Z2478 u40 40),(R Z5801 u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),(R (R Z7044 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4561 u36 36) u100 100) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1911,(R (R Z5240 u84 84) u106 106),Z1911,Z1911⟩,⟨(R (R Z2698 u84 84) u100 100),Z6108,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3514,(R (R Z7221 u18 18) u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R Z7746 u118 118),(R u65 Z116 65)⟩,⟨(R Z1048 u22 22),(R (R Z4819 u90 90) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2154,(R (R Z5552 u90 90) u106 106),Z2154,Z2154⟩,⟨(R (R Z3015 u90 90) u106 106),Z6616,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4068 u90 90),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1395,Z4985,Z1395,Z1395⟩,⟨Z2342,(R Z5733 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z6900 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z587,(R Z4388 u90 90),Z587,Z587⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5145,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2535 113),(R Z5841 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z7114,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z734 15),(R Z4596 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1942,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1942,Z1942⟩,⟨(R Z2776 u22 22),Z6168,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3569,(R (R Z7251 u18 18) u82 82),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3816,Z7786,(R Z165 u36 36)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4858,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2219,Z5599,Z2219,Z2219⟩,⟨(R u127 Z3062 127),(R Z6694 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4140,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,(R (R (R Z5017 u36 36) u100 100) u112 112),Z1411,Z1411⟩,⟨Z2359,(R (R Z5759 u36 36) u100 100),Z2359,Z2359⟩,⟨(R u94 Z3210 94),(R Z6968 u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z607,(R (R Z4432 u36 36) u100 100),Z607,Z607⟩,⟨(R Z1736 u36 36),Z5164,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2594,(R Z5871 u112 112),Z2594,Z2594⟩,⟨Z3372,(R Z7165 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4657 u106 106) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2009 104),(R (R Z5292 u84 84) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2850 127),(R (R Z6204 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3617,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,Z7356,(R u65 Z25 65)⟩,⟨(R u79 Z792 79),(R Z4718 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2104,(R Z5460 u112 112),Z2104,Z2104⟩,⟨(R u113 Z2940 113),(R Z6332 u85 85),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z269,Z3866,(R Z7851 u118 118),Z269⟩,⟨Z1292,(R (R Z4911 u36 36) u100 100),Z1292,Z1292⟩,⟨Z2261,(R (R (R Z5665 u36 36) u100 100) u106 106),Z2261,Z2261⟩,⟨Z3108,(R (R Z6752 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z496,(R Z4204 u84 84),Z496,Z496⟩,⟨Z1492,(R Z5062 u84 84),Z1492,Z1492⟩,⟨Z2401,(R (R Z5782 u36 36) u100 100),Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R (R Z7029 u70 70) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4525 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,(R (R Z5223 u84 84) u90 90),Z1871,Z1871⟩,⟨Z2658,(R Z6064 u70 70),Z2658,Z2658⟩,⟨Z3452,(R (R (R Z7190 u18 18) u82 82) u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z7674,(R u65 Z63 65)⟩,⟨(R Z966 u84 84),Z4765,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2142,(R Z5533 u90 90),Z2142,Z2142⟩,⟨Z2981,Z6555,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z335 79),(R Z3996 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1375,Z4955,Z1375,Z1375⟩,⟨Z2318,(R (R Z5716 u36 36) u100 100),Z2318,Z2318⟩,⟨Z3124,Z6844,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),Z4340,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5112 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),(R Z5807 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),(R (R Z7049 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z704,(R (R Z4568 u36 36) u100 100),Z704,Z704⟩,⟨Z1919,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1919,Z1919⟩,⟨(R u49 Z2706 49),Z6132,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7756,(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R Z4834 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2158,(R (R Z5562 u90 90) u112 112),Z2158,Z2158⟩,⟨(R u63 Z3023 63),Z6628,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4084 u36 36) u100 100),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1399,(R Z5005 u106 106),Z1399,Z1399⟩,⟨Z2347,Z5742,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R (R (R Z6905 u18 18) u70 70) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z591,(R (R Z4396 u90 90) u106 106),Z591,Z591⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R Z5846 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,Z7132,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z741 15),(R Z4608 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1951 104),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u63 Z2811 63),(R (R (R Z6176 u18 18) u82 82) u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3577,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3827,(R Z7810 u118 118),(R Z188 u84 84)⟩,⟨Z1235,(R (R Z4865 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2230,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2230,Z2230⟩,⟨Z3082,(R Z6712 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z459,(R (R Z4151 u36 36) u100 100),Z459,Z459⟩,⟨Z1426,(R Z5022 u106 106),Z1426,Z1426⟩,⟨Z2363,(R (R Z5766 u36 36) u100 100),Z2363,Z2363⟩,⟨(R u94 Z3219 94),(R Z6978 u70 70),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z611,(R Z4444 u106 106),Z611,Z611⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5173 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2598 49),Z5938,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,Z7169,Z3378,Z3378⟩⟩,⟨⟨Z758,(R Z4666 u106 106),Z758,Z758⟩,⟨(R u104 Z2059 104),(R (R Z5297 u84 84) u106 106),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2860,(R (R Z6214 u18 18) u82 82),Z2860,Z2860⟩,⟨Z3632,(R (R Z7280 u18 18) u82 82),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R (R (R Z7285 u18 18) u82 82) u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R Z4680 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R Z5308 u84 84) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6220 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z200 1),Z3832,Z7833,(R u1 Z200 1)⟩,⟨Z1254,(R Z4876 u106 106),Z1254,Z1254⟩,⟨Z2241,(R Z5618 u106 106),Z2241,Z2241⟩,⟨Z3093,(R Z6727 u70 70),Z3093,Z3093⟩⟩,⟨⟨Z471,(R Z4164 u106 106),Z471,Z471⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5036 u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2368,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2368,Z2368⟩,⟨(R u63 Z3234 63),(R Z6997 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z616,Z4466,Z616,Z616⟩,⟨Z1783,Z5178,Z1783,Z1783⟩,⟨(R u113 Z2624 113),Z5984,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,(R (R Z7176 u18 18) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,(R Z7482 u85 85),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4740,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2128,(R (R Z5472 u36 36) u100 100),Z2128,Z2128⟩,⟨(R u113 Z2953 113),Z6456,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨(R Z1311 u30 30),(R (R Z4923 u84 84) u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R Z5689 u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨Z3113,(R (R Z6759 u18 18) u82 82),Z3113,Z3113⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4232 u84 84),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5068 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5787 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7035 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4546,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1896,(R (R Z5229 u84 84) u90 90),Z1896,Z1896⟩,⟨(R Z2671 u36 36),(R Z6088 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3465,(R (R (R Z7199 u18 18) u82 82) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,Z7681,(R u1 Z91 1)⟩,⟨Z980,(R Z4775 u84 84),Z980,Z980⟩,⟨Z2147,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z2147,Z2147⟩,⟨Z2990,Z6588,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z346 79),Z4026,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1387,(R (R (R Z4969 u36 36) u90 90) u100 100),Z1387,Z1387⟩,⟨Z2329,Z5722,Z2329,Z2329⟩,⟨(R u63 Z3136 63),(R Z6879 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z567,Z4360,Z567,Z567⟩,⟨Z1606,(R (R Z5128 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2528 113),(R (R Z5819 u106 106) u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),Z7062,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u94 Z716 94),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1929,(R Z5260 u84 84),Z1929,Z1929⟩,⟨(R u113 Z2738 113),Z6148,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,(R (R Z7232 u18 18) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3774,Z7762,Z141⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4849 u36 36) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2193,(R (R Z5573 u90 90) u112 112),Z2193,Z2193⟩,⟨(R u127 Z3045 127),(R Z6667 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4106 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,Z5010,Z1404,Z1404⟩,⟨Z2352,(R Z5749 u112 112),Z2352,Z2352⟩,⟨Z3198,(R (R (R Z6912 u18 18) u70 70) u82 82),Z3198,Z3198⟩⟩,⟨⟨Z600,(R Z4417 u90 90),Z600,Z600⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5155 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2546 49),Z5855,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,Z7148,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z746 79),(R Z4636 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,(R (R Z5278 u84 84) u106 106),Z1977,Z1977⟩,⟨(R u127 Z2834 127),(R (R Z6194 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3593,(R (R Z7262 u18 18) u82 82),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R (R Z7289 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R Z4694 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R Z5427 u90 90) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨(R u104 Z2902 104),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,(R Z7840 u118 118),(R u65 Z233 65)⟩,⟨Z1274,(R Z4887 u106 106),Z1274,Z1274⟩,⟨Z2246,(R Z5643 u112 112),Z2246,Z2246⟩,⟨Z3097,Z6738,Z3097,Z3097⟩⟩,⟨⟨Z478,(R Z4176 u112 112),Z478,Z478⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5041 u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2384,(R (R (R Z5775 u36 36) u100 100) u112 112),Z2384,Z2384⟩,⟨(R u63 Z3239 63),(R Z7011 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4498 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,(R Z5189 u112 112),Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z6016,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R (R Z7182 u18 18) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3703,Z7648,Z35⟩,⟨Z923,(R Z4747 u112 112),Z923,Z923⟩,⟨(R Z2134 u106 106),Z5483,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2961,Z6476,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),Z3881,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1343,(R (R (R Z4927 u36 36) u84 84) u100 100),Z1343,Z1343⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R Z5709 u36 36) u100 100),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨Z3117,(R (R Z6763 u18 18) u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z519 15),(R Z4244 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z5092 u36 36) u100 100),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R Z2475 u40 40),(R Z5796 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3261 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z676,(R (R Z4553 u36 36) u100 100),Z676,Z676⟩,⟨Z1905,(R (R Z5234 u84 84) u90 90),Z1905,Z1905⟩,⟨(R Z2695 u84 84),(R (R Z6102 u18 18) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3506,(R (R Z7217 u18 18) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R Z7685 u118 118),(R u1 Z103 1)⟩,⟨(R Z995 u24 24),(R Z4799 u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2151,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2151,Z2151⟩,⟨(R Z3012 u106 106),Z6611,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4036 u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1392,Z4980,Z1392,Z1392⟩,⟨Z2339,(R Z5728 u112 112),Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R Z6897 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z581,(R Z4378 u90 90),Z581,Z581⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5141 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2532 113),(R Z5834 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3297 127),Z7108,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4588 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1933,(R Z5265 u84 84),Z1933,Z1933⟩,⟨Z2761,Z6156,Z2761,Z2761⟩,⟨Z3563,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z158,Z3810,(R Z7766 u118 118),Z158⟩,⟨(R u88 Z1217 88),Z4854,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2214,(R (R Z5588 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u127 Z3056 127),Z6676,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4134 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,(R (R (R Z5014 u36 36) u100 100) u106 106),Z1408,Z1408⟩,⟨Z2356,(R (R Z5756 u36 36) u100 100),Z2356,Z2356⟩,⟨(R Z3202 u30 30),(R (R (R Z6916 u18 18) u70 70) u82 82),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z604,Z4422,Z604,Z604⟩,⟨(R Z1733 u36 36),Z5159,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2570 113),(R Z5864 u112 112),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3355,Z7160,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z750 79),(R Z4652 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2004 104),(R Z5283 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2846 127),(R (R Z6200 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3614,(R (R Z7267 u18 18) u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,Z7331,(R u65 Z22 65)⟩,⟨(R u79 Z787 79),(R Z4712 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2090,Z5446,Z2090,Z2090⟩,⟨(R u49 Z2920 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z258,Z3860,(R Z7848 u118 118),Z258⟩,⟨(R Z1286 u90 90),(R Z4899 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2254,Z5658,Z2254,Z2254⟩,⟨Z3105,(R (R Z6748 u18 18) u82 82),Z3105,Z3105⟩⟩,⟨⟨Z484,(R (R Z4199 u84 84) u90 90),Z484,Z484⟩,⟨(R u94 Z1479 94),(R Z5047 u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R (R Z5779 u36 36) u100 100) u112 112),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3249 127),(R Z7023 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4516 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1814 u100 100),(R (R Z5215 u84 84) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2652,(R (R (R Z6036 u18 18) u70 70) u82 82),Z2652,Z2652⟩,⟨Z3436,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,Z7663,(R u1 Z40 1)⟩,⟨Z961,(R (R Z4758 u36 36) u100 100),Z961,Z961⟩,⟨Z2139,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2139,Z2139⟩,⟨Z2978,Z6547,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z328 79),Z3980,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1369,(R (R Z4933 u84 84) u112 112),Z1369,Z1369⟩,⟨Z2312,(R (R (R Z5713 u36 36) u100 100) u112 112),Z2312,Z2312⟩,⟨Z3121,Z6824,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4330 u36 36) u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5106 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2479 u40 40),Z5802,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3266 63),(R (R Z7045 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z4562 u36 36) u100 100) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1912,(R (R Z5243 u84 84) u112 112),Z1912,Z1912⟩,⟨(R (R Z2699 u84 84) u100 100),Z6120,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3517,(R (R Z7222 u18 18) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z7747,(R u65 Z117 65)⟩,⟨Z1049,(R Z4820 u90 90),Z1049,Z1049⟩,⟨Z2155,(R Z5554 u90 90),Z2155,Z2155⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6622 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u104 Z386 104),Z4072,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1396,(R Z4995 u106 106),Z1396,Z1396⟩,⟨Z2343,(R (R Z5734 u106 106) u112 112),Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R (R (R Z6901 u18 18) u70 70) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z588,(R Z4390 u90 90),Z588,Z588⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5147,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2536 113),(R Z5842 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,Z7117,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z735 15),Z4597,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1943,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1943,Z1943⟩,⟨(R Z2778 u22 22),(R (R Z6170 u18 18) u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3572,(R (R Z7252 u18 18) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3817,Z7804,(R Z166 u36 36)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4859 u36 36) u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2223,(R Z5601 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3063 127),(R Z6695 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,(R (R Z5018 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2360,(R (R Z5760 u36 36) u100 100),Z2360,Z2360⟩,⟨(R u94 Z3213 94),(R Z6972 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z608,Z4436,Z608,Z608⟩,⟨Z1737,Z5166,Z1737,Z1737⟩,⟨(R u49 Z2595 49),Z5872,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3373,Z7166,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4658 u106 106) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2010 104),(R (R Z5293 u84 84) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2852 127),(R (R Z6210 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3618,(R (R Z7271 u18 18) u82 82),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,Z7357,(R u65 Z26 65)⟩,⟨(R Z810 u112 112),Z4724,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2105,Z5463,Z2105,Z2105⟩,⟨(R u113 Z2943 113),Z6428,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3868,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1298,(R Z4914 u106 106),Z1298,Z1298⟩,⟨(R Z2264 u36 36),(R (R (R Z5668 u36 36) u100 100) u112 112),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3109,(R (R Z6754 u18 18) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R Z506 u90 90),(R Z4210 u84 84),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1499 u85 85),(R (R (R Z5063 u36 36) u84 84) u100 100),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7030 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4526 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1873,(R (R Z5224 u84 84) u90 90),Z1873,Z1873⟩,⟨Z2660,(R Z6072 u70 70),Z2660,Z2660⟩,⟨Z3456,(R (R (R Z7192 u18 18) u82 82) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R Z7676 u118 118),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R (R Z4770 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2143,(R (R Z5535 u90 90) u106 106),Z2143,Z2143⟩,⟨Z2984,Z6556,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z340 79),Z3998,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,(R (R Z4956 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2319,(R Z5718 u106 106),Z2319,Z2319⟩,⟨(R u63 Z3125 63),(R Z6846 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4344 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5114 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),Z5810,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R (R Z7050 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4572 u36 36) u100 100),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1920,(R (R Z5251 u84 84) u106 106),Z1920,Z1920⟩,⟨(R u49 Z2707 49),Z6136,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,(R (R Z7226 u18 18) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7758,(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),Z4838,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2161,(R (R Z5567 u90 90) u106 106),Z2161,Z2161⟩,⟨(R u63 Z3024 63),Z6655,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4086,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1400,Z5006,Z1400,Z1400⟩,⟨Z2348,(R Z5743 u112 112),Z2348,Z2348⟩,⟨Z3175,(R (R (R Z6907 u18 18) u70 70) u82 82),Z3175,Z3175⟩⟩,⟨⟨Z593,(R Z4398 u90 90),Z593,Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5151 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,(R (R Z5848 u106 106) u112 112),Z2541,Z2541⟩,⟨Z3324,Z7133,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),Z4612,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1952 104),(R (R (R (R Z5273 u36 36) u84 84) u100 100) u112 112),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u63 Z2814 63),(R (R Z6182 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3578,(R (R Z7256 u18 18) u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3828,Z7811,(R (R Z190 u84 84) u100 100)⟩,⟨Z1236,(R (R Z4866 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2236,(R (R (R Z5613 u36 36) u100 100) u112 112),Z2236,Z2236⟩,⟨Z3085,(R (R (R Z6714 u18 18) u70 70) u82 82),Z3085,Z3085⟩⟩,⟨⟨Z462,(R (R Z4152 u36 36) u100 100),Z462,Z462⟩,⟨Z1427,Z5023,Z1427,Z1427⟩,⟨Z2364,(R (R Z5767 u36 36) u100 100),Z2364,Z2364⟩,⟨(R u94 Z3222 94),(R Z6979 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z612,(R Z4454 u112 112),Z612,Z612⟩,⟨(R Z1761 u100 100),(R (R Z5174 u106 106) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2610 49),(R Z5954 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3380,Z7171,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z759 15),(R Z4668 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2060 104),(R (R Z5299 u84 84) u112 112),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z2870,(R (R Z6215 u18 18) u82 82),Z2870,Z2870⟩,⟨Z3633,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R (R Z7286 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z764 15),Z4684,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R Z5309 u84 84) u112 112),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6222 u18 18) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3842,Z7836,(R u1 Z201 1)⟩,⟨Z1259,(R Z4879 u112 112),Z1259,Z1259⟩,⟨Z2242,(R Z5621 u112 112),Z2242,Z2242⟩,⟨Z3094,(R Z6728 u70 70),Z3094,Z3094⟩⟩,⟨⟨Z472,Z4168,Z472,Z472⟩,⟨(R Z1443 u90 90),(R Z5037 u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2373,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2373,Z2373⟩,⟨(R u63 Z3235 63),(R Z6998 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z617,Z4470,Z617,Z617⟩,⟨(R Z1787 u36 36),(R Z5179 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2632 113),Z5990,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,(R (R Z7178 u18 18) u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3697,Z7644,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4741 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2130 u106 106),(R Z5477 u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),Z6464,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3878,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1313 u18 18) u30 30),(R Z4924 u84 84),(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5692 u106 106),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3114,(R (R Z6760 u18 18) u82 82),Z3114,Z3114⟩⟩,⟨⟨Z512,(R Z4236 u84 84),Z512,Z512⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5069 u84 84) u112 112),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5788 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4549,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1899,(R (R Z5230 u84 84) u90 90),Z1899,Z1899⟩,⟨Z2678,(R (R Z6094 u70 70) u118 118),Z2678,Z2678⟩,⟨Z3467,(R (R (R (R Z7200 u18 18) u82 82) u85 85) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,Z7682,(R u1 Z92 1)⟩,⟨Z990,(R (R Z4777 u84 84) u106 106),Z990,Z990⟩,⟨Z2148,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2148,Z2148⟩,⟨Z2991,Z6600,Z2991,Z2991⟩⟩,⟨⟨Z349,Z4028,Z349,Z349⟩,⟨Z1388,(R (R Z4972 u90 90) u106 106),Z1388,Z1388⟩,⟨Z2330,Z5723,Z2330,Z2330⟩,⟨(R u63 Z3137 63),(R (R (R Z6884 u18 18) u70 70) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z574,(R Z4370 u90 90),Z574,Z574⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5131 u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2529 113),(R Z5821 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),Z7063,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4580 u36 36) u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1930,(R (R Z5261 u84 84) u106 106),Z1930,Z1930⟩,⟨(R u113 Z2743 113),Z6151,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3559,(R (R Z7233 u18 18) u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z147,Z3793,Z7763,Z147⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4850,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2210,(R (R Z5577 u90 90) u112 112),Z2210,Z2210⟩,⟨(R u127 Z3049 127),(R Z6668 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4116,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1405,Z5011,Z1405,Z1405⟩,⟨Z2353,Z5751,Z2353,Z2353⟩,⟨(R Z3199 u30 30),(R (R (R Z6913 u18 18) u70 70) u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z601,(R Z4418 u90 90),Z601,Z601⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5156 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2547 49),Z5856,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z7150 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),Z4640,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,(R Z5279 u84 84),Z1989,Z1989⟩,⟨(R u127 Z2837 127),(R (R Z6195 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3595,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R (R (R Z7290 u18 18) u82 82) u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z768 15),(R Z4696 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2083,(R Z5430 u90 90),Z2083,Z2083⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,(R Z7844 u118 118),(R u65 Z238 65)⟩,⟨(R Z1282 u90 90),(R Z4890 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2248,(R Z5649 u112 112),Z2248,Z2248⟩,⟨Z3099,Z6742,Z3099,Z3099⟩⟩,⟨⟨Z481,Z4180,Z481,Z481⟩,⟨Z1447,Z5042,Z1447,Z1447⟩,⟨Z2394,(R (R Z5776 u36 36) u100 100),Z2394,Z2394⟩,⟨(R u63 Z3241 63),(R Z7012 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4513 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,(R (R Z5208 u84 84) u90 90),Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R Z6032 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R (R Z7183 u18 18) u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,(R Z7650 u118 118),(R u1 Z36 1)⟩,⟨Z940,(R Z4751 u84 84),Z940,Z940⟩,⟨Z2135,(R Z5484 u112 112),Z2135,Z2135⟩,⟨Z2965,Z6492,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z314 15),Z3882,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1362,(R Z4928 u84 84),Z1362,Z1362⟩,⟨Z2295,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2295,Z2295⟩,⟨Z3118,Z6812,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z531 15),(R Z4248 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1542 94),(R Z5098 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2476 u40 40),(R Z5797 u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3263 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z682,(R (R Z4554 u36 36) u100 100),Z682,Z682⟩,⟨Z1906,(R Z5236 u84 84),Z1906,Z1906⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6103 u18 18) u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3510,(R (R Z7218 u18 18) u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,Z7743,(R u1 Z104 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4813 u90 90),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2152,(R (R (R Z5549 u36 36) u90 90) u100 100),Z2152,Z2152⟩,⟨(R Z3013 u90 90),Z6612,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4042,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1393,(R (R Z4981 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2340,Z5731,Z2340,Z2340⟩,⟨(R u127 Z3153 127),(R Z6898 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z583,(R (R (R Z4382 u36 36) u90 90) u100 100),Z583,Z583⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5143,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2533 113),(R Z5838 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3316 u112 112),Z7112,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z731 15),Z4592,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1934,(R Z5266 u84 84),Z1934,Z1934⟩,⟨Z2767,(R Z6163 u118 118),Z2767,Z2767⟩,⟨Z3564,(R (R Z7237 u18 18) u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3811,Z7767,(R Z163 u36 36)⟩,⟨(R u88 Z1218 88),(R Z4855 u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2217,Z5589,Z2217,Z2217⟩,⟨(R u127 Z3057 127),(R Z6684 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4136 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R (R Z5015 u36 36) u100 100),Z1409,Z1409⟩,⟨Z2357,(R (R (R Z5757 u36 36) u100 100) u112 112),Z2357,Z2357⟩,⟨(R Z3203 u30 30),(R Z6920 u70 70),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z605,Z4426,Z605,Z605⟩,⟨(R Z1734 u36 36),Z5160,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2575 113),(R Z5865 u112 112),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z7162,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),(R Z4654 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2006 104),(R Z5284 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2847 127),(R (R Z6202 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3615,(R (R Z7268 u18 18) u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,Z7338,(R u65 Z23 65)⟩,⟨(R u79 Z789 79),(R Z4714 u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2095,(R (R Z5454 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u49 Z2921 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z262,Z3861,(R Z7849 u118 118),Z262⟩,⟨Z1287,(R Z4904 u84 84),Z1287,Z1287⟩,⟨Z2255,(R (R Z5663 u36 36) u100 100),Z2255,Z2255⟩,⟨Z3106,(R (R (R Z6749 u18 18) u82 82) u85 85),Z3106,Z3106⟩⟩,⟨⟨Z485,(R (R Z4200 u84 84) u90 90),Z485,Z485⟩,⟨(R u94 Z1480 94),(R Z5051 u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2398 u112 112),(R (R Z5780 u36 36) u100 100),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3250 127),(R Z7027 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4518,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1815 u100 100),(R (R Z5218 u84 84) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2654,(R Z6056 u70 70),Z2654,Z2654⟩,⟨Z3437,(R (R Z7187 u18 18) u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R Z7665 u118 118),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z4761 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2140,(R (R Z5514 u90 90) u106 106),Z2140,Z2140⟩,⟨Z2979,Z6548,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z331 79),(R Z3994 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1370,(R Z4934 u84 84),Z1370,Z1370⟩,⟨Z2313,(R (R Z5714 u36 36) u100 100),Z2313,Z2313⟩,⟨Z3122,Z6825,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4332 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5108 u90 90) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),(R Z5803 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R (R Z7047 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4564 u36 36) u100 100) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1913,(R Z5245 u84 84),Z1913,Z1913⟩,⟨Z2700,Z6124,Z2700,Z2700⟩,⟨Z3522,(R (R Z7223 u18 18) u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7754,(R u65 Z118 65)⟩,⟨Z1129,(R (R Z4822 u90 90) u112 112),Z1129,Z1129⟩,⟨Z2156,(R (R Z5555 u90 90) u112 112),Z2156,Z2156⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6623 u118 118),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4078,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1397,(R (R Z5002 u36 36) u100 100),Z1397,Z1397⟩,⟨Z2344,(R Z5736 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R (R (R (R Z6902 u18 18) u70 70) u82 82) u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z589,(R Z4392 u90 90),Z589,Z589⟩,⟨(R u88 Z1649 88),(R (R Z5148 u36 36) u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2537 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z7129,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),Z4600,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1944,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1944,Z1944⟩,⟨Z2806,(R (R Z6172 u18 18) u82 82),Z2806,Z2806⟩,⟨Z3574,(R (R Z7253 u18 18) u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3823,Z7807,(R Z167 u36 36)⟩,⟨(R u88 Z1228 88),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2224,Z5606,Z2224,Z2224⟩,⟨Z3071,(R Z6696 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),Z4146,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,(R (R Z5019 u36 36) u100 100),Z1413,Z1413⟩,⟨Z2361,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2361,Z2361⟩,⟨Z3215,(R Z6974 u70 70),Z3215,Z3215⟩⟩,⟨⟨Z609,Z4440,Z609,Z609⟩,⟨Z1757,(R Z5168 u112 112),Z1757,Z1757⟩,⟨(R u49 Z2596 49),Z5882,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3375,Z7167,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4660 u106 106) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2013 104),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2855,(R (R Z6211 u18 18) u82 82),Z2855,Z2855⟩,⟨Z3619,(R (R Z7278 u18 18) u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,Z7361,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4732,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2107,(R (R Z5464 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u113 Z2946 113),Z6432,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3873,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1304,Z4915,Z1304,Z1304⟩,⟨(R Z2266 u36 36),(R (R Z5669 u36 36) u100 100),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3110,(R (R Z6755 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4212 u84 84),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5064 u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5784 u36 36) u100 100) u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7031 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4530,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1885,(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),Z1885,Z1885⟩,⟨Z2665,(R Z6080 u70 70),Z2665,Z2665⟩,⟨Z3458,(R (R (R Z7193 u18 18) u82 82) u85 85),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,Z7677,(R u65 Z70 65)⟩,⟨Z969,(R Z4771 u84 84),Z969,Z969⟩,⟨Z2144,(R (R Z5538 u90 90) u112 112),Z2144,Z2144⟩,⟨Z2986,(R Z6563 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z341 79),Z4006,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,Z4960,Z1381,Z1381⟩,⟨Z2326,Z5719,Z2326,Z2326⟩,⟨(R u63 Z3126 63),Z6847,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4348,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5117 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),(R Z5811 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z709 94),(R (R (R Z4573 u36 36) u100 100) u112 112),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1922,(R (R Z5254 u84 84) u112 112),Z1922,Z1922⟩,⟨(R u49 Z2712 49),Z6139,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3540,(R (R Z7228 u18 18) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,Z7759,(R u65 Z129 65)⟩,⟨(R u88 Z1162 88),(R (R Z4839 u36 36) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2162,(R (R (R Z5568 u90 90) u106 106) u112 112),Z2162,Z2162⟩,⟨(R u63 Z3025 63),Z6656,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,⟨Z1401,Z5007,Z1401,Z1401⟩,⟨Z2349,Z5744,Z2349,Z2349⟩,⟨Z3177,(R (R (R Z6908 u18 18) u70 70) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z594,(R Z4400 u90 90),Z594,Z594⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5152 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),(R (R Z5849 u106 106) u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z7134,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),(R Z4624 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1955,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1955,Z1955⟩,⟨(R u63 Z2815 63),(R (R Z6184 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3579,(R (R Z7257 u18 18) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3829,(R Z7813 u118 118),(R (R Z192 u84 84) u100 100)⟩,⟨Z1241,(R (R Z4867 u36 36) u100 100),Z1241,Z1241⟩,⟨Z2237,(R (R Z5614 u36 36) u100 100),Z2237,Z2237⟩,⟨Z3086,(R Z6715 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z465,Z4156,Z465,Z465⟩,⟨Z1430,(R Z5025 u112 112),Z1430,Z1430⟩,⟨Z2365,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2365,Z2365⟩,⟨(R Z3224 u118 118),(R (R Z6980 u70 70) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z613,(R Z4456 u112 112),Z613,Z613⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5175 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2621 113),Z5960,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,(R Z7172 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z760 15),(R Z4672 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2066 104),(R Z5301 u84 84),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2881 u24 24),(R (R Z6216 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3635,(R (R Z7282 u18 18) u82 82),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31360 ok31360)
