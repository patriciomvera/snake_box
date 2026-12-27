import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s21771 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008913529384468508) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 16912449576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16711868569) (lf 14966161450) (lf 16711868569) (lf 16711868569)) (node (lf 141304224719069) (lf 120953259130916) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 42332338626565) (lf 14631067738) (lf 42332338626565) (lf 42332338626565)) (node (lf 31339772796951) (lf 9150503900445091135552) (lf 31339772796951) (lf 31339772796951)) (node (lf 1585337444088922144) (lf 122609103372362) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3178765) (lf 1098989367538040900) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 8264843990133075312664) (lf 85771907383428) (lf 85771907383428)) (node (lf 1532061) (lf 122605478772744) (lf 1532061) (lf 1532061)) (node (lf 7449960523) (lf 101162049536008) (lf 7449960523) (lf 7449960523)) (lf 3522881)) (node (node (lf 270351) (lf 7600923335263932383260) (lf 270351) (lf 270351)) (node (lf 51132458688525) (lf 860278798225293332) (lf 51132458688525) (lf 51132458688525)) (node (lf 13724918087124272316468) (lf 828743699055018004) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3457393))) (node (node (node (lf 1335443) (lf 138546787147816) (lf 1335443) (lf 1335443)) (node (lf 10994736881380117200906) (lf 131953073193006) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003542139083) (lf 1098976173398679602) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 9002839861568947552294) (lf 2105583) (lf 2105583))) (node (node (lf 13892722831) (lf 1008926169741606979) (lf 13892722831) (lf 13892722831)) (node (lf 135801968320663) (lf 7896134317226884448332) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 7248609375) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 1253401) (lf 1116976278525083672) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 111063492804616) (lf 1564847) (lf 1564847)) (node (lf 7449960527) (lf 81366276538380) (lf 7449960527) (lf 7449960527)) (lf 3244363)) (node (node (lf 1826971) (lf 8265105201110486532124) (lf 1826971) (lf 1826971)) (node (lf 16040714443) (lf 105014500835364) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 6789203541226405904404) (lf 7986667575) (lf 7986667575)) (lf 3219847))) (node (node (node (lf 1006706695) (lf 13087719478) (lf 1006706695) (lf 1006706695)) (node (lf 1974465) (lf 1135019264605519924) (lf 1974465) (lf 1974465)) (node (lf 51133398229021) (lf 122609103093828) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034801) (lf 828760192534904882) (lf 8658034801) (lf 8658034801))) (node (node (lf 1204243) (lf 85771570872336) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 8043744299713359953998) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047258181) (lf 81366276538376) (lf 7047258181) (lf 7047258181)) (lf 3162407)) (node (node (lf 3959660571) (lf 8043699234030272217112) (lf 3959660571) (lf 3959660571)) (node (lf 1728707) (lf 12818087948) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323242088) (lf 7248052236) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3440987)) (node (node (lf 6510092321) (lf 864791188308672552) (lf 6510092321) (lf 6510092321)) (node (lf 1974417) (lf 122610311200804) (lf 1974417) (lf 1974417)) (node (lf 136905775554745) (lf 1098959680724336660) (lf 136905775554745) (lf 136905775554745)) (lf 837759150552727568))) (node (node (node (lf 9739988966106397196292) (lf 1008911880586788928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1089973376418857106) (lf 117659958689846) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9298167940976811278492) (lf 115455096930374) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3195139) (lf 909828284765208632) (lf 3195139) (lf 3195139))) (node (node (lf 14161436819) (lf 7600923328666862616592) (lf 14161436819) (lf 14161436819)) (node (lf 1116998273120780440) (lf 8265123247394833252438) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 135255904018598) (lf 134148203511816) (lf 135255904018598) (lf 135255904018598)) (lf 3506485)) (node (node (lf 15944730714125) (lf 864776894657396764) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385855918146) (lf 115455096930316) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577896691) (lf 111055641018380) (lf 16577896691) (lf 16577896691)) (lf 3195235)) (node (node (lf 55528894308389) (lf 1135012667535654952) (lf 55528894308389) (lf 55528894308389)) (node (lf 8929206034056095482002) (lf 945860936248999974) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 97861232902180) (lf 16980599003) (lf 16980599003)) (lf 864780748853870616)))) (node (node (node (node (lf 286739) (lf 4496719912) (lf 286739) (lf 286739)) (node (lf 57727112241189) (lf 1135030259721961512) (lf 57727112241189) (lf 57727112241189)) (node (lf 2039961) (lf 105015306387506) (lf 2039961) (lf 2039961)) (node (lf 1153060609606975708) (lf 134148204068900) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9887797112474236461066) (lf 15033172035) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 93696104730989123407855654) (lf 9298086860234290741312) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2105569) (lf 115455701016658) (lf 2105569) (lf 2105569)) (node (lf 3375377) (lf 134148204068932) (lf 3375377) (lf 3375377))) (node (node (lf 1677910023) (lf 864774695634141208) (lf 1677910023) (lf 1677910023)) (node (lf 2072769) (lf 122606686879752) (lf 2072769) (lf 2072769)) (node (lf 16846250187) (lf 120952453627912) (lf 16846250187) (lf 16846250187)) (lf 3227973)) (node (node (lf 778267) (lf 8855301932278463594524) (lf 778267) (lf 778267)) (node (lf 59928551661581) (lf 105013293121556) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135043461982863588) (lf 81371108507668) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3539315))) (node (node (node (lf 872488965) (lf 963877534318641198) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852366) (lf 864791188308672564) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003407855771) (lf 122607895101496) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 9002920926362240368678) (lf 2056431) (lf 2056431))) (node (node (lf 7600842263877932630150) (lf 1117015863829921888) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 123158993305676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925351) (lf 134148204101727) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 84626873552489231146975240) (lf 9150404799263056248856) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705568800) (lf 120959097602056) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194343) (lf 81368424022028) (lf 16175194343) (lf 16175194343)) (lf 3391821)) (node (node (lf 1564815) (lf 927837185984806952) (lf 1564815) (lf 1564815)) (node (lf 1695949) (lf 105015306240036) (lf 1695949) (lf 1695949)) (node (lf 16712130743) (lf 801722104780570644) (lf 16712130743) (lf 16712130743)) (lf 3506557))) (node (node (node (lf 2617368583) (lf 12483584058) (lf 2617368583) (lf 2617368583)) (node (lf 32439284441139) (lf 14630469684) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057693) (lf 122610311200836) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969217) (lf 97861233049650) (lf 8657969217) (lf 8657969217))) (node (node (lf 5570207763) (lf 819734300642836496) (lf 5570207763) (lf 5570207763)) (node (lf 31339638497305) (lf 119861129461846) (lf 31339638497305) (lf 31339638497305)) (node (lf 7315693605) (lf 81368424022024) (lf 7315693605) (lf 7315693605)) (lf 3424553)) (node (node (lf 3959644171) (lf 119856968712216) (lf 3959644171) (lf 3959644171)) (node (lf 1459221259480481796) (lf 122606686879756) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1657395039200706664) (lf 91266444738572) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3178845)) (node (node (lf 15100813469) (lf 1135007169977434152) (lf 15100813469) (lf 15100813469)) (node (lf 63227757748243) (lf 14966161444) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712114361) (lf 828753594659684388) (lf 16712114361) (lf 16712114361)) (lf 918823943845543952))) (node (node (node (lf 1138699) (lf 927853684363739212) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 7527136375461634375738) (lf 64325255864371) (lf 64325255864371)) (node (lf 778331) (lf 6980100166) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 1098979471933341752) (lf 3285391) (lf 3285391))) (node (node (lf 29139004465171) (lf 9298023783451228373008) (lf 29139004465171) (lf 29139004465171)) (node (lf 1531963) (lf 122605479125012) (lf 1531963) (lf 1531963)) (node (lf 66528037642341) (lf 990883183660941320) (lf 66528037642341) (lf 66528037642341)) (lf 3522871)) (node (node (lf 51129237020685) (lf 1008892084880736284) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410416455883) (lf 122610311200780) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880275) (lf 134148203773964) (lf 16577880275) (lf 16577880275)) (lf 3211625)) (node (node (lf 1368103) (lf 981896874993221672) (lf 1368103) (lf 1368103)) (node (lf 12618104422856248672326) (lf 122606687420454) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846119099) (lf 101159633616932) (lf 16846119099) (lf 16846119099)) (lf 85764591607836)))) (node (node (node (node (lf 1138821) (lf 1335336) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 105564793733166) (lf 31338833158153) (lf 31338833158153)) (node (lf 67626206978123) (lf 122607492448306) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007727) (lf 1098969576328478758) (lf 1007727) (lf 1007727))) (node (node (lf 1140973575) (lf 16107044931) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957911) (lf 136352327729216) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 1099000918718709842) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 111057923014730) (lf 3522833) (lf 3522833))) (node (node (lf 5838921751) (lf 1134990677302902808) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 122607492284424) (lf 1564735) (lf 1564735)) (node (lf 13429788193594314408036) (lf 7248330760) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162439)) (node (node (lf 1319067) (lf 113260167282716) (lf 1319067) (lf 1319067)) (node (lf 14832738507) (lf 909808494965243924) (lf 14832738507) (lf 14832738507)) (node (lf 138554908754148) (lf 747678906567671828) (lf 138554908754148) (lf 138554908754148)) (lf 3342709))) (node (node (node (lf 1409392645) (lf 105564055535668) (lf 1409392645) (lf 1409392645)) (node (lf 16040452239) (lf 918839882200645684) (lf 16040452239) (lf 16040452239)) (node (lf 9224371956933029675162) (lf 122607895380024) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 91266713714726) (lf 2023615) (lf 2023615))) (node (node (lf 10035172900632860393480) (lf 1135039058432458864) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772813353) (lf 8265105227498765598796) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990891) (lf 91262015340552) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 10268893333) (lf 7600923333064909127704) (lf 10268893333) (lf 10268893333)) (node (lf 1581217) (lf 12818677768) (lf 1581217) (lf 1581217)) (node (lf 16040943791) (lf 1098959680723648524) (lf 16040943791) (lf 16040943791)) (lf 3539279)) (node (node (lf 2214830097) (lf 105557411659816) (lf 2214830097) (lf 2214830097)) (node (lf 1843407) (lf 12818350116) (lf 1843407) (lf 1843407)) (node (lf 2039929) (lf 909808493555908628) (lf 2039929) (lf 2039929)) (lf 3441023))) (node (node (node (lf 11208417415) (lf 927847081589604387) (lf 11208417415) (lf 11208417415)) (node (lf 32439284424723) (lf 16912449588) (lf 32439284424723) (lf 32439284424723)) (node (lf 139103322218715) (lf 12818677828) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050849) (lf 97863514751026) (lf 17249050849) (lf 17249050849))) (node (node (lf 10134659219) (lf 9664004112) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 131956025983066) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892455) (lf 91262015537160) (lf 1892455) (lf 1892455)) (lf 3326251)) (node (node (lf 14698127515) (lf 8855419023669752184856) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504854511682) (lf 101161445556236) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852679251) (lf 97863783038988) (lf 7852679251) (lf 7852679251)) (lf 3375457)) (node (node (lf 1335331) (lf 12482723880) (lf 1335331) (lf 1335331)) (node (lf 12470512451469747699730) (lf 122606686912550) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615731) (lf 91266713174052) (lf 8389615731) (lf 8389615731)) (lf 963877532305375248))) (node (node (node (lf 2885804043) (lf 13825761358) (lf 2885804043) (lf 2885804043)) (node (lf 31339638464533) (lf 123157785346106) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827035) (lf 134148203995206) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 990893080339775544) (lf 3350935) (lf 3350935))) (node (node (lf 10182728842672787832836) (lf 8265069165716397735952) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11585104751532957843482) (lf 12818571332) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13282160193960349040680) (lf 101158828195848) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506491)) (node (node (lf 10478164982626875768844) (lf 864776894657495068) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8634004080183119200394) (lf 12818677772) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16309182643) (lf 1098989367538040844) (lf 16309182643) (lf 16309182643)) (lf 3195245)) (node (node (lf 30239724199943) (lf 13825065000) (lf 30239724199943) (lf 30239724199943)) (node (lf 16577650899) (lf 1099000915765919782) (lf 16577650899) (lf 16577650899)) (node (lf 68727329366109) (lf 1098979471933243428) (lf 68727329366109) (lf 68727329366109)) (lf 89620667072540)))) (node (node (node (node (lf 1204359) (lf 123151745310760) (lf 1204359) (lf 1204359)) (node (lf 10920724715757726105608) (lf 113261375242286) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 104576584825608357357961242) (lf 105015306715186) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 909407) (lf 9002812839971183280166) (lf 909407) (lf 909407))) (node (node (lf 5301723143) (lf 16913031292) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669463) (lf 8855446067257749012544) (lf 135802102669463) (lf 135802102669463)) (node (lf 942187) (lf 120953527591004) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 134148204101736) (lf 3326229) (lf 3326229))) (node (node (lf 14429659287) (lf 918817891967991832) (lf 14429659287) (lf 14429659287)) (node (lf 516143) (lf 6375899144) (lf 516143) (lf 516143)) (node (lf 7584211051) (lf 1098999263142838280) (lf 7584211051) (lf 7584211051)) (lf 3293511)) (node (node (lf 1826977) (lf 119857237147676) (lf 1826977) (lf 1826977)) (node (lf 43435743043599) (lf 122605479460884) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147479) (lf 801722100888190996) (lf 8121147479) (lf 8121147479)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 117658683621428) (lf 4630683653) (lf 4630683653)) (node (lf 1433745) (lf 1135012667535654964) (lf 1433745) (lf 1433745)) (node (lf 53332555817037) (lf 1099000916973879352) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067577) (lf 1098976173398310954) (lf 8658067577) (lf 8658067577))) (node (node (lf 1224996691971784712) (lf 8043465042451602014224) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953558553) (lf 9298167931624653324364) (lf 35737953558553) (lf 35737953558553)) (node (lf 1597603) (lf 120952453169160) (lf 1597603) (lf 1597603)) (lf 3227941)) (node (node (lf 12416458905) (lf 8855301930079440338968) (lf 12416458905) (lf 12416458905)) (node (lf 581699) (lf 134155384815624) (lf 581699) (lf 581699)) (node (lf 8855513644349823500462) (lf 4563697676) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3424599)) (node (node (lf 4362346521) (lf 119852807651368) (lf 4362346521) (lf 4362346521)) (node (lf 1974477) (lf 14965850148) (lf 1974477) (lf 1974477)) (node (lf 113643749955258445950943288) (lf 1098959680724041748) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 10939293748))) (node (node (node (lf 22541666164743) (lf 12886237248) (lf 22541666164743) (lf 22541666164743)) (node (lf 92487031319405306755432466) (lf 7527109351664846848054) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103053766813) (lf 134148203995204) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018049) (lf 990889781804892210) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013723795) (lf 9664102416) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 136354475212896) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047274535) (lf 4563697672) (lf 7047274535) (lf 7047274535)) (lf 3522863)) (node (node (lf 14698111115) (lf 783712100156768284) (lf 14698111115) (lf 14698111115)) (node (lf 1663051) (lf 14965833740) (lf 1663051) (lf 1663051)) (node (lf 8255332435) (lf 990893079265738764) (lf 8255332435) (lf 8255332435)) (lf 3490145)) (node (node (lf 417827) (lf 12885426216) (lf 417827) (lf 417827)) (node (lf 1089990970954113218) (lf 1004403883113906214) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255266907) (lf 6979665956) (lf 8255266907) (lf 8255266907)) (lf 1116982327450206224))) (node (node (node (lf 13624369291) (lf 1080977171206242382) (lf 13624369291) (lf 13624369291)) (node (lf 11363446580124630417428) (lf 112163071557696) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1585337444088922204) (lf 1004423676739420234) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3211529) (lf 1098979471933669432) (lf 3211529) (lf 3211529))) (node (node (lf 86321931657349) (lf 8265123208911926280208) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001260109979) (lf 14966128703) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925227) (lf 97861098684424) (lf 1925227) (lf 1925227)) (lf 3408193)) (node (node (lf 10805813397) (lf 1008892084880834588) (lf 10805813397) (lf 10805813397)) (node (lf 51132458688581) (lf 134148203995148) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727597867061) (lf 134148204101644) (lf 68727597867061) (lf 68727597867061)) (lf 3285391)) (node (node (lf 100617059360903) (lf 14630469672) (lf 100617059360903) (lf 100617059360903)) (node (lf 1843415) (lf 12818366506) (lf 1843415) (lf 1843415)) (node (lf 14020102025499227553884) (lf 7248314404) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 10940022812))))) (node (node (node (node (node (lf 90119) (lf 1080953531236483100) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 1008923970718318632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2040033) (lf 134155384815658) (lf 2040033) (lf 2040033)) (node (lf 17249050869) (lf 120953527566372) (lf 17249050869) (lf 17249050869))) (node (node (lf 42333143965709) (lf 14631329882) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424767508531) (lf 9298077853035035983936) (lf 65424767508531) (lf 65424767508531)) (node (lf 1843421) (lf 1099000918181838922) (lf 1843421) (lf 1843421)) (node (lf 3244301) (lf 120953259130948) (lf 3244301) (lf 3244301))) (node (node (lf 85772108734596) (lf 83566373699608) (lf 85772108734596) (lf 85772108734596)) (node (lf 2072763) (lf 12818087944) (lf 2072763) (lf 2072763)) (node (lf 8255266891) (lf 101162317971464) (lf 8255266891) (lf 8255266891)) (lf 3547567)) (node (node (lf 778273) (lf 105563585773596) (lf 778273) (lf 778273)) (node (lf 59928551710733) (lf 1004393986301149204) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724936101522781798452) (lf 81368424153108) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3482023))) (node (node (node (lf 1597587) (lf 878301994572759086) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 136351119769646) (lf 1433647) (lf 1433647)) (node (lf 121510733373595) (lf 1099000916571226162) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 91266444984358) (lf 2105567) (lf 2105567))) (node (node (lf 11745222795) (lf 1080983768276009050) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 8265069198701746569292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 14966161512) (lf 1990885) (lf 1990885)) (lf 3473693)) (node (node (lf 13745439023113) (lf 1134990677303001112) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 122609103093768) (lf 1581121) (lf 1581121)) (node (lf 7449927727) (lf 747678904554258444) (lf 7449927727) (lf 7449927727)) (lf 3260747)) (node (node (lf 1237135) (lf 8265123215508996046876) (lf 1237135) (lf 1237135)) (node (lf 13893197967) (lf 122606686879780) (lf 13893197967) (lf 13893197967)) (node (lf 16712130803) (lf 801722102096216084) (lf 16712130803) (lf 16712130803)) (lf 3391869))) (node (node (node (lf 1543577607) (lf 1008906383028650038) (lf 1543577607) (lf 1543577607)) (node (lf 1974417) (lf 13825065012) (lf 1974417) (lf 1974417)) (node (lf 68725718605853) (lf 115461539381316) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034785) (lf 828760192669122610) (lf 8658034785) (lf 8658034785))) (node (node (lf 1543675923) (lf 8264843985735028801552) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542185) (lf 8265105228598277226574) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047258149) (lf 747678904554258440) (lf 7047258149) (lf 7047258149)) (lf 3211559)) (node (node (lf 6107144219) (lf 8265060162915189489688) (lf 6107144219) (lf 6107144219)) (node (lf 1459221259950268482) (lf 6375637004) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1657386792662171752) (lf 134148203511820) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3473755)) (node (node (lf 10805813401) (lf 12214255656) (lf 10805813401) (lf 10805813401)) (node (lf 1080987069697327248) (lf 12818645028) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16712130745) (lf 1098959680724369428) (lf 16712130745) (lf 16712130745)) (lf 864770297587589136))) (node (node (node (lf 9740061023700435124228) (lf 1080969474624847936) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8929061901273685835922) (lf 123157516910646) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1135030266232406172) (lf 122609640030278) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3219847) (lf 990893079265837112) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (node (lf 136351858475160) (lf 8855446081551400173658) (lf 136351858475160) (lf 136351858475160)) (node (lf 66528037642343) (lf 91262283989000) (lf 66528037642343) (lf 66528037642343)) (lf 3359031)) (node (node (lf 51129237069845) (lf 918820090991149084) (lf 51129237069845) (lf 51129237069845)) (node (lf 99739700883462732043010058) (lf 122609640030220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846332147) (lf 120952453627916) (lf 16846332147) (lf 16846332147)) (lf 3309923)) (node (node (lf 10773348921001831055364) (lf 927853678659469352) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1761367) (lf 1004418176765280294) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 97863514603556) (lf 16980598971) (lf 16980598971)) (lf 13087473688)))) (node (node (node (node (lf 548883) (lf 107215269134376) (lf 548883) (lf 548883)) (node (lf 31338833174537) (lf 1135043453861691432) (lf 31338833174537) (lf 31338833174537)) (node (lf 136354475983000) (lf 97862910771250) (lf 136354475983000) (lf 136354475983000)) (node (lf 1056891) (lf 134148204101668) (lf 1056891) (lf 1056891))) (node (node (lf 9887797112474035109892) (lf 15033983072) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93696104730989123407855638) (lf 119859653066816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843361) (lf 122609640210514) (lf 1843361) (lf 1843361)) (node (lf 3440913) (lf 134148204101700) (lf 3440913) (lf 3440913))) (node (node (lf 3691192343) (lf 918817891967893528) (lf 3691192343) (lf 3691192343)) (node (lf 16980123805) (lf 12818137096) (lf 16980123805) (lf 16980123805)) (node (lf 68727060930667) (lf 6979878920) (lf 68727060930667) (lf 68727060930667)) (lf 3260741)) (node (node (lf 188431) (lf 9298023790048298139676) (lf 188431) (lf 188431)) (node (lf 59929625468941) (lf 122605479165972) (lf 59929625468941) (lf 59929625468941)) (node (lf 1135043461982863588) (lf 1098959680723779604) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3178869))) (node (node (node (lf 1409359877) (lf 1080971124630487086) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 12214255668) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003407790235) (lf 1004413779926663224) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056415) (lf 9002956955159259398182) (lf 2056415) (lf 2056415))) (node (node (lf 1187857) (lf 1117015865977405536) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 131955086458956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 134155384815724) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 10330320810210796666888) (lf 7084387477402337886232) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1441222253865320480) (lf 122610311200776) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16175194319) (lf 909808493555515404) (lf 16175194319) (lf 16175194319)) (lf 3359055)) (node (node (lf 8191210140627507527822) (lf 11677319208) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15101190349) (lf 122607492284452) (lf 15101190349) (lf 15101190349)) (node (lf 16577880247) (lf 828743699860488212) (lf 16577880247) (lf 16577880247)) (lf 3539325))) (node (node (node (lf 4764917767) (lf 13087752250) (lf 4764917767) (lf 4764917767)) (node (lf 63225610018867) (lf 15033172020) (lf 63225610018867) (lf 63225610018867)) (node (lf 68725718491165) (lf 12818645060) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657838145) (lf 909824986230325298) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570224147) (lf 837748699420753936) (lf 5570224147) (lf 5570224147)) (node (lf 66524279119913) (lf 123159664394326) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852564549) (lf 81370839941128) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 6107389979) (lf 123155503644696) (lf 6107389979) (lf 6107389979)) (node (lf 11953940561512599404548) (lf 97862910623756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1974511) (lf 1098969576328445964) (lf 1974511) (lf 1974511)) (lf 3277149)) (node (node (lf 10805780625) (lf 864793387331960872) (lf 10805780625) (lf 10805780625)) (node (lf 63228026183699) (lf 134148203995172) (lf 63228026183699) (lf 63228026183699)) (node (lf 17249018041) (lf 91264028819492) (lf 17249018041) (lf 17249018041)) (lf 927831143100301328))) (node (node (node (lf 1812045835) (lf 13690830883) (lf 1812045835) (lf 1812045835)) (node (lf 29140480991253) (lf 105565599039546) (lf 29140480991253) (lf 29140480991253)) (node (lf 778327) (lf 12818677830) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 101162318086200) (lf 3293443) (lf 3293443))) (node (node (lf 29139004497941) (lf 112159850332176) (lf 29139004497941) (lf 29139004497941)) (node (lf 11584834533905444192282) (lf 14965792804) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 62129454227497) (lf 91266444738568) (lf 62129454227497) (lf 62129454227497)) (lf 3359035)) (node (node (lf 10477894764999764770828) (lf 1134992876326158364) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 129207314784459) (lf 12818645004) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577880243) (lf 990902974870536204) (lf 16577880243) (lf 16577880243)) (lf 3309929)) (node (node (lf 30239724216359) (lf 1008918473160097832) (lf 30239724216359) (lf 30239724216359)) (node (lf 12617996332616565440534) (lf 105014501408806) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2072701) (lf 990893079265738788) (lf 2072701) (lf 2072701)) (lf 85766403588124)))) (node (node (node (node (lf 1204357) (lf 1597480) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 9298023799943902789678) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033349713947) (lf 1004418177570586674) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007711) (lf 801731997700866086) (lf 1007711) (lf 1007711))) (node (node (lf 3154255887) (lf 16107724912) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669491) (lf 138551351017536) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 120953259155548) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 1098989367538319434) (lf 3178773) (lf 3178773))) (node (node (lf 10268893331) (lf 95667712540696) (lf 10268893331) (lf 10268893331)) (node (lf 532543) (lf 105015708942344) (lf 532543) (lf 532543)) (node (lf 13429734148749317144652) (lf 111057922768904) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3211591)) (node (node (lf 1319063) (lf 7896134290838605381660) (lf 1319063) (lf 1319063)) (node (lf 14765629642) (lf 1004413777510744084) (lf 14765629642) (lf 14765629642)) (node (lf 138555110105316) (lf 747678908983590932) (lf 138555110105316) (lf 138555110105316)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 112161125400628) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 12885426228) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029609626) (lf 105015709368376) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 1098969576328986662) (lf 1958111) (lf 1958111))) (node (node (lf 10035172900632860393480) (lf 5756068777307456864272) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772813337) (lf 8265123241897275113548) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925283) (lf 101158827950088) (lf 1925283) (lf 1925283)) (lf 3522847)) (node (node (lf 12416393367) (lf 105563317338136) (lf 12416393367) (lf 12416393367)) (node (lf 2105537) (lf 7248535560) (lf 2105537) (lf 2105537)) (node (lf 16040911055) (lf 91262015537164) (lf 16040911055) (lf 16040911055)) (lf 3162451)) (node (node (lf 4362346525) (lf 112155286732840) (lf 4362346525) (lf 4362346525)) (node (lf 1974479) (lf 6375899172) (lf 1974479) (lf 1974479)) (node (lf 66528440393833) (lf 990873288056537108) (lf 66528440393833) (lf 66528440393833)) (lf 3473791))) (node (node (node (lf 91269532598407) (lf 927847087293972544) (lf 91269532598407) (lf 91269532598407)) (node (lf 63225610002451) (lf 1008926169741606964) (lf 63225610002451) (lf 63225610002451)) (node (lf 123709890977949) (lf 7248535620) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050817) (lf 97863783186482) (lf 17249050817) (lf 17249050817))) (node (node (lf 10403094675) (lf 1008885487810969616) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 136354072559706) (lf 66524816023577) (lf 66524816023577)) (node (lf 7449944167) (lf 2818867208) (lf 7449944167) (lf 7449944167)) (lf 3359023)) (node (node (lf 12550627475) (lf 9150566928849641881624) (lf 12550627475) (lf 12550627475)) (node (lf 12027664488512300269574) (lf 122607894986764) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852679219) (lf 1098976173398310924) (lf 7852679219) (lf 7852679219)) (lf 3408225)) (node (node (lf 303139) (lf 1008908577555300392) (lf 303139) (lf 303139)) (node (lf 12470512453668770955282) (lf 860285396503117862) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615707) (lf 1098969576328445988) (lf 8389615707) (lf 8389615707)) (lf 981874338628845584))) (node (node (node (lf 2885902347) (lf 13826023502) (lf 2885902347) (lf 2885902347)) (node (lf 64325255864357) (lf 131953878499386) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827031) (lf 134155384815686) (lf 1827031) (lf 1827031)) (node (lf 3482023) (lf 9003002001051137835064) (lf 3482023) (lf 3482023))) (node (node (lf 10182836929063844724740) (lf 123154966773776) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824091) (lf 14965850175) (lf 12550824091) (lf 12550824091)) (node (lf 13282196222757368004648) (lf 4563746824) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3522875)) (node (node (lf 10537361557) (lf 918820090991247388) (lf 10537361557) (lf 10537361557)) (node (lf 8634058123378647646346) (lf 7248535564) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007157) (lf 120953259130892) (lf 2007157) (lf 2007157)) (lf 3244397)) (node (node (lf 56628540203047) (lf 1008919572671741992) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430134423) (lf 122607894986794) (lf 14430134423) (lf 14430134423)) (node (lf 114852675792889672658419804) (lf 111055641018404) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 878301993364799516)))) (node (node (node (node (lf 1597575) (lf 123158389325864) (lf 1597575) (lf 1597575)) (node (lf 32438747488267) (lf 8265069182209072152622) (lf 32438747488267) (lf 32438747488267)) (node (lf 104576584825608357357895706) (lf 97863783407666) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 828753595465138214) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301985295) (lf 981902379597906006) (lf 5301985295) (lf 5301985295)) (node (lf 100617327796375) (lf 9150593972437638709312) (lf 100617327796375) (lf 100617327796375)) (node (lf 942115) (lf 122610311331932) (lf 942115) (lf 942115)) (lf 3375385)) (node (node (lf 12282159251) (lf 10200973336) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 14965833736) (lf 1581247) (lf 1581247)) (node (lf 7584211047) (lf 7248609288) (lf 7584211047) (lf 7584211047)) (lf 3342663)) (node (node (lf 1269911) (lf 123155772080156) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339946054) (lf 81371108990996) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8121147447) (lf 828743699055067156) (lf 8121147447) (lf 8121147447)) (lf 3506553))) (node (node (node (lf 4630814725) (lf 131952334995508) (lf 4630814725) (lf 4630814725)) (node (lf 1974447) (lf 13690830900) (lf 1974447) (lf 1974447)) (node (lf 68725987057755) (lf 12818366532) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067569) (lf 101159633616938) (lf 8658067569) (lf 8658067569))) (node (node (lf 1224996691971768328) (lf 8264825971336519286800) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524816023607) (lf 119860592590926) (lf 66524816023607) (lf 66524816023607)) (node (lf 8929278100447367282850) (lf 6979420168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260709)) (node (node (lf 828750302635278484) (lf 9150449835259330035736) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 614467) (lf 105013292728332) (lf 614467) (lf 614467)) (node (lf 1974385) (lf 111055640756236) (lf 1974385) (lf 1974385)) (lf 3490135)) (node (node (lf 6509830169) (lf 123151745187880) (lf 6509830169) (lf 6509830169)) (node (lf 1679505) (lf 111063492804644) (lf 1679505) (lf 1679505)) (node (lf 13872528070710259515448) (lf 1098959680724058132) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 734172510832263184))) (node (node (node (lf 13745036271621) (lf 13087801408) (lf 13745036271621) (lf 13745036271621)) (node (lf 837769598262853778) (lf 105565330604086) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1135030266232520908) (lf 134155384815684) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9482761497348356702400) (lf 1098976173398753330) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14161207443) (lf 100065222246416) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297241) (lf 138553498501216) (lf 136901614297241) (lf 136901614297241)) (node (lf 6912794663) (lf 120952453365768) (lf 6912794663) (lf 6912794663)) (lf 3162419)) (node (node (lf 14698373275) (lf 85765396955164) (lf 14698373275) (lf 14698373275)) (node (lf 50033081294923) (lf 6375915532) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255332403) (lf 101162049536012) (lf 8255332403) (lf 8255332403)) (lf 3514795)) (node (node (lf 1368227) (lf 1008911876090232872) (lf 1368227) (lf 1368227)) (node (lf 981902380672499858) (lf 105014501081126) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255266875) (lf 134148203560996) (lf 8255266875) (lf 8255266875)) (lf 1134996725959720976))) (node (node (node (lf 15944059559947) (lf 1117005968225271886) (lf 15944059559947) (lf 15944059559947)) (node (lf 11363716797751741530148) (lf 8043699256020504772672) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1585320401457348640) (lf 111057654505546) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227913) (lf 990902974870536260) (lf 3227913) (lf 3227913))) (node (node (lf 702645114753925252) (lf 702645107438092312) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1126004372998078618) (lf 12817891336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8255283307) (lf 1098976173398310920) (lf 8255283307) (lf 8255283307)) (lf 3440961)) (node (node (lf 14832378013) (lf 1080949679992504348) (lf 14832378013) (lf 14832378013)) (node (lf 59928551710789) (lf 134155384815628) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727329300533) (lf 747678904554389524) (lf 68727329300533) (lf 68727329300533)) (lf 3375473)) (node (node (lf 819750800901554310) (lf 15033172008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16711950551) (lf 122610311200810) (lf 16711950551) (lf 16711950551)) (node (lf 139105067245789) (lf 134148203773988) (lf 139105067245789) (lf 139105067245789)) (lf 13087506460))))) (node (node (node (node (node (lf 155655) (lf 1080971123422527516) (lf 155655) (lf 155655)) (node (lf 31338833174565) (lf 1080987063388209192) (lf 31338833174565) (lf 31338833174565)) (node (lf 1843353) (lf 1004403883919212594) (lf 1843353) (lf 1843353)) (node (lf 17249050845) (lf 1098999263142838308) (lf 17249050845) (lf 17249050845))) (node (node (lf 81000833945388945089052676) (lf 15033172003) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65424767508503) (lf 113262583201856) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101304993) (lf 990907373118521426) (lf 15101304993) (lf 15101304993)) (node (lf 3293453) (lf 120953527566404) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 819738698689347608) (lf 1237015) (lf 1237015)) (node (lf 16980074653) (lf 14965571592) (lf 16980074653) (lf 16980074653)) (node (lf 7181262891) (lf 1098979471933243400) (lf 7181262891) (lf 7181262891)) (lf 3178821)) (node (node (lf 221207) (lf 8043645193033766928412) (lf 221207) (lf 221207)) (node (lf 59929625468997) (lf 122605478952980) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104933028083) (lf 81368558370836) (lf 139104933028083) (lf 139104933028083)) (lf 3506545))) (node (node (node (lf 7158066364012550996100) (lf 11678277678) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 138550143057966) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003407855819) (lf 105015709040696) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 1098969576328691750) (lf 2105535) (lf 2105535))) (node (node (lf 11745222791) (lf 1080987066810892384) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 117661435084876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 134153237332072) (lf 1876163) (lf 1876163)) (lf 3490077)) (node (node (lf 18143619751945) (lf 7084369463003828371480) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187619047669792) (lf 115461539381256) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7449731119) (lf 801722100888010764) (lf 7449731119) (lf 7449731119)) (lf 3293515)) (node (node (lf 1564823) (lf 864786790262095912) (lf 1564823) (lf 1564823)) (node (lf 16040714383) (lf 12818137124) (lf 16040714383) (lf 16040714383)) (node (lf 16712130791) (lf 801722102230433812) (lf 16712130791) (lf 16712130791)) (lf 3416479))) (node (node (node (lf 2617319431) (lf 1008913531129298998) (lf 2617319431) (lf 2617319431)) (node (lf 131954281660560) (lf 1080977167783411764) (lf 131954281660560) (lf 131954281660560)) (node (lf 68725987057741) (lf 122609640030276) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034753) (lf 828760194950823986) (lf 8658034753) (lf 8658034753))) (node (node (lf 1812111379) (lf 8855139796094808195088) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542169) (lf 8265123242996786741326) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852630117) (lf 801722100888010760) (lf 7852630117) (lf 7852630117)) (lf 3309863)) (node (node (lf 3959644179) (lf 113259898847256) (lf 3959644179) (lf 3959644179)) (node (lf 1459208065340948484) (lf 14965571596) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1657395039200723052) (lf 801731996492808204) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3490139)) (node (node (lf 10805813393) (lf 1008906378532012072) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 14966128676) (lf 1728595) (lf 1728595)) (node (lf 17249018101) (lf 91262283989028) (lf 17249018101) (lf 17249018101)) (lf 864780748316999696))) (node (node (node (lf 9740061028098481635332) (lf 1116998271643877440) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339638579237) (lf 138550679928886) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826911) (lf 120952655151174) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 101162049634360) (lf 3227907) (lf 3227907))) (node (node (lf 15944596496403) (lf 8265006115321614434320) (lf 15944596496403) (lf 15944596496403)) (node (lf 1116998273120780440) (lf 9150593986731289870426) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 62129454243881) (lf 828753594659684360) (lf 62129454243881) (lf 62129454243881)) (lf 3424567)) (node (node (lf 18143888187405) (lf 927827290380107804) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291179273090748661770) (lf 120959097602060) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443662547) (lf 6979878924) (lf 16443662547) (lf 16443662547)) (lf 3342691)) (node (node (lf 88255274414891845003001860) (lf 13690830888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 65426781003847) (lf 1004423674323501094) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315739) (lf 97863783039012) (lf 16846315739) (lf 16846315739)) (lf 1008895936929988632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286634531) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 819750793317351470) (lf 57728185999399) (lf 57728185999399)) (node (lf 1794139) (lf 122607492431922) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 801731996492840998) (lf 1056879) (lf 1056879))) (node (node (lf 9887797112474236461060) (lf 16107044899) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 93696104730989123407757334) (lf 123158187999296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 115455969452114) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 1098999263142838342) (lf 3457297) (lf 3457297))) (node (node (lf 5838675991) (lf 10200875032) (lf 5838675991) (lf 5838675991)) (node (lf 2072733) (lf 14965620744) (lf 2072733) (lf 2072733)) (node (lf 68727060930661) (lf 7248314376) (lf 68727060930661) (lf 68727060930661)) (lf 3293509)) (node (node (lf 778263) (lf 112160655638556) (lf 778263) (lf 778263)) (node (lf 12249124504285601153092) (lf 81370236370964) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 138555110105330) (lf 747678904822841364) (lf 138555110105330) (lf 138555110105330)) (lf 3277173))) (node (node (node (lf 2483101701) (lf 100060054863924) (lf 2483101701) (lf 2483101701)) (node (lf 11745419407) (lf 1116992771199516724) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956933029675210) (lf 1004418177973239864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 990883184466690086) (lf 2023663) (lf 2023663))) (node (node (lf 9346855575561) (lf 1117024659922944112) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 136353133035596) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 81365202731016) (lf 1892547) (lf 1892547)) (lf 3440927)) (node (node (lf 10330428900450345598996) (lf 102264782405656) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1581241) (lf 12818645000) (lf 1581241) (lf 1581241)) (node (lf 16175194287) (lf 990873288056143884) (lf 16175194287) (lf 16175194287)) (lf 3457359)) (node (node (lf 1318945) (lf 1135002771930857512) (lf 1318945) (lf 1318945)) (node (lf 16174932173) (lf 105015708942372) (lf 16174932173) (lf 16174932173)) (node (lf 16577781943) (lf 828743702276407316) (lf 16577781943) (lf 16577781943)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 1008913531397734458) (lf 4765048839) (lf 4765048839)) (node (lf 32439150206995) (lf 16107044916) (lf 32439150206995) (lf 32439150206995)) (node (lf 12839492374438441861196) (lf 6980100164) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 17249050873) (lf 945853783786160178) (lf 17249050873) (lf 17249050873))) (node (node (lf 5570256915) (lf 864770297587630096) (lf 5570256915) (lf 5570256915)) (node (lf 66524279119897) (lf 138552827412566) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852564517) (lf 81371108376584) (lf 7852564517) (lf 7852564517)) (lf 3195179)) (node (node (lf 10537361555) (lf 131951596797976) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 122607492284428) (lf 47834057990151) (lf 47834057990151)) (node (lf 2105585) (lf 97861098684428) (lf 2105585) (lf 2105585)) (lf 3342685)) (node (node (lf 12953329817) (lf 918836583665713192) (lf 12953329817) (lf 12953329817)) (node (lf 12470512453668972421186) (lf 134155384815652) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153058410315284664) (lf 990883183660941348) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 10939924496))) (node (node (node (lf 2885787659) (lf 13691543628) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412517) (lf 9298023806540972556346) (lf 64324987412517) (lf 64324987412517)) (node (lf 778319) (lf 7248535622) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 909828287046959160) (lf 3318163) (lf 3318163))) (node (node (lf 29138736029701) (lf 8265060158517142978576) (lf 29138736029701) (lf 29138736029701)) (node (lf 11585104751532957909034) (lf 12818571300) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66528037642281) (lf 91266713174024) (lf 66528037642281) (lf 66528037642281)) (lf 3391803)) (node (node (lf 10478164982626875818004) (lf 95667980976156) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8634058124478226456770) (lf 6980100108) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315731) (lf 111057654333452) (lf 16846315731) (lf 16846315731)) (lf 3342697)) (node (node (lf 25841275035655) (lf 1117004865827602472) (lf 25841275035655) (lf 25841275035655)) (node (lf 12618104422856248672278) (lf 122606687453222) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732084845) (lf 101162049536036) (lf 68727732084845) (lf 68727732084845)) (lf 107212853018652)))) (node (node (node (node (lf 1335429) (lf 123151745089571) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 112161863598126) (lf 57727112224777) (lf 57727112224777)) (node (lf 67626072694811) (lf 105015306682418) (lf 67626072694811) (lf 67626072694811)) (node (lf 974959) (lf 8117369124431514189862) (lf 974959) (lf 974959))) (node (node (lf 5301739535) (lf 16644595832) (lf 5301739535) (lf 5301739535)) (node (lf 101717107859607) (lf 8855419045659984740416) (lf 101717107859607) (lf 101717107859607)) (node (lf 843843) (lf 122610311299164) (lf 843843) (lf 843843)) (node (lf 3277077) (lf 120953527664732) (lf 3277077) (lf 3277077))) (node (node (lf 10268893319) (lf 819738698689445912) (lf 10268893319) (lf 10268893319)) (node (lf 516155) (lf 122607894986760) (lf 516155) (lf 516155)) (node (lf 13429788191944845590604) (lf 120953259130888) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3227975)) (node (node (lf 1319055) (lf 8265069172313467502620) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 1004418175557320724) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 747678909252026388) (lf 2023543) (lf 2023543)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 113260637044788) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 1008911876090232884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9224371956382669815962) (lf 122607895412792) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 1098969576329019430) (lf 1958079) (lf 1958079))) (node (node (lf 1224988445433233416) (lf 7084234350616960499728) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136309) (lf 8855446073854818779212) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990851) (lf 4563501064) (lf 1990851) (lf 1990851)) (lf 3178789)) (node (node (lf 10805780629) (lf 8043645190834743672856) (lf 10805780629) (lf 10805780629)) (node (lf 12953526433) (lf 14966161416) (lf 12953526433) (lf 12953526433)) (node (lf 16040911023) (lf 97859890610188) (lf 16040911023) (lf 16040911023)) (lf 3195219)) (node (node (lf 6509830173) (lf 426024) (lf 6509830173) (lf 6509830173)) (node (lf 1695889) (lf 14965833764) (lf 1695889) (lf 1695889)) (node (lf 70926621122665) (lf 81370840334356) (lf 70926621122665) (lf 70926621122665)) (lf 3506559))) (node (node (node (lf 13745036271623) (lf 927847081589628992) (lf 13745036271623) (lf 13745036271623)) (node (lf 63225878437907) (lf 1135030259721961524) (lf 63225878437907) (lf 63225878437907)) (node (lf 139103053766861) (lf 14966161476) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249018097) (lf 1098976173398458418) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013707411) (lf 1134986279256391696) (lf 12013707411) (lf 12013707411)) (node (lf 66524279021593) (lf 138553095848026) (lf 66524279021593) (lf 66524279021593)) (node (lf 7986815079) (lf 97859890610184) (lf 7986815079) (lf 7986815079)) (lf 3457327)) (node (node (lf 14698111123) (lf 8855446045267516456984) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 12818350092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986896979) (lf 101159633616908) (lf 7986896979) (lf 7986896979)) (lf 3440993)) (node (node (lf 319523) (lf 918839882200645672) (lf 319523) (lf 319523)) (node (lf 102158438020456222074355730) (lf 1004400584578973734) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615675) (lf 97859890659364) (lf 8389615675) (lf 8389615675)) (lf 1008895936393117712))) (node (node (node (lf 5033517067) (lf 981897979403911246) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 138550948364346) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827023) (lf 1004418179181199434) (lf 1827023) (lf 1827023)) (node (lf 3383707) (lf 101162318364728) (lf 3383707) (lf 3383707))) (node (node (lf 10182836931262867980292) (lf 131951059927056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16845856947) (lf 122609103093823) (lf 16845856947) (lf 16845856947)) (node (lf 13282196226605860044840) (lf 6979665928) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3350935)) (node (node (lf 121506572230805) (lf 927827290380206108) (lf 121506572230805) (lf 121506572230805)) (node (lf 8634058124478159274122) (lf 14966161420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 120953527566348) (lf 68727597867123) (lf 68727597867123)) (lf 3309933)) (node (node (lf 88859811084653856798556166) (lf 1135020364117164072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 135804116164759) (lf 12818350122) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020102025499227619436) (lf 120952453627940) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 864780749122306076)))) (node (node (node (node (lf 1204363) (lf 131952334995496) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 117659421818926) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510733439179) (lf 122607492759602) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 828753597881057318) (lf 2105595) (lf 2105595))) (node (node (lf 9731956875) (lf 1008923977362178134) (lf 9731956875) (lf 9731956875)) (node (lf 135801968418983) (lf 9298239982621621616704) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 1099000919389798492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424537)) (node (node (lf 12282159239) (lf 1008889885857579032) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 12818366472) (lf 1564859) (lf 1564859)) (node (lf 7584211023) (lf 134148204068872) (lf 7584211023) (lf 7584211023)) (lf 3162443)) (node (node (lf 1269903) (lf 131951865233436) (lf 1269903) (lf 1269903)) (node (lf 12322920488879339945998) (lf 122605479493652) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896983) (lf 81368424202260) (lf 7986896983) (lf 7986896983)) (lf 3539321))) (node (node (node (lf 1212549) (lf 138549404860468) (lf 1212549) (lf 1212549)) (node (lf 12953444497) (lf 1008918473160097844) (lf 12953444497) (lf 12953444497)) (node (lf 53332555816989) (lf 6375915588) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067553) (lf 101162049536042) (lf 8658067553) (lf 8658067553))) (node (node (lf 1187983) (lf 702640709391581200) (lf 1187983) (lf 1187983)) (node (lf 31339772715033) (lf 123159127523406) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315726437) (lf 7247855624) (lf 7315726437) (lf 7315726437)) (lf 3309861)) (node (node (lf 1269787) (lf 9298023787849274884120) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 81370235961356) (lf 680003) (lf 680003)) (node (lf 62129856946281) (lf 120952453365772) (lf 62129856946281) (lf 62129856946281)) (lf 3359067)) (node (node (lf 4362346513) (lf 138546787024936) (lf 4362346513) (lf 4362346513)) (node (lf 1974497) (lf 122609103093796) (lf 1974497) (lf 1974497)) (node (lf 13872528070710259417144) (lf 909808495837659156) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 89619861766160))) (node (node (node (lf 22541129293829) (lf 963875884313002048) (lf 22541129293829) (lf 22541129293829)) (node (lf 1089973376620322978) (lf 9150449851752004452406) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1008927827197264028) (lf 111057050353734) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3162371) (lf 1098976173398786098) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 7084387473004291375120) (lf 12013756563) (lf 12013756563)) (node (lf 105565532897432) (lf 136355548954736) (lf 105565532897432) (lf 105565532897432)) (node (lf 16040911015) (lf 6979616776) (lf 16040911015) (lf 16040911015)) (lf 3277107)) (node (node (lf 8043618171440365453450) (lf 819740897712603164) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 58829979639883) (lf 14965850124) (lf 58829979639883) (lf 58829979639883)) (node (lf 7718199347) (lf 101162317971468) (lf 7718199347) (lf 7718199347)) (lf 3539297)) (node (node (lf 1466531) (lf 1080969471201902632) (lf 1466531) (lf 1466531)) (node (lf 1089988771729391762) (lf 122606687125542) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255135803) (lf 828760191729549348) (lf 8255135803) (lf 8255135803)) (lf 89620398637080))) (node (node (node (lf 42332338626571) (lf 1135020366734786638) (lf 42332338626571) (lf 42332338626571)) (node (lf 11363716797751741530132) (lf 8265060184905422045248) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12987084341976450695200) (lf 122609103339594) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293449) (lf 111057654333508) (lf 3293449) (lf 3293449))) (node (node (lf 85772108734610) (lf 7084252369413516525592) (lf 85772108734610) (lf 85772108734610)) (node (lf 1581243) (lf 6375440392) (lf 1581243) (lf 1581243)) (node (lf 7315742795) (lf 101159633616904) (lf 7315742795) (lf 7315742795)) (lf 3473729)) (node (node (lf 14832345237) (lf 1134992876326256668) (lf 14832345237) (lf 14832345237)) (node (lf 42336231399437) (lf 105013292859412) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681444) (lf 81366679322644) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3408241)) (node (node (lf 1035927981531652258) (lf 16107044904) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 2040023) (lf 12818645034) (lf 2040023) (lf 2040023)) (node (lf 16980599029) (lf 134148203790372) (lf 16980599029) (lf 16980599029)) (lf 963877533110681628))))) (node (node (node (node (node (lf 155659) (lf 1134996726765027356) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 1117015860944044072) (lf 22542605918217) (lf 22542605918217)) (node (lf 16711950489) (lf 97861098790962) (lf 16711950489) (lf 16711950489)) (node (lf 16980549853) (lf 7248609316) (lf 16980549853) (lf 16980549853))) (node (node (lf 9887797105876965343236) (lf 15033720928) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93694038668630720082395158) (lf 8043708263219759530048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101304993) (lf 1004423677276291154) (lf 15101304993) (lf 15101304993)) (node (lf 3326221) (lf 7248609348) (lf 3326221) (lf 3326221))) (node (node (lf 1677910035) (lf 837753097467265048) (lf 1677910035) (lf 1677910035)) (node (lf 1581213) (lf 105014500835336) (lf 1581213) (lf 1581213)) (node (lf 16040943819) (lf 111055641018376) (lf 16040943819) (lf 16040943819)) (lf 3195205)) (node (node (lf 221199) (lf 8265006121918684200988) (lf 221199) (lf 221199)) (node (lf 51132458639373) (lf 1004400583371014164) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104933028069) (lf 81370840072212) (lf 139104933028069) (lf 139104933028069)) (lf 3539313))) (node (node (node (lf 1089541) (lf 13087653934) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 837769590141796404) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410684874907) (lf 122607895085112) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 909818391173873702) (lf 2056439) (lf 2056439))) (node (node (lf 13892968591) (lf 1080987068958376032) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 119860458373196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876131) (lf 134155384815720) (lf 1876131) (lf 1876131)) (lf 3522845)) (node (node (lf 31337759285257) (lf 100065759117336) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441222253865320504) (lf 122609640030216) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16175194347) (lf 828743699054886924) (lf 16175194347) (lf 16175194347)) (lf 3342667)) (node (node (lf 1826967) (lf 918829986595848232) (lf 1826967) (lf 1826967)) (node (lf 1071978770998050958) (lf 14965620772) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130775) (lf 801722104512135188) (lf 16712130775) (lf 16712130775)) (lf 3441021))) (node (node (node (lf 4764803079) (lf 927843788759089210) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 1135020364117164084) (lf 1466419) (lf 1466419)) (node (lf 53332555702301) (lf 120959097602116) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657969249) (lf 828760195219259442) (lf 8657969249) (lf 8657969249))) (node (node (lf 3422724115) (lf 783705503087001616) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 9298167932724164952142) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315693637) (lf 828743699054886920) (lf 7315693637) (lf 7315693637)) (lf 3326247)) (node (node (lf 6107127827) (lf 8265069170114444247064) (lf 6107127827) (lf 6107127827)) (node (lf 11953940561512599404548) (lf 105014500835340) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1657395039200723048) (lf 828753594659684364) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539291)) (node (node (lf 12953329821) (lf 1116992771199516712) (lf 12953329821) (lf 12953329821)) (node (lf 50033618214931) (lf 12818677796) (lf 50033618214931) (lf 50033618214931)) (node (lf 141303956283577) (lf 801731996492808228) (lf 141303956283577) (lf 141303956283577)) (lf 864770297789153296))) (node (node (node (lf 9740061028098951421956) (lf 1135012670153392192) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 31339638579221) (lf 8265123229802647207990) (lf 31339638579221) (lf 31339638579221)) (node (lf 794719) (lf 122610311200838) (lf 794719) (lf 794719)) (node (lf 3260675) (lf 101162318069816) (lf 3260675) (lf 3260675))) (node (node (lf 29138736029715) (lf 8855301925681393827856) (lf 29138736029715) (lf 29138736029715)) (node (lf 136352328261784) (lf 14965792776) (lf 136352328261784) (lf 136352328261784)) (node (lf 66527500754985) (lf 91264028819464) (lf 66527500754985) (lf 66527500754985)) (lf 3506487)) (node (node (lf 51129505521677) (lf 10469310492) (lf 51129505521677) (lf 51129505521677)) (node (lf 99740291233316286277107722) (lf 120952655151116) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443662515) (lf 7248314380) (lf 16443662515) (lf 16443662515)) (lf 3178857)) (node (node (lf 10773348927598900822020) (lf 963882476215304232) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 47834326425623) (lf 105014501376038) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250203) (lf 1098976173398310948) (lf 16846250203) (lf 16846250203)) (lf 1080953530968047640)))) (node (node (node (node (lf 1106053) (lf 112155286855720) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 11677368366) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133398278219) (lf 105015306403890) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 91266444771366) (lf 1056863) (lf 1056863))) (node (node (lf 1140973579) (lf 16107462768) (lf 1140973579) (lf 1140973579)) (node (lf 101717107957927) (lf 131954281152576) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 122609640243282) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 990902975944425546) (lf 3490065) (lf 3490065))) (node (node (lf 5838659603) (lf 1008889885857480728) (lf 5838659603) (lf 5838659603)) (node (lf 138551351525532) (lf 105015306240008) (lf 138551351525532) (lf 138551351525532)) (node (lf 68727060930637) (lf 134148203773960) (lf 68727060930637) (lf 68727060930637)) (lf 3342661)) (node (node (lf 86441664369572614215221262) (lf 8265060165114212745244) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12249124504285601153036) (lf 122605479182356) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136355885498596) (lf 6567788569145960087572) (lf 136355885498596) (lf 136355885498596)) (lf 3309941))) (node (node (node (lf 4630585349) (lf 107214866432052) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 12482723892) (lf 16040452263) (lf 16040452263)) (node (lf 8191345281055680184474) (lf 105015709335608) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023647) (lf 9003001991155533185062) (lf 2023647) (lf 2023647))) (node (node (lf 18143082815497) (lf 1117024662070427760) (lf 18143082815497) (lf 18143082815497)) (node (lf 35737953558581) (lf 138552156323916) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892515) (lf 2416017416) (lf 1892515) (lf 1892515)) (lf 3473695)) (node (node (lf 10330428900450345598984) (lf 7527136356769936703512) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 17248559289) (lf 14966128648) (lf 17248559289) (lf 17248559289)) (node (lf 16040943823) (lf 81371108376588) (lf 16040943823) (lf 16040943823)) (lf 3490127)) (node (node (lf 2214830105) (lf 100059182432296) (lf 2214830105) (lf 2214830105)) (node (lf 13893214353) (lf 122607894986788) (lf 13893214353) (lf 13893214353)) (node (lf 16577650871) (lf 828743702544842772) (lf 16577650871) (lf 16577650871)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 918839888039215168) (lf 11208351879) (lf 11208351879)) (node (lf 63225878454323) (lf 16643981364) (lf 63225878454323) (lf 63225878454323)) (node (lf 12839366271999406604316) (lf 14966128708) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 17249050865) (lf 990889780730953778) (lf 17249050865) (lf 17249050865))) (node (node (lf 5570453523) (lf 927820693310341136) (lf 5570453523) (lf 5570453523)) (node (lf 35737953443865) (lf 123159932829786) (lf 35737953443865) (lf 35737953443865)) (node (lf 6778560549) (lf 1098959680723648520) (lf 6778560549) (lf 6778560549)) (lf 3309867)) (node (node (lf 10537361547) (lf 138548666662936) (lf 10537361547) (lf 10537361547)) (node (lf 56630687883271) (lf 105015708942348) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990771) (lf 990889780730806284) (lf 1990771) (lf 1990771)) (lf 3318163)) (node (node (lf 8265006124671490523280) (lf 927843783054671912) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12470404365078690807826) (lf 105014500868134) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056315) (lf 91266444738596) (lf 2056315) (lf 2056315)) (lf 13087408144))) (node (node (node (lf 5033271307) (lf 13691805772) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 113262180548666) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843423) (lf 14966161478) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 990893080071340088) (lf 3326211) (lf 3326211))) (node (node (lf 83417800140907063963435012) (lf 7896134284241535614992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957909018) (lf 122607895044152) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13282196226605860044900) (lf 1098969576328445960) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440955)) (node (node (lf 10478164982626875817996) (lf 819740897712701468) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8043708269824413548682) (lf 14966128652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315699) (lf 111057922768908) (lf 16846315699) (lf 16846315699)) (lf 3178861)) (node (node (lf 56628003282983) (lf 1135019264605519912) (lf 56628003282983) (lf 56628003282983)) (node (lf 12618104422856248573974) (lf 1098983323579875366) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926889558109) (lf 101162317971492) (lf 70926889558109) (lf 70926889558109)) (lf 878297595318222876)))) (node (node (node (node (lf 1138823) (lf 123156241842216) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 8265060175009817395246) (lf 57728185999369) (lf 57728185999369)) (node (lf 104576584825608357357961290) (lf 122607492726834) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 974943) (lf 801732000385220646) (lf 974943) (lf 974943))) (node (node (lf 5301723147) (lf 16912769148) (lf 5301723147) (lf 5301723147)) (node (lf 135802102669479) (lf 9298140903429819285568) (lf 135802102669479) (lf 135802102669479)) (node (lf 843811) (lf 120959097733212) (lf 843811) (lf 843811)) (node (lf 3293461) (lf 1098999263142936668) (lf 3293461) (lf 3293461))) (node (node (lf 12282175639) (lf 864774695634239512) (lf 12282175639) (lf 12282175639)) (node (lf 516151) (lf 12818350088) (lf 516151) (lf 516151)) (node (lf 1957999) (lf 120953527566344) (lf 1957999) (lf 1957999)) (lf 3260743)) (node (node (lf 1564833) (lf 117658213859356) (lf 1564833) (lf 1564833)) (node (lf 61028197556295) (lf 1004423673115541524) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147507) (lf 9002758786880050085908) (lf 8121147507) (lf 8121147507)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 1597492) (lf 2483200005) (lf 2483200005)) (node (lf 1581231) (lf 1116998268757737524) (lf 1581231) (lf 1581231)) (node (lf 1810525) (lf 1098979471933300792) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 97861098684458) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1224996691971784716) (lf 83572547584016) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558569) (lf 9150593979034708475980) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990819) (lf 111055640559624) (lf 1990819) (lf 1990819)) (lf 3195173)) (node (node (lf 12416393365) (lf 8265006119719660945432) (lf 12416393365) (lf 12416393365)) (node (lf 565315) (lf 134148203995144) (lf 565315) (lf 565315)) (node (lf 16040714415) (lf 101158828146700) (lf 16040714415) (lf 16040714415)) (lf 3277139)) (node (node (lf 2214797329) (lf 117653515960360) (lf 2214797329) (lf 2214797329)) (node (lf 1843405) (lf 12818366500) (lf 1843405) (lf 1843405)) (node (lf 66528306077753) (lf 81371108769812) (lf 66528306077753) (lf 66528306077753)) (lf 3539327))) (node (node (node (lf 22541129293831) (lf 12885426211) (lf 22541129293831) (lf 22541129293831)) (node (lf 92487031301390908245950482) (lf 1135039055815114804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733389981) (lf 134153237332036) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249018081) (lf 1098976173398474802) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 95667175669776) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719513) (lf 131956428636256) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047274567) (lf 101158828146696) (lf 7047274567) (lf 7047274567)) (lf 3506479)) (node (node (lf 12550627467) (lf 9150593950447406153752) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504384708614) (lf 6375899148) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986896947) (lf 909828284765110284) (lf 7986896947) (lf 7986896947)) (lf 3473761)) (node (node (lf 352291) (lf 927847081589604392) (lf 352291) (lf 352291)) (node (lf 133605361344659) (lf 860288695038050342) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255332411) (lf 101158828195876) (lf 8255332411) (lf 8255332411)) (lf 1080953530431176720))) (node (node (node (lf 13624270987) (lf 1008919577168183374) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 7600977398250670227520) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843297) (lf 990902975072010314) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 1098979471933636664) (lf 3178761) (lf 3178761))) (node (node (lf 86321931657363) (lf 8265105194513416765456) (lf 86321931657363) (lf 86321931657363)) (node (lf 16845856923) (lf 122609640030271) (lf 16845856923) (lf 16845856923)) (node (lf 13282196226605860028456) (lf 828760191729549320) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375425)) (node (node (lf 14832345243) (lf 10469408796) (lf 14832345243) (lf 14832345243)) (node (lf 1679437) (lf 134153237331980) (lf 1679437) (lf 1679437)) (node (lf 68727329415221) (lf 7248609292) (lf 68727329415221) (lf 68727329415221)) (lf 3342701)) (node (node (lf 88859811120682653817520134) (lf 14362001448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1108007568553951382) (lf 14965833770) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227619420) (lf 6979878948) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 927831143905607708)))) (node (node (node (node (lf 1335435) (lf 138546786926627) (lf 1335435) (lf 1335435)) (node (lf 10994736874783047434250) (lf 123156980039726) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003542139091) (lf 1098976173398417458) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 828753598149492774) (lf 2105591) (lf 2105591))) (node (node (lf 9731956871) (lf 1135024764781297750) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418967) (lf 113263388508236) (lf 135801968418967) (lf 135801968418967)) (node (lf 1892581) (lf 12818677864) (lf 1892581) (lf 1892581)) (lf 3490073)) (node (node (lf 14429905047) (lf 1080947480969248792) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 14965850120) (lf 1564855) (lf 1564855)) (node (lf 7584210991) (lf 134148204101640) (lf 7584210991) (lf 7584210991)) (lf 3195211)) (node (node (lf 1564827) (lf 138548935098396) (lf 1564827) (lf 1564827)) (node (lf 12322920488879339913230) (lf 1099000914557960212) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986798647) (lf 1098959680723828756) (lf 7986798647) (lf 7986798647)) (lf 3187075))) (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (node (lf 1581201) (lf 1080976068271767604) (lf 1581201) (lf 1581201)) (node (lf 68725718605901) (lf 14965850180) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067521) (lf 1098979471933243434) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319057) (lf 7084252365015470014480) (lf 1319057) (lf 1319057)) (node (lf 66524279136297) (lf 131955220676686) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852597349) (lf 134148203315208) (lf 7852597349) (lf 7852597349)) (lf 3326245)) (node (node (lf 1946378259) (lf 112160387203096) (lf 1946378259) (lf 1946378259)) (node (lf 1663171) (lf 122605478772748) (lf 1663171) (lf 1663171)) (node (lf 70926084186217) (lf 6979616780) (lf 70926084186217) (lf 70926084186217)) (lf 3391835)) (node (node (lf 6509830161) (lf 837769590141796392) (lf 6509830161) (lf 6509830161)) (node (lf 1843345) (lf 122609640030244) (lf 1843345) (lf 1843345)) (node (lf 16712130805) (lf 990873289130475540) (lf 16712130805) (lf 16712130805)) (lf 878301992559493136))) (node (node (node (lf 22541666230281) (lf 981890282822516800) (lf 22541666230281) (lf 22541666230281)) (node (lf 1089971177395601554) (lf 8265060179407863906358) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1135030266232520860) (lf 122609103093830) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3187075) (lf 101159767932984) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 102264245534736) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 138554572243056) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577781927) (lf 7248052232) (lf 16577781927) (lf 16577781927)) (lf 3424565)) (node (node (lf 1286173) (lf 837755296490520604) (lf 1286173) (lf 1286173)) (node (lf 50033081278475) (lf 111057050353676) (lf 50033081278475) (lf 50033081278475)) (node (lf 111830139851395719213236274) (lf 1098979471933243404) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3162467)) (node (node (lf 29139809902597) (lf 1116998268757737512) (lf 29139809902597) (lf 29139809902597)) (node (lf 1089990970752647314) (lf 122606687141926) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 97861098684452) (lf 16980599019) (lf 16980599019)) (lf 864774695634100248))) (node (node (node (lf 15944059559941) (lf 14362894422) (lf 15944059559941) (lf 15944059559941)) (node (lf 1499191) (lf 8855355995265201438784) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 111057922941002) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326217) (lf 111057922768964) (lf 3326217) (lf 3326217))) (node (node (lf 83572884127876) (lf 85772107743256) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953542813) (lf 14965374984) (lf 12953542813) (lf 12953542813)) (node (lf 7315742763) (lf 990893079265738760) (lf 7315742763) (lf 7315742763)) (lf 3506497)) (node (node (lf 990879889489084564) (lf 7527136358968959959068) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 59929625469003) (lf 122605478903828) (lf 59929625469003) (lf 59929625469003)) (node (lf 112434676557187077582389300) (lf 801722100888141844) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3441009)) (node (node (lf 1035923583015338118) (lf 16643981352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1761433) (lf 14966128682) (lf 1761433) (lf 1761433)) (node (lf 16980599005) (lf 111057922768932) (lf 16980599005) (lf 16980599005)) (lf 981874339434151964))))))
set_option maxRecDepth 524288 in
private def p21771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1272358c76509391abe3b1849c831f1ac40c746ad8d5e063a354c6b3031d1a86356818e8cdf1aa40c7400d8cde0032335c66b0019199e333800c8ccb199400646618cc2003232ec65d001911fe0da846708fe1d4c3d286a1028205b43d185d50bee1d443d786eb04de0bba175c31505d50bbe18a82ee85e30c54178441988d210621f4c46b07d10fb623583ec87d711ac1f543ef88d60fba1cdc46d07350e7e236839e86c70cec1b1436786760d9a1b0c33b06c10f4e19e83d288fb119c23e447988ce11e223dc46708f508ce23882329e7b070479e410388e2040a791c3411e453cfe0df8f0a9d37192c74d4efb867e3bea77fc5711dfd3b262648ec89dd30c5477449c788b2271a11ac32104690e9e23a83a6885b11c42164375867e0dd21b7c33f06dd0db619f836c854b0c7c15242a9863e0aa2155c31f05550f661a083d885f70c7417d420183b608020fec1db03f9080e0ed820284b7077412d425f83ba097a1f0c34107c10f6e1a083da83f7076c0fd43f788e60fda151c31f05450a9e18f82a684c70774131425d83ba0972130c1dd04c10dc619f837086e70cfc1b943df86820f7a21ac471086910c62388430885f11c4217443388e210ca794c2db1e7d3c7e1a08f1e897312e47944ee383ba3b8a760c31f1d811a4e06382570d2603d27a9c17d01f93d460968f4f8eaa1a763cc869c8d571aac0c74f4d82e606aa7a5c03906913d26255858a8d931e643644f478dce1cee3ad873a8dcb1e643724f458b020d243c7c70d0f1d3d0e0638f2c9e83013c05181fe895b137c2e6423382b2040a052c637046606aa051c0a5014600921a4c3370691006e256801b03fd3cfe18f85a9022e0a9a79ec4670c9611f21eec34107b93cee0d9814102d93ce60da875d02da1a9e38186a69e6f0704795448188ce120279ac5290a4e12ea799c31f022e0a8a492c7550f2f1e643cb4905924a3ccc48482bb12093cce16982c11381249616a82bf05a22492798c80b1e56206a6b8c37b071235c2797c61f0c4e1822796c337007203cc78a834887bb15c407083dc9e57119c325847d1dda19ca794c4ad003608020c8c191033604ea793c4ff00da127410f87650da31bd43684f258332069c09d4f2381ae0f7a790c47308de102a78fc47108e60f62773c4df09ba18da12bc1d904ad3ade0e1813a9aeb0d0406b83dc9adf193c7734d6786820f726b1c4d7008e13cc0328d618ed619f63a7867c8da73adc3694a37812608aa490c4c109e514c629a853109750dfe0eb806d04410de649083791ac60dec6ba437992420dfc1bc8d66945b13041a4437f86fe24866b78d6b070a358248aceb10d010b361668915124228a41698a2c92430ae41608a36922b0b3449089150576245a78ec63b0bed3a161c0837d1d093c6e01a834b898e0d2a32fc389098e13fc19b81d700da00d432f470d8e9e1c3278cc0c9006e09dc75e869501e51a5e3a78696822b077408a80d9040212ac12f4f178c0e163278ac70f0d331bd434c4f13870a0e1c65e4f118a3e0c6404982289e1f18ec2e9850f087e17e42a2877d8f461e943be432b8c7a0c4c0e0832a9e1b18fc1944f0b88ce191c23f4f09899213fc0eb806d1d92087c783ceb10d691a4e36d86929e0b01d410f46db8f3e1b6a781c4cd09923a2a780cdf9098a37ea77fc0e107c10a2e18b828a9dfb19e43834e9b86263a6a1a3c02f068d3bee0a8814f06dd3be637b8ef78f5e1b4a77ac7531de71e9435041ff83b607fa778c51f0a8d3bbe28f81eb04553bb637f87598eb61d62775c317056e3a6a774c5dd02960bba773c5270c6d3b96238831d0bd218da771c57101c2097a770c561097616942c74ecb893a3b2c28a4edf84de031c07a4edd8986079276dc2071d3e3b6603187a18d6e19e63d086789daf0ef44f54ed58c9e1822769c7730d713b4610a8e9e9d9f17c41c585149d9b1c443824ecb8ede1e7c3af4ec983a600cc0f34ec7866e0d2a762c4ff0a253b0e1a385151d7f1c243b9c7930ee51b2e75f86ca8cbf0884365865f0e0a0d2a760c5af023e0a9a75fc79f0e09078e01a81d7099e078a1a1c33706853af6266827703cd3aee0da818f08fa1aa43d787508d2b1aec3bc86948f371a7c3ad879a8207178421840fd8206004c07e40d389fa0dfc28a40d181a603440d54eb389e61b0675986c09cdb11d429b83a68d8f077473646718ce21b1a38cc74f0e313ae630d85470f5a3ade3d7877a8e3b1e7c38e47118cbe1c4275ac7111d671e7c3b34eb18f3e1b2a757c01d02013ab60168029005e34e239bc32d05cd19a633487368ed3135c1aa46638cc61da236ec6690db91c4e33187129d5719b43674ea98e3a1e7c3b74ea78c76151a361c7a10d851c9606a81008cdb19b43924ea58c8216ea751c79f0d813a8605d8a5d8eae1a363c1868c938f17840a884308ceb024c05c467386260caa2c9c51f0c8e11a404981bf08fe1d443ab86750ce61cf43468781083602dc1c185448b1b164c251858c925324a416382af0586271a494c92914ba0ac44ef4929856a0b2c4e042cd92523a8416682b512493a864948a5d056624ea494c2c7055e0b144944e6d81aa159c12f4e619d4239b41c48e609d430e0c1be8e669d3f074c0f14345866e0d1274ece9d1d3e00a40168d209d3f3a74660803319593a760158031006e32ba74dc1c10651) (ReplayFast.packedGroup 6 0x293c16f8bd705760afc4d8502f8c4a0c7c318831b0b9a04dc16e502ba0560c745d08b07205a2742814c31d063e40a2816c21517cd40ae18e831f04922f4c814c25d1fd6159c5c08bef04ee2e82813c51f0a89409618a85d50ebd408e3248f8b837a3e2a810c03b0686407e7cc8e9e9f6f15bc7db45f98baa17e280ec083036205ba7dcc09b1f713fc60df80951fe2120280dc0651dfa0d1280cc10d0c86405e0dd812d0d3a1d54240501582b617a42184f739ee60ca2809c14120231754177500f8c7a10ec23e500d837e3f0a805c1bf09010a362d0811105194026086859907d9401e37286ee8d4f112c353500588922802801c51d0a894006160810b0b360a327b3c4ed1ecd3ffe08f83f69d1f06ec0974e7b8b3216ea06fc3790f5a39ec1c48e8e81b7037c06d81aa9ffb1114223899e9ff7190c7a7c1bb1e9d3fa60dc863f058a0ca23c7c4cb1d8e1e3c2be4fa782223fa27b8c1c11ee13e162ee8f849d7b112c287863b036a3e9c75e8f588dbb06c431d80830db93ef63af8fbc9ff3297405b4fbf9f7e02da7fbc1bf1f2e02e20fbc04503ed3fd607581af02d93fce0da8fa69fc73f8c0b642a382360a8a7f8c39d0e5a1d5a7f7c2491dd13fb612482ee8dd304443744feb81aa096a374c46b062a1684124828b0dd21d927acc63d1eb110be1a0833f085d3fa62d0828a9fcf1aa43984fe582aa06aa7f1c6a50de11a9e0a085d50d4e05ba7f0c13701f93af63ab86111d793c1602284d91e0911fe224847e9fbf198c24e4faf873e0e7426b8faf06cd3f760a282ee9fb7021c7ecc6870e1d3f5e11080451fab19ac367459f81d2167a7e9c6630e0d3f4634e86fb06513f3e25084b10b1d3d867b0839c9f9b1cfc3a94fcb9ee63a6a7e4c1b700be02e27e3c67302de3f1635286fe9f87025405b4fc18a7609127d6cf9906911b762878fac8ccf1b74333414d829a053c0124fbf8d1a1ab2345c05f021a1a2a7dec77b0a891a2e097868b0171164e0a585dd0b253eee1ad872b07393ee6292839c9f6f15ac31b4fb589e63ece33186b69f631bfc3ac84809f5f19b43574fad8126147c76f4f619ec202da7d5c093016d3ea631682349f4f112431e847c9f4b1d5c3c0868d0ea23bdc049851f1de21e6410780b89f4705042ea82f09f4318fc33985f91f3f1e2437c4f6b9ed615127a7c4811e9e04ba3b8c6630ee13e263248f888d171a743454f9d830e3e2a7cdc1e51f331afc3874f9794ba12027cacef70d113e4e2ee835b08353e460d984491e5528de2f484348b3f04fc0b645238baa050418a84490c7a06d423387510ea61bac779878905e20bbc0b6816f0bf217dc51b806d09fe154c06380830a261dbc75886db0d66087c12b859f0a461d7a7c7c117054d3dbe28e8f6e9f1b024c7c5c6731ee602da7c4cf770f0e151237ac50f0c76112c0a185d306b617e437a841a8d4f17e435387aa9f0f052c2ee82f08d4705bc35180b69f0b052c20d4f83822e0aa27c0c10d025d3dfe31f86729efb14741ce4f7b8286110c2e9841a8deb1bd43d44f79812a147405c82150a8d3b4e76985148a93056c2f484328a87152430685429eef06cc7bac6490ce53dce34786fe9ee3192c3394f6f812a0e727b6c7810a8d3bd60b78ef508f91e1e38087869ed73d8c2404f698d3e1bfa7b3c51d0a8d3d9623e8f638eb21e127b0c72b0d113d7e292822a9db702e476d85468d471a343514f5d8cd21c2a7adc5d308313d6623e8f578bf21e243a94f559e7e3d0652e80b89e4f3b1c78dc70d0d5d3c6636886b09e1b1d7c3a84f058cd61aba750cea11e7d3bae0c787629dbf02dc76ec5451db71a443c34ecf89963d12761c09501713af63c085449d771bcc3ae4e8581c215c41304d6f801e00640804a378bee13142fc40a586420292516c1d71e4d1ede2338eba8f6b0cdc76145938872164a3d9c02d1db51ec60ed8f408f5f131476747ad87063a123d2c3891e351e8e0178a2c8f3f177c6b74799863228da08ac11702291e4e1898f0c8f1b074c78c434b866e0d2a1a3c337068d1e0e2828f048ed30ce43b4475b806e3af23a7c1d31db91d163258eea8e0700e476f4229863208a2110c1d70441087e0eb821e8ceb06f433a435186720d421abc33906ad0a3618b828c83ef07540fb41f583aa07d2115c31904550d9619d836485130c5c1444287862e0a1a176c31505d907960e981e483cf074c0f3425983b20962194c31306510c9e1898326864b0c4c19243d1867a0f421a9c33906a50d5619c8354879b0cf41e643d5867a0f521e7c33d079d106e234841a873b11b41ce441788d2105a354c7030d511c0638187008de71c0c37946e98e061ba236cc7030db11a463818690831f1d6c0c746a58eb61a92397c75b0e5d1bd63ad87448d1f1d6c347469f8eb61a7a006c6f500191afe37a86be8d0f1bd4343467f8dea19fa335c74f0cd51a163a786848f031e0c3c0472d8f061cb236ac7830da91b7e3cc86de8e731e6439c47898f4a1e8a39fc7a50e7d1ca63d287288ddb1e94376475f8f5e1d7a337c7af0cdd1cf63d7873c8e571ebc39546eb8f5e1baa371c7af0dc51de63bc878c8e971de43a547218f261c82341c7930d051ace3cf86b28cbb1e7c32e47338f3e1cca30dc7b30c351d963db861a8ec71ed430d47618f62186a3afc7ad0c35157e3c4855e893b1d8424e46b38ebe)) (q (ReplayFast.packedGroup 6 0x2dbc6518389189d418e324851d037a41867b68328a0bf191c79f905d9ec6151a332c6830cc9416e32483269edb3db437e505997de019a06bc0d707c1414e239847120a5415e0638f2d02423c8282ac5651e3d414e06b83daa0a317242054fc786823bfa7cec44b010606c431d8f9d1f8d413e21d8998981f131c607504d8ab6175412c504b9fa613c25fcc06f07022fe266accd504da09bc6604cd5998a09dc66a504785d240e21e2c3c5086e411a824c5e10859411e216840f07022a9a822c121081501ae19e80cd00d61972821c139026606aa820c45b02a2118a81fc151086940c603784fd206140f626b804706a940ee27e8364a07313fc1bf41f789b207da819c4d709e540c61c183649fff16bc7ff502f802e0dc20f3c03b03cd40a6019802d1969407e01f8209040e2cb257dc4cf00762bb401f820715f53c8e2b2841d1e453e66266855303ca3d8612b86db0d693c9e7bf866f0ded358e2e48f16994b06cc7e34c6b819e15741e94beb97d61d8a625c37b09fa145261dc5c90b193096380879c982b19142dd879d0e020ca2038c645065101260ea807100920032129c4a104a52cee5a082471676133c2668b24981f3b1c75f851296772cec5b54b778a1e3b7a59dc31d063e3fac59d8b5516ee00ec01f82091f5a1d3a5bbc31d063e09dc12e856716ed2ff627f87ae97f3103c1b340d38116110c0694b17962e00bc0148b54962f2c5c01a8afa9777135c278403f807e0ee4190831b077609125dbc6cf0d0a2e025d4c5651acd2e9652c81e496fb3bf41a44b4780da2fd2590c02f06923bf40314b1d8d963b1a01fc03f0437086c26184c11761086e62584cf178500fe01f821a961f1b94350479b8f3604b2585c53b09e10f6620e83d88b17011c03242638b620b341708c2484a712c42c5420382422d1a01fc03f04a6080c1318b0b178609b460a4b0b840615cc18f831b16162ea4134826f175a40bc5be4b0b840609b45878c0e84c72ec41368c0884a70c8418d82531876312c5d884d7162e011c10a802d03ca1af435b867d0cc6018c6b184f084a700fc131855317fa094c5db8b0b18d62c7427f8bf884a72ff41298bc716622c2e01d8215203e0d22129cbfd09ae154c0ec8337063e0c845858b03008e00bc0fd81fd002e12a45d284ff04a61abc5dd871916420dc2585c553049608545858b1c97fb2f0c64f8b2d16d60e247648f99068d098e13182031829098e1018bfc849700ec7d681e4807f0c7418f8321007e092c5fe8ca50032098c25581fc994b0c7c19081fa9833011c093806497fb30246078ba9161f306401d8b0f042a2ca67b08e9e84070c7418f832104ba096c255801904052c9618e831f18ae2e84604424b863a0c7c6528ba1182900fe18f832103b200fc6258bc3193e0cdc5968b6b07120d1c382870f0d7e3b2412581fd09a21acc27f8bfc96430e541aa431180da021a01fc31120522c5c598803f161713fc585403f9e4e2c8458e855d00760c7c19081fb03fa00fc00b84a9164a1c441b98705083a3b1c1c28b28963b3c9c19b903303b21274389803f863e0c840fd81fd007e005c2548b1d16420dc41ca87689e4f00ec19b903303b20dec27e903104963c9a819c4d7163940c61bd902d8076079c52cc6bd0e1a3b1a125c31d063e093c1258a58a0532c0c188c31f06420c4410a81fb03fa2ec45db8bc7007e005c25484d1005e2e941298bbb06e20e543b487110e0a40b41a3425389fe0cdc0ec831d063e0dec03a8ec70e0a1acc32e825504a62962188c31118762edc578c03b15db3eb474f431195e22ec45e3802f15da135c023833903b20c445d284ff20521dac35784f109e615742ad85570c8214f43b1873b205a3b1c382870f0e2219fc1ab900900c940b61c48b40a05300bc38683489ec300bc35e870d068e0e241bd8f6095e30ce4188802d205a2bc4628902917e9407e016901ea05b00b419c901f0f453d8626b80470d6a1af435b87110cfa198c3b4806500c613c40db80950a7a3d82814c4d7008e076427f8e9f0d6a1af435b87110d6619f4331876906ae15742ad855700ca13c4279851d201219047efc73b0ec53f067ef84f29f6b3ecc2784f4789fe1aca771c4c31f6a1d3a5f7c7a11d3d2fae236809b031d2f9e389866081e700dc138812701e52f8626b835097b701d4282836697af01bc0454bd387123b1a34fc69f02592f3e070857104c52e862b3825c970301b404546959e8e0a32079c0f30d2a1d3a5a3c5b105c12c1e26b804706ad289e079869503c926de26b892084370c7418f831b136e2e8410d8bd304ba3b8c7f590290ace2f845c08a29135e2fbc3c68121059e40ca10dcba120620c7c18d821b04ca2f5c16e82df024216c45838be7005a40b474f832106363f0210dc31f136e0c84506831d144e2e848188b4717d62f3c0198ec9043a086c35e86b90d0a1dcc81c838917b540e618e831b0a2a022c2f5815f061d40ce16e8bd6a05f40bc16f50319742130c5f3502b899a154c3c8c5810f221afc0f34fc18d7a1adc33e866300ce13dc6b1c0ab1f8126de18f831b20660b7409082ad174240c42d8902b026e10045c08be7160e00dc26182151ac626dc2d08111051a40d67a383eea0672f5c815831b206a40ca81bc5651e4540d62049030a06740cc15b82bd122d40ce48182b9136140c6815831f0636) (q (ReplayFast.packedGroup 6 0xd94208874118c6135c0238397010a0d5a24cc387006a0f145fc40cba0a62c9a002d053000a31d427e8c8e810b13cc03285b30b6a3f7c804400589320d340698009070e00d402484c108ca3b1c382870f0e221ccc343800515ea320c59185d907a6001c06580cd0bde14840428167015a021a0b3cfe7073902161c3803502ce02bc04245d9870e00d42608ec70e0a1c442ec85efa07a317a2eccaf5070e11942ec846f07262aa22ecc5210bb20e1c01a84c11d8e1c2c3bc8499087615f42d985b50ebe1d8c3a8811103021202088c72f0739001606984fd19561264069834d00120e1c01a804909823b1c3828733081e0f4c06683cd021e001438e806f06c614143838663092204442f78b0d0cdb130410a84f28bdf1304763870b0e961c3c35f867f0b6e17bc0908137162a085403245ef8b6a16dc23784710bde0eec1dc866d15c6113427685790e9d19b62328471203222e44a88095037e13b424080650ea22b9c33745ef88de11c45599019128109e604a8ff68223034c1a6800909320e1c01a804909823b1c3828733081e0f341e9810f00de1ce438386630e161de438786870922188c237862f08e204447a2857d09e617bc171866d0b9a0ab44a48acf04f206ec34f86e08cdb11bc2388ae512a611241648f4f00be0212171c40915a5044627e80490b6e044409b8c34822301242da85b70b6616c424c873917562bac5d78b050222083c171828f1745002682980491882316c62284bf0aa2140c3a3840f06762fe4391866d0cd21abc00483d28a07135c61f41118a02119428187630e761d64207838100de11bc2388475079a0f4c002810f019a0fbc088848107322b12088c167015e0444042474789fa315206bc47308e2035a1a6c0d306990f1e055853b07850d361a6803518910d3663c839300de0cec64e804919360e0c8298c87097e11cc238834d1891034e024874701a631241c9837d006a01242609055190e01bc19d847308e20d3623a8aa5154e2a7c4358ec7078e1c1432e834d18cd0f1638e87051d8d034e3a3862b07262dbc26083c520aa034c6474b6fa0aa18ac1e28c44965f00d457cc08b15771a1c3878ec68e8f31e4620838708de11c41c98aa7155210ec21e8aaf061a26323a0c215177d1ce62078c6a8e07198c27740d3871600d476387050e1e1c2438e86870ee6034a15cc0d504c1034e03784fd06ce01bc06941e7899e079a0f1cb811fb20d2a088c67b00c5012662781e3022201220f1c4c7194501d64ec82b9138501260248075024211bc23983490e1e1afc20585c918622dbc5978bc52106078c5ff469b809a136c1aa4049a0ca313c0248111806a2dba024cca709963b1c385877900921544088869b0b0209dc5e2469b80ea04847a84259924a16f2088c07502423d445cc8ca7009215442658ec70e161de403a81210afa04447a98c94822317c465140498222329c2658ec70e161de438286db0e1e01d457c847308ca11c464583411dfe305c83f85530d32132c19b826f0e06031c2c18581035e050c826825904ae110c20c810b0e821d1c37286f30d5240040248fa28223329c2658ec70e161de438786990e0a1b6c19b807515f211cc238869b19160d0477f8c1703b2154c55d8c9520a62e641378703018e16040d7816304ae04442248582822311bc239846508e211d45708ac50222402404b86a18e721a8255dcca70e161de4387869909962aec2f5847308e20d0477f8c1708de414c22f8b9902be1c0a55dcca708e611c41a08eff182e154c03a812108de15f42d8840a8d37329c2658ec70e161de4382873300ea04842a883cd07a6032434d8c7d157615f47a8c5b11e4131f603a81210c4618bc15685cd1e412aee03a846f08e22b3c08681bb0c7a3d4423e469b994e132c76387050e6615441e980c9019a001c03a83cd021a1c2c3bc870f0d0e048457c862308de1194317847108ea2b3c55d81bb1e4216c42e6857d055a1124096869b0cde2dbc04a808480eb2f146279073192a4214645907118fa103c651837b09fa00ec1a587050e3a0d9c03a8bfea10b41cc64a8ca320e231f4627837b08e611c41a08eff182e414c5cc8039018e0d2c387869901e205a45b7507388de11c4842845f02be313c5b7803520e231f4651837b08e60d2c387869902fa2e6483980f1191603041ed5085989e2dbc01a907118fa328c263837b09fa17ac3da508384222f12840c37d1d8d41fe8298b98a0fb11cc238847506de0db400e84b107c141c6239847120e2322c23a907d06ea00741ed507da0e2322c2588f1ea0e341c45b7507b88de11c44cf8ad5087a2b6a83cc7750e1a1e92838cbc520e22e64651846f08e241e41bb838b1e2a325283cc03320e22e6465184c917fe01b427f907902be05f40458c950d0e1a143bb86bd0a2a1ebc74f85eb194e16342e48c3104222cba83ccbff20e22e646518c4f067a13fc26487a50cbe1c3c38482e90d7e1dcc76485150bd60c3c1968c3104e609946538c1720ef035483ac56704c141c66519071189e41ce01880c9067a1a0c3d2507182d232540af846f08e211740b4839119290f9e2f5845e87330f9c1f28399072e3baa04cc46f08e2116a04bc09701321972837c47308e23f1a836c3871d8d41ae2b38590a0d311bc238817d20cf181c22f4f1582fa1172341cf1501e119ee341867aa0cb) (ReplayFast.packedGroup 6 0xb410a84650d7a1a5c33e80f100ce01940d8816902c6010c0208fbe89270a3c16f43ef8076130c576439788e611c406080c907c2318a144c47308e215442a98c631dfe3042065cb0b0785025e26b8b1f09ae1d0426b809718e60a2413b8396812f135c04b872301961724281802f15e61354246849308de11cc23290550816318c09080c906921c1438787330d3219fc1e883d301e2050c1f78215072d0fbe03380650362010c02086a107dd025e3a784d71852038c792812709ae160c63982170a0600bc579848d092a125c237847108ea41547908c630b6203241a4894b128a2524382870f0e0e025c34c867f0cc603c403284f7028610f402186470f6d160e1448273072d139e237847320a1134e10a81e48513140c3bb8039091a1d1c26b84d9051231cc2e483490e0a1b6c24984d117be134c82b8c110ace097c00c820089a709fc1478c11018e095a144c7770072135c26c874709aa134c24684931e8a16d42738bdf00720d2438587790b063d141568af308ca1ecc3b086e510d63044144828f135d21ae01c83490e0a1b6c063825720023cb23d9c4710ba626e23bbc4d70e8e12342498703072e1c8c01d8c731e8a0d242738f9a8e9f135c3a0474789ae30a43a380cb163e049c10b8f2512191d1e26b80e30e8300145ae47398412085458447238b920022381c005167d0f2e06a83ca8bdf06fc75043c783ae12f47a34099858a01367e8812c800b00140268b7e800b0f1c026800500922e9c04c8bc1176a0e2c27f806d097a0cdc01a83e9179a414c5df87a50cbe1c14387870905d21ccc343877320ee022c28a8bab088631aa04ccba709fe12f45da803507121ed42f58391013117667e989208b670cdc27f81d71e361e921f4c33720f22ff21e3c04d17910e063828348809b001402483e9009a2e741e3838120a6323a1e3c4d718dd0e061e380330986074c2388475070213e41b68377166a103c35e870d068e31521e3c0330d6a103c59a40fb803a03ea1c0c33d1d621acc1bf855d0aa20ba460e9077195501361f4800500920f1c2d980cb0066130c2388475009a0e441b7836d002e12a42ec853b047607fc5c18209070117662378475078602ac11c81ff16022e0c290c0450f6501365ca833d019613fc26181d30a421acc026855d170d14865cb838b09fe00cc261846f08e21a043b785211701013619e80cb09fe01b401984c303a611c423a8eb10d6640e410f854f05d2088c13080c1003a006432e837509522e3c02681ff170516ce1e383e9000a012419f847308e23bfc83e8b8706ee2e2c065803309860cdc76384ff03a61c143878eb10d661afc81c824f1d910f1e1f484ff000a00cc02484c308de11c423a85b320fa0dbc1b68017095217bc1e38e9f081e08242ec8b1b0a2614ec1e18ec701561b86387868706210f1e27f846f08ea1af435c86850ee60c441e385128bdf0e2401984c303a630fc2818c45067217bc35a840f163517be27f8eb10d6640e42ae855105d2303483b8c5a8bb301b43b78eb1043e088c0ff8b088b670ddc1f480330092130c2ec8b810d0e1a1438786bd0b65176600283e906ee13fc01980490986074c23784710722176428985150bde1ad435e8eb10e1a40e41748ec71892140c5fe84430892316c45090770d66294c1278c0c8bdf13fc01984c303a63a7c764840f0426139458d83371d8e1c1475886b320721744127857702820bbc13e86df0ddd176601984c30eea1ddc38686bf0b67103c7638b1a8a43145424cc44308922b3a208c32d04890fa60028b8518020124208849917f600cc2618bf707d21af4386906c89330e44237847108b910460af8033098611c423a817d17f60e2c1f486bd0d721a143b9808b00d20dd427c84a1096214543d785eb0b22300a1f4c033081e2c321c0cfb51d3d0d363818706800b16cc002834d07d20e041c184fd00de0cec2088049097a148424c840f03a612f4829846f08e22c9c59c8551163e05f426b845f0bd63b2a24ccb05069a0e0424c8bb48b670014834834c8a4311bc23886bd0d721a14290438188222ef402490531646103c35e870d070114863b9808b0a2a14060af83e68933012400283e9070613f40378411097a11bc23883470f6a1c3c2f586870116057c22f41f589b2011410781f4882300cc01a8bb487d30fa40198bc887d32cd402483e90e1e1afc5e4840f89863b421f4cc8100922f24261908118a90f2e0be8100872f135c5dc438198ea3104591833d0f450d960e0864b06bb0ca47768f3c869b00145c98b8b006a0124260837d1d8e2e7403787090ee611bc238834d02be117c2f58c4a869b2e2c01a804909822be20ecc60708b5034e32e83cb0d6502163038590800b0124069800517262e7c5cb8b8b097e00d483687050e3a0e040378199034205fc042836709fa2e72042c0cb097e00d4836870b0ef21c14388833b15d211cc2328471081e10445ca83411dfe2e1c0ec8553010a16cc2da86b30a020d743b1873b069a0fa41f6804b06a90d36237847308ea2b0c21e89928197135c5c740858aa615f42f88b9c801304dc7904005869a034c024905300120cdc2608035070e00140428c7519061544763870501961acc0e98bbc8197135c62f4085870e00d402484c1066e414c232806f09322bdc64880cb0f461c1438787070e221c7433f866306ce)))) (q (q (ReplayFast.packedGroup 6 0x7040da81bb11f9027e04f811d00a531e624f8c7898fb262c21e8a96989f24dc0d78986809b04340264171989e3f140b84c79894214e263ac2fb061d31be2838370801f003c00880a885e70374179825a98d709247d34c67888e2792297c143031d0236233808d0a5d318e0f5828c98bf1cbc37f4c4f83660ca2625c4ab096214e261fc10b0b361e6a618c2a7054a04740ff46f18de20bba299d01302823f8a26ac53309a930be162804d83720132616c2af15f10136075804c985317740a58418983b0b0c3c94c138c7a304a60cc15102fd305e0da88be86bb07041ae4c13888a11e2608c579140130062bc89b497ff17541764afb85a62bea5fdc63d1e9d1996332808a8f371e6c2dd4bf98c8612025f9c01d003202a25f8c11f05552fb64ce80eb14992e161368d2496bb3ce423e4699837606dc46946798d322e1433c8e088e472e745ae467984de09dc6f1414f803a053c391466182161dda219c6790cc110b6219842d02aa359a1aec44706b92fa63238480970b1a646c346a18d422e125f2c02d20b12f8e06e81aa86ff3ac41bf4bdf9cc235746aa837b1aad17b62f6875e97bb00b40b180471db12f6608f82a8816729740594bd59d2235dc1be8e8697a3363c1368d96964303745904bc583661e4a39fc73f0df12e7666a8ccf04d633ea5ccc26d1aa111fe31e847e972f01441004b9384de35f25c2cdfd1b0a09bc6f04b839bf235041be8dfe96eb11543044b6f82b60bea5b1c5c905cd2c2e0288b0a8d830e1469c41f589b207d436084f096bb33546704b49880610141704b3f865230942de4b29951e2c9e57c8ad6964715e456f4b2185e6098258fc6390af216ea588cd7b161b09bc6e34b0b852a0802584c38307392be60e08af89603011c5904afb83722be63258fb11d352bde6b0806284b315e473c408d8bba3c32044c25909010006046800101112bd6017806315e73bf41a34aef924a12023bfc7970efd2bb65768df3070634e2576c38906f634ea574ce8b1d260df46bc4ae7a0963b1a572c0c702452b8e3ca85ba8f6b131c3da4741837a1d02569c1bd1f1914be0da852e897306fc25c4a53899e40b21f2c43d07c9134e26184d2945700cc74f4a2789823d2a4e3c14b1f2526e60df8f2a936f0c647774921899e24820fbc20f03ed254e01d902892a306cc7bf47a5866e1e923d1c3370f451e0e0eb87828eb7074c3ad494188e2271a1cbc39717d1248601d8ec6917313041a348a180da21ae27f821e8f67132c1a4479d81a204023bbc59b05151d86138827519c11d3e0cd819302fd1d1e28383748e830c9477c87988e4703fc0bf46a18d4209b41358dba8d43369413b8e568d331a6472d82771b4d1a66136826b1b811a5601f8209040a30ba2dacafb16a916ce7db82608b0706e4096452f887a11f2281c983146603ac49944e7849209f226ac52f097512e60498ff91e7d125e04a851d073d12561c8807908460dca232c6210c52182220ac4711fc90fbe28e905e87cb050c1f243eb836a05b21f2c1b502dd0a263218e7a8247154c12b40f184ee09bc5d5404b80962d640258067067203c45da84c302462fdc01b9055188a3a7c35a80c903a601b432e80471635048e0028b5881eb10242c740f180962ed410a8b1a8097012c07880f500ce13040178123000a2d145948b74824700bc03384c116fa306207ac4c115fe2c1400280311f5a1252078c04b04260fac2608b45000a00c406483490e1e1a6409180f1059203d2091c46f08e2057c83383e480970fac26083970246012c2e487230e0600e406483490e1e1a6478b828907de0b9c0908f2d01e20f9410a826b16210fbe196804a87cb2d140b48bc080972ebc5a980050062019c26083490e121dcc38786870e0a3ac41f580c915de0ce404b846503a630d41c48bf3078e13fc036865f06222e042aa85590a26087c32e814102ca14fc29e809300963baa091c3ef168a019c04b84c1000a00c41a487070cc613cc27886410e1e19fc38287330e220fac064857308ca2bac5828047207a162c1ab8b210a3a048c09283e51cf602543ca879d0d521d7c20a855907a50fae2609055072e2d8c002803106921c3c35f8497185a172425c8bbf000a00c41f581e4897341545df8215164d125e002803109820d2438786bf092e084c5df449780622efc24ac27103c90fae135828918250e5e1cb800516910e5e0338bdd09820e5c1a4870f0cfe0fac5d18b090e72162a1f5c3eb17e2019c5ee839709820d243838663034e18bc09084951e4216c42e489b717b20aa415e8a2a892b0fac5f8806717ba0e5c26083490e0e198c0908f210b6217244db82c917b10fae04b83eb17c62f74260855117a22fb42d98b4887d72f74239847106823bfc5ea83eb08de13041cb90551e3e2fc42a7826f1e8a3cb4207c5b120890fae23984710192031c5f18fc717a90e5e01d8ba285130a3c079c32d05bd019e5dc8741072e2c7c01682150986019c0f286b50d761b6c399877901e6289c5ef8c290242048c1448c11081e318c24a83eb1f324154639449588e627da1f5c69507d5103e2ae825707a20a342d0903485130a3c25c84e718e60a247a88580872f0324063839718c615c46084067963e2bcc13b827104d631cc6148c110ace17241cb832d1e2e124c5f2840f00ce0484273440f963e058e016840e80cf) (ReplayFast.packedGroup 6 0x2c3c33047439a763b02396c21517b9106e52c8ec8830318ec5bb414b86b617740a589c708361d0c0c0872d07390bae0a082ea81a308b40ff40bb81a203fc08081311e9902d605a818101752d1e32086fb0dfa1e5c3c08d350b791aa618b810b0d51253e31f814308863292496c0952045106e23e8fcd083523fe5aa8b89047e22dc496894b060e23fc1848b47129d24b618388ff06120bf44a7891b08fe24b21b5c36b08592e2611b891296ab09044a64b478dba0edc49f4b418c76349259dc49f09561642592c2d11d352aee0f580930a3e1e64506cf95017120b628f88098c8e417477a478d980226f2070c0e11ffd16d60dc8fd084af033c12b456d8b6a2d0213ecda31caa09ac6dc4263898e13042658e9884a32aec000421d858e15e413e41ef8b520a9a0f6c48301bd002e0058bb117ea2d5462890391d621ad480f8a2a8017098c5d8831d06362d54019800b04d609b45c48c57203e2fd462884c914561af435c86850ee607bc18785eb0c0e07b45e041ef98a22fd45d8803302be05f45c081ed8716311a005c00b007e2ec40ea8bf516aa31445a38ec91e121ad40f681f103d6202432e41ed97622d546288ec90d6a2fd47848b47007e075418f882d0cba07b44d7400b86420c7c01f8bb104c60754005825104aa28345fa8b5518a208742648ec90d6a1acc0f789ae84c72ec418e831f063630245928bcf16763fac12e8c4300662e242a7878d04ee0484131856c989306e40de88ba978313fc28a4b69931a2abc2248aa89657075c036865c8f2b1e545e04b1f9fb60d1a3cacb690f2a326c1c48c488f2b31242679021009208545954777898608540b18fb320651b8e15a82490b3617543718795163d1b8e37186eb0eed3bb677a8eed193914d619085350c6d05660ac8f308f571eac2fa4c2581d6292a3d5c7ab0e0219ca0b8c2c502e116e661285b89e6305540124a378bc210d22f3c15b146d17962f285e709750f3626583cc81f7004407d43c588da119c55e4363806a0f14236846906c51136234846708990f361a48f5d08d211ac2a883cc889b17c42264be18e220d4a1b0c46d08d213f41b043cf88da11ac5f0436380de0d8a1a2c039068a3d74234846b01920f3a0a2c04706a501ce75880730442051432e42578aba095a1b3c4fd06cd3cb601480629e571ad40b14f258e363aee35f81628137026c75d450583ae141278fc5850b0e135278dc31f0b5218da6d1cf1b04ee09b46d14f1b9b0609bc6ef47919f6e09722b6c4cd0f2115a644c88950af220da2b1c56d0ad218da2b0c5630ac218da17dc5e305f5169604d8f5e8b4716942d184ba9df30b3c77c4efd837a3bf278cc2db1f053bfe0de805f1dfb3dcc05c4ef980be3a3c7b48e9a9deb191c8054dd58c9a182269ac6150a8d323e690826f1a692e4e5c98dd483c70e240f145df894212c42ef4c11982227fa2efc5df191d3bbe0ed82349db33ea41554ed1837a19ca75dc5251f723aec1154ecf822e04ea765c51d1b511dfe3bf85468f5b14241b6428b8df61bdc37286eb0f5a0a2a75dc72f0dad012e02580489d43293451988d920c6290a718c6470c7a2a72707c4cf1c1d2a663208a988cc30b0433044d3805a134a515c4c914552f662d78bd881a70cf4069439988da0e620b3c46d02cd37ce6f98be88dc31b847634e2d951a260c21e8a8a9c0f04bc7b483249b9f11042238ace974b133c01d8ba49a37360c6c882091b69255e168895699d333a46e78215040e38b2282c5051e321e0a2a2c6471eca1512172c2e51ffe102a658ccbb041a32c2676c9d506ca27aa672cce51c62381c1038d1a99cb339466f820919d9339610a8ce49b5336a47ba4e93864a36a63c38da899d333a466d82091a293a2e69f82071a9139fe6588209197539ee69f820f1a65373e700820f1b9933ae0f384cf00763eb2672cdd1041e381a40dc0c91e59202e798881b0382202a668cdc9040a3374668820d19ad08166728213040a33aa672cce51a0137266e48217041608446e74e61986207f26e4ce1d1b92083c6f64e1d842a081c70e4e0f898e13047034dff898613242678e8699cb08246724dd984123b8a6e5c02f1d9d2b965728e1099eb37dc6e5820f19b1338e67a820919c52406480820f042a3712480cdd9040e383a319c02d1db207922b8c1dd0c6503862b880e0823b240408e4dfd85a6250a6f9c64720b937963248f6d1eed2a9e21e8aa69bc705046524c3f858230fa627c1b905a6327208ec11d189d0f6e06d83da9bc307040dc87e487d7050c21e83ea9b77133c8104da98c9215126c7c6471ed536160e0864b09023bb47b84901823a06e40d989008833174c0a1844308313586394875295df3fcc75d8fa28513190c57782889aaf141c1d0836c8eef1ddc3d6c18505dd0de60df8d5681bf0de406f87ad07160e1c73f473f8e7e271a088c1110dfd355e04184471de935466128b1e9a773a147ff4d258a1e17e250dc0950126286a0b8c0eb02e1335621d8984994f070424046338c6600921aec64b06b902ce059847c8113190c2cc808881c303841ef4bef97de01925f1c4ff0f6918ce31a863301b22f8a651ce751ab60e247324c9d8c920ca229cc4af096614e264ac43d14f5323e2c7860899170df46db4c878a1e3d62641cd8904de379254cc6430c8a2a62640c26d1b512cfe3228b3e823b)) (q (ReplayFast.packedGroup 6 0xd047ff889b0296222c1ca8873074e1d8c29288271e6e21121d3c75908f10e561d383af075a209c3e788931dea147c786410b908a0aec74d40238b260e540af8023076e1df2011c8950c72175404682e9096a008c0a5810b0fc615a413088370bee1b8c3d388410f2e16ec1638bcf10b5042e0a588950c7217541ca8141062a06bc08586e7104e1efc43987b7075e024c3e747b78f6e0eae1d5888a8f7f11b45f546e7821606bc44a83a7108a21cc414846d0dfe063c11c8c068b27023444c4395872a07b44374395811a057c23186e6811b22540468a2d133210dc1ca85930f7e090c11f885b03660b4479b87d1114e13b459f47bf872a02344cc8437145a08fc4054593872a02344cc843706822504516889510021fb432184790eaa1d5c3cb87810b260f0440245938fe613b42de8ef105a21fba1cac08d068225041ca87fa886710cc0324395811a28dc09e8b6b145a2254445886f0f9e190c1bc408d872a2fc40464395811a0e541d88872872b220c1ca8441011a0d6c1df833f090635ac04187ce872b0c343fd414b912a0d042c9408d9106222c046814b072a090442d4395872a3cda34fcb2510250e5621c886e82970ee4046c8930296220c44587fd072a1f3c1d7808d0a3a21ca046c7fd112a0d0404685938b32166c34f408d8bba11a418a875f011a1d443fd8ca7188d0e562ee8469062a225477a87510b2616641ca45939dea1d442348895068221fc7ff88410b360e563af851d0a3e2fe4439414b829621bc449839510e6220c44585dd08d20e9c3fe8315112a10e423c87590b261d8c28f88268b2716642cd88230b261efa1cac3950785052e1da887310de08e40a5851d0a4a20aa0a5c7fd1106222c21c814a98c73ad48194c578b3a2c1a628c0eb07d5311e185885a8fdf21143f74c439afa36641368d9e983304342c14c0b85920b545274bc5837e3d023e8c3410b32166c3e8489b88d611a444d482985a62f120f6c33f03d91efe1a087be828f051c7ad48238682208c7ff88288fe70d042cc859b0fe52fae2928bea85630ac46314c098c92151a603c0950f9d30060db805f15752fe61d3882697eb020c25c4bf1876e21ba5eec3bb0f9e26e4184885a979f0b5c191884500363cca5dbc1b10a652ec60d08636854b16a41524b97908a209a1eac46b08d20f5258ecb1d11412e2676683488a27131c2898ebf068d2bce5798064970706e41678c9c96d711544cc4a37867e0d0451b4af181262bb60df80b694b306fc7fc847c945b11444cc4a298c82025428e84ed1db5271e14b8200915f06fc2a248ab821a3d3a44ece7b042a3a2a422c23710b51f464228fff11391efe3df8fff0fa11ff63fe88ab0c8e22ba3fec6410c86229a3f9c7f31ffe1ff24ccc33f06824122499c51d1b1d148e7f9847f0a451df63fd844911151c6604185ee874f14dc19f80a7074d10be0a8842e8dcf0cfc1c980df10dd042e1a0810b021a1a7a357c0a71cd91a7e4208fff10fd19c683a8e8501ba040a330c50f0a8917ce5768b828bb3070c60c45419bf639a41388db88027004c008817702b9144631b842507bd136e1638af8893b327c1c48b6a892b10e42238998891f1114500410f9b46043a243c4cf15e10fce6ff8e0f1bf212f46fb43db8b0a161c25d40a18b520aaa04ec0a1013a0dc21e4c4c109b22b9a1e3c8ff1265092e267824a810f00d403680870d021a1c758870f043e123c76343559d9a248215fc2bf14510b967b18ef084fb06fc5fc42278be61df42a04225822e2e5a0fac5af17e1059e2ec88b8821f09f46fd40c5976e40e2031c1cd1d9d014e1248fef200e3e9a006c38919f200341c4800b181a0e2c72783831c960ddc0298e4d083a2ddc06d841d07b629641f984b10929014e1c48e511c92014c1c48e37071239440ea8e490052301c605806d00c60314066c047067a1c4432e83c9160d031635a81631bbd018e022820f09b213fc03681d7067a00a425e83c7145a127435786770ece0894361866b00c6019427981f7019a02bc4e3400d8712003467c8e491ca2014e5e78dde801b07a400681950326014a006c38919f20e2405f83770716393c243810f078639240238339072a00a40d68c071816059c0ea84db0d361c6c38886710cfe1d9c72884bd041e07dc0328f2d09e6042c03e80ad058219844e3800d0dce031434f4167871202fc1bb838b1c9e121c08783c31c92011c1ca8e1302ce07ec1008b8909a21b3c38c835482cf0e2405f83770716393c243810f0786384c0b3819303fe091426f8335054d059e1c48e49072a2e243678719207a3942087c3891c920e241c18e3709fe01b40eb8e51097a14ec01481ad180e0ce426b804705ca083c0fa84f1044a089c3b387110cba01cc583903d021e059a172c3890716393c72884bd0706392c1bb8e3709ae13fc29d848717621d9c3b784f109de144410b85b10bd6390422d8139066a10741724bb19d621c445d8903c979f3c94795903d1d622ec224ac49503552ec61c1838901362ec25c4c38917112ec64508e36971338dc11188a087bf158c1ef4b7780ee0e8c1b747ad88421eb20bac42302ea11725aac56514b310741ef452f812a06cc189846d193a418c37f852f14b12c3e2d48f1894b31bf43c086ff0e5e1a3c32481bd2006147404a84bd073a02dc27e807b0a2a3aa41b349c78216) (q (ReplayFast.packedGroup 6 0x90e3dd82ad003e0cb443282e520b60c9445681bd04861f62172c7bb065a219415680a10222088c37f86f70e5e3bdc2d2887b076a0ec41d38244803f1eec19682df05ca007a144c1dd03b634cc6a28d230512352a217c1dd03b6374470b8d951c6a0a2606382890eb50e760ee81db09923b2435a86b90db61dcc7628e0d15ca3632144c5531ec1007e3dd832d0222088c12281db03ba07d4050801f1a6637441de81db03ba371c17382ad073a10bc418885d10c206fc144826f026e35ea217c6450a0a1bfc39783a787660ee43e6842e873b1bd43e2401f83b60e7467287bb065a04441118245055a028400f84b303b60e9c1dc8371085e0e0c04d8e2710a61f2c10a85c50ce910be08887c9109e21a42928740874f1eec196811104460ecc12242e583b60e7467283bf076a090c3dd832d055a02840888a9905ca141437f86f70e5e3bdc1dd87cd0b4a21a2172c7bb065a0284088886310a616943698f6683d70e2470d40a181421eec19681eb0222088c1de824483d70efc050c1db03ba07ac0fa87bb065a0ab408880a110ba21841d3824310c6191c21787e10aae04347a78481041e0b92217c7bb065a028443083a70486218c32381110a3e076c0ee81eb055a045c58782ab10ca1654276877f0b790e9e3dd832d014221840ed81dd03d607d442e82ad02221f1404981bf074e2c3c4328643011212041078f40874f21843e281bf0222024c42e82ad0d161f82050c7bb065a044405081db03d60ab43d38b0f0f821bd404983a7085e22a23e0c1eb03b607743dd832d01421e9c08b82ab0b2a2c3c156820f0dea06f46c28b3f11511e9e1568557064a1bfc34787a71b0a1f923d3c1110dea017c33a46f59b0a1f52050c1eb0f760cb4156811104861f04173855701420c9408286fd0f0236143f288a50f4e083c37a47cf82060c3a3e6c11107160e0c1b28fb910ed1f0612181db03d61eec1568b0f1b0a2294454905b09da2d1a3dfc44920bd07ae08881eb107d1eee0ed8cd08f6f24046718cd28f4f06e4703477d865a0b7239fc03f178608345d6419f833e2ec2050c1dd03b602821d7c2d1075d17e631f85f88deb147c604436386fa0d8a306c1c11dd908163068204809b1914026406385ae018a373c1c118911a7e3258e308147006c111811101451a0e0da8b5c809b0b4c0264171837205c2306c2111c3917160de86890d1a3bdc37e87990c1a0ca2058c05f016116ee0da8f0a8887110c7fa45579bc221840dd87e08a0b07740ed8673064e3dc40dc82ad102e14143f244b5806a2e02088c111104a155c25a823710c1141615b8f33108512d61898111104a12d42ab887708da08e43ea8095037a08ec45286491eea1bfc37b86fd0d1e1cbc3c08505102d164e11d83c28aaf209411c85568ab713b42a345578aae216411b88248aaf209425a85570f9a025443845578b26223c3e68f710dfa1e0437f872f0d1e1bdc32581c10626119c4088505104a12d44384505817207740ed851d092e400c7be8f790a8e0ce425e84e5041e24046e385050aae156c3af4593847620922c4c63f1da104461db81108ad306f464e433f85a213b419f4111904a21b41de8110873b076c0c0c89d1cfe32ba088c237077e12cc25a801f06e204441868181073a220443888970a3a3c3a1cec45301bd06063eb887910c62074458883b012a18fc1618eff080a1f9a088c4b3003e0dc408887d710f2218c4018095037a020c05b8f8b0d12183431f872b11620e742b4835b11450446259801f06e204442b481810f961f6c3dd87c50a3a143c7c4418183021fdc40387f50a1e0d060de8eca8303020c0d883410a3a0254496818110cd0d0643e8f9d10a504461a083030b26044404181b10b1221f443a894f10a5164e3e587db0fa61bd43dd43418b261f2c3e987bb0f8a1f0422083410e7e3dd22c9c111010606c42c4887510a6211c22086491bc5162628e8095125a02dc42f8fbb0d1104463fb87ff0fea147404a835b037a04447ba456988a2037a26dc2cf1dfd12d605385371ddd03d625b84a701e912962238f36825306dc02f812888f3129c25b8590885f191477e43af89da070428e833e875b16fc2e28636875700e4064868306910e9e3258efc872b06d40d981b111c90d060d981b10f8902ce0da8447010602ca19fc64920c1008e32390168037008c201888b1b0a211442d801b10260cb466841ed8d1a1bf4192414b8626050c793408d8b520aa2011c023029602345b583ad03da220c3fd843d111507b61d681ed11150c160178af283db02345ee814a80470eb40a58023112a0c14185882f109a136c42d408d811a21ba0a5c08d0046225419f834110de052c42588990bce18e444184690ba60e9c0f68873072a0eaa0f6c1ed075b02345f841ed874e22641a0833f0046212c2f388830ba611a444a86390296222c21d81ed0ea21d74380875f0a4a209c34f8844874f0c4c18c8b9683db190c23c408d8046212c046830311310236011884b06820cfc2f385eb06ee07b422d80de8047023425a84a50b12008c2b4833f02172ba46b88e81070635a2011c86f076e042c01187fa8217222c085842f0b262254437888308760eb442086e3106d042e4378437112a164c31c85d5062a115c1d6814b11162104233839510e60e9c37f87630a4a042c41343ad912a164c31c85d5062a) (ReplayFast.packedGroup 6 0x36ea06bc7a1005a01141038064804f009c06b8c39175e09dc2d040d7804e035c60280530f2a069c317847108ea159c024804b03d20aa412f801d175e181c104906b09420dd46138c3518560dec6dd40d781ae09ac0138baf01ae038c12380530f2a358c07840d78e060014029879520d2091c2d182a6804f12640138049041a012a013c59505c6035424c82cb00a61e542a7817d00a61e54237847108be117408085eb06ee009c06b454f84e6084459c40d7979a2ed406b878e8933014c3ca846f08e2153c2ca82e301aa12645dc817d01fa11740808b0502420ddc013804720362ed224cc54f0b2a09cc029879502fa11bc238845d06ee36ec62d42e385c61264611454f8096153c02987950b2a181c237847108be1c0c0af8271168a00c45e48bb503c62e9a2cac595179a09d45bf459584e209cc5cf454f855a18bc311854f0b9a014c3ca82ad0c5e069c0f482a90a9e0b8c23784711e4204842ca8bab1fd605f4181845e8b2b0ab431781a703d20aa41398c2316723fac022802d05d201946558b7b180619dc75890388a9f014c83487948a4b09bc7a1449984e62eaa171c26904ca2f32153c00516890a1e238847301e23f1c2928b94843b15442a9821d177d035e2a7855101ae2efa10ed06f1755014e10e804b00920a2c029846f08e20a1a145c1e90e72083c582428792ce27ec21e89f8843b188c31584370c12014c83d805308de11c410e904f1335087623784710931068601b8dd880a710dc2378473033206842388053159e2b24183830d02fe29245458ad501c607044fc82c3183a1bec34e8c1912920b8c0e08599050d014e21b846f03320684029821d061a0c04183817f14ea2944549828b05862802145ca9308e62b34528864b0bba07041458a65034e18bc74d86f70dd63ba412382a70b4a0aaa10ec30d15b5014e21b846f08e606640d0843b15960c04183817f14e2292c54680e30b2a014c531821d01c6168423785a5149508760d3846f0c5e0aac1238ee90dde1bac36f86f7043a3fa456c8b0f1295169607181e9051e012c0028b450b472dec1368b4c8b4300145a9459588de0b0c4fd428b8b420abc124828b065115c664a897e8aaf29ec21d8a828a63043480b4525992209dc5df40f181e22e7c5bf826d170d03c60788c2304d62f32282caa71319019e022804700cd12fe25f84c3179913de2a88553188a41bc60644f58d2a1cfa273cc8304ee320226ac44506c912ee583821718c512de2228f36896709dc6d044a78bc22dd2246c63b0a1e409a221c68117010f4e0b1802d0d6a1af435b8ea30cfa198c0fb827f07a50b860a1844283eb07d417044798c8e151a1cec093073910be2878e92880306fc049864708ce147c398872b0db21a443a8877b1e2208ac05c80b708fa409c2a3804500520e2c27f84bd041e14543b787751d623a8c33e8685207207dc0328b8102821aa21f0c44717e90f6e5e08ea917b50f4e279820300c90e9e00a8810825f062c097439d837e3d521cbc0c907a50bde17b830e85cb18b431085cc856302e405b8047005201bc032867b01150a362228660851313dc24684f4850f0b1c6a887928037006c1ed4257803617920acc01b02b1053600d814c8487006c2d141db80363c7a0e8c01b0ae1048e00d84d4818f006c29840c580361ec2050c01b1e69016600d8ee0804b006c0124021803612ea00fcc8f1a85005605087bb065a007c13f801505be008423c8303109100860ed83970b8e1704156802108f20c343fc402185d200fc0af830f0bfa18dc28b8859022206cc19287410df61bdc3728ef70b4a08ac0c5828704921ef41da8834802b007c13f87bb065a0b7c00f827f0f760cb415680a100b20054121877d10621fc40d983250df61b9414683ff1071005602c87bb065a0ab405080c50042076c00a810110621fc46ca8d971af6348c6c681b31d920c9435a86b90dfe3ac43b986a520722ff479d40c58042005408081d080b3007c3dd80a1061a03141218058818b09fc3be832d055a20c441e863f064e1bec372828d080220e202cc7bb003e09fc3be832d014207740ed8405110e216402c8dd11c2e09b471a4059814207440be87bb003e09fc3be830d02be04440ee81db0e8a1bec36f86e50562016412b85f10802227a02cc01f0f760ab405081db1ba6352c2738e111c5e077c1c580c4803f007c3dd805905b620fa02cc01f014207740ed80591ba2385c0918d9504d6031c217405983b60284010801500b20a2407f8d22851302840ed81dd1a8a34cc00f80e304d6031c1444059803e1eec02c85c90142008400a824301fe074212bce1504da3732121c1dd03b6090c6e9826b1c31090e0ee81db04ee2c320e8c1dd03b62f446bd41238042005407f4059803e008400a80c701fe0162063c5c90f75016605087bb003e04441968831055a1f740dc83250dee3bdc2d288350df61b240ed81dd0efa07d43dc85b100b200cc76486b50db61c7481880c704ae40ac25b802103b638ac71483e1083a0da4717838b1065031e76486bd0d0a00cc08881dd03b60034706839d0622147c3a040598f760ab405081dd03a2076c6e28dc71af6374c10c806d0062031c02c86670245007e00f82e5048602840ed81dd1a8a34cc25b84a7149e09b42c78d4a85cb007c05081db03ba12dc2538dd11c2e293c136858f1c69))))) (q (q (q (ReplayFast.packedGroup 6 0x78e01a81e28adf15bc336402783d2009a34dc63b044d144e0178b1e829711a40a5449b89fe144a066c49b019901ce0eb8072813306e404c468b8d161a6c4cd404d921627544f689e712c601344d9474182823fd239fc73f126e28d416489da8e7f1cfc16282c3121d1cfe48e82cf13751bbe541844912fd16b62d686ee871b0e346b0847c8e731ce439f82c70c9627b239fc9d505962a0239cc9b30c9628c2398c36d06de12a4381c01703fd1bd64ff89d905a624322d6c5ad059e0b5454d46ef93b6281c169890e8dc727ac57c89d48db70374003407580ea243236cc6d9070a0e1c5b846d9992e0e245b242b7859e0adc49346d39866002c1c48b4e8d77277c4e089cb13c21b8c4d846b999fa0e2468146b7956e2be4540469b88962b6a34bc9c5141226ec50386e313a51a560dd892e8cf7111433d46918d2232dc1bd8cbc8d230e241be8d128d1711dc7fe8b68824f014c093467d888a111c4c5467b8c7a3d5c6094675888a2a4a336c2f504b9199e03c836e8cc301440ff464b85860b44527463784962c847994633a02a0f7429a462f83d207f4013c03f004d12fe77d84be8beb18fc2fa8f9f1fd118ae70d820f19f9188e80289668c4333fc73782151bd5179653c8d85155114165548495892a14122e3cc6712cd17164ed8a0713a625a43228de28b83302c2e082c3059624ea2e0ca4f05aa0b4448b43d787ae040a2dec31d000d069e49481a6857700ec26c8209057516ce24f8f488b5b255c49b45a5941236144f045a3949e26c44dd8afb12050afe4f58d8513a9069e0d38a4f05a20afa2d0c90b13d627b457d89d48b2b06dc461402180423e3a2bfc0210555065e0cb81a5027515f64e985d51411158e32085bc8ac31a840878b010e45153e2248cd48a6b17a45b7452584c6043a288c0d71acd14065f6894c89ef007405444ef80a207ea0e2c1c502fd137e31382f5055506ae0d580de885317fc21444d39be237741378d80897f05dc06f43e79bde0f9c6d744998c9a0292100c027040111d614b800888e711244b940b3830e02ca238ce5304d636da172c1bb1169006e00d82e488df035c218c0531acd10a630280088837322c6de44139a5234bc1bd8d2a804316b42d58020881f142400443e784d6391a1efc5c10b8e00221d6c5c30b9600221d5c131026a001a1cbc4df138d0d2e313861d0b990a1e06a828681e3130c0788bba85771304573414d829a001a153c8b711b203ac460428b80f2001a143c06704bd0576284837482af10a40cf41538bc20572012c15702a60092125c31f022e001a028c051009e001a10ecf3317b20f7207fc01d01fd079e13b8cea83570dc41b785090861069e49489af149e0aec4d84005800a0eb20d0c0050f2106660028510824f00141ef40bb800a02ea092c005208503be002853481b700142d940d7800a158a065c0050ac102960028f1a812f00143ce4067800a3eda029c00501b5012e00280a4809300143cf4027800a3b9a004c0050c6d001e0d58005800e2bfc0038b1b009200240028b39099a009c59a838908350126003800900662bfa002c0070096038c0028afe800f0124013800700120844125404988e211bc04b80530f2a116c2f58067000e0024108802d004e316c27b84cd03ca1aec3bc857f0b6e012204bc007001208440138377174a019c01680530f2a11bc2388c5b099a079435e868507222d6462a8c41072e01bc280808a80cf002406580e3009200140338b58809706640d38007055a04ec00480271e42012402587030b62025c0d040cb80a61e5400380090422009c237847101962e941bb81d8819700240038b8b024e035a004cb05000e0a9c09380cb0091001e0038bb5000e2c141458027001216c42e48bcd043a372a004c007051601240048b7f08de11cc82280ca800f079c14381e7005a0a2c013800700921c0c04b8215026e0494790400783ce0d2c5ac8c5506ee00b4013846f08e63b2435e86970d0a0eac0af80010116001c077812100be102c2d88049012e3b8a1d5c37700a61e54237847107ce0e5e0138ec90d721dcc2648bc117ed0d2e029879508de11c422d830d08b9079e58d8aff004e0d2c38786bf03cd0d2e3d28b34824b16c477140cb804e2ed4260881b177e41548378bcd024a2eaa033c4cf004e019c10a86330156133c013846f08ea025c10a84d3174a1adc1bb866301950cf635b866317750a2e5d78b15050e309a06bc0270092012c06b84d2850f009c125821500910496265852481e31dac38687a280d30d94519402b8956163a013c02700a61e54015803782fa3f82015c499050e165401b8bcd16fe00ac02484bf0b622ed404b80c915d60874029879508de11c451387050e161c1c38887330ef2198c1cb83d10afa13bc2f585d30c76117c22d815f07560e445828bbd207a04942098398805700dc5828b7f09320a1c5e6821d0b2a03c4013846f08e60cb42498ba300564114145402b83aa00ac02380c9067a11c423a86770cfe1c44399865d0e1e1a6c1cb806906be2ef41b78bc906ee0d2c5da428b8b2a00dc5bf8b050056011c032828b009100de01b82770e0500de24c854f173e0124513870f0e0e19fc3318b390b2a025c24c8b9f006e11bc23982150cda103c2c54595977212645c7827718e5153e24c8c5b04ee2e2a24cc02700a6358c3ca42e38712) (ReplayFast.packedGroup 6 0x1f3a408c97d088e29522f6cd1d199609dc66e45719c0636fc1358e58897f11dc2b88447097d14f629e85ec85cb1b9c17248038dce200c0db88e4901728144f5850f14111f560d787d4900f26c479b89ba900b079c66148038dce0b9449b454f8a9e31f23dcc1bf0f7120066868d07070632d23fdc43b1515155e2ab84450ff50b960df82e48fff29343d38a4288c31184187437988ce11ac2368ac2816702cc1bc47fd881216323fdc55708722a5a3fcc445089625e23fbc1bf07191fd6518836514791fce5258a3b088a29420d6c1ad1a2a084c66d44bf930e10e44c243d389860f4a1ebc377097d05560aa83d68fe310dc06f43d3841e0f4a351c1b10d450896112813a8c47188c52547ef837612023f6c06d1702245410f47d395222be456c41bb83761f4a3f3cd6f03fe334238cc4470e311de60df8c168ddf02540d880831dbd1aee324832909b61bec0c58778863b32bc6568277197d098e35d82631e010bde187831d05ed0cbe197865a85ef001c17b800889ef256404189a6820335bc04b84f7020119f620182e68197032c2c745618cfa1bba292c5250ac11f9616f840905b907d60fa840a8fc728044fd89d91f22259a3d0c1e903f600fc3d08d6e85f30a4414982f9033e001a3f0cd1d040e38ca3e6c215041233ba3cec20919851e4611f82e681ff004407f478d99ce08246854787923628cc57d8a4a85f3001c17c879c8da726744c188c10682264235dc2631e05188e528843b1491097e12f8c9c8a0b188c4fd4495892a1e44282468b93ae06ec49946258d162da22f1ca3315f2292a293cdfb1a1e081c712449b837e3e9221acce11c12083c6e9425f8f0e150a06ec0dd04bd0f9e65782171a7d095e1be83891d21049e08f85af024e3ffa0a9c1fd004e178c0a94021893e12a425582b90041054e0f4803f03fa07ec2778027002e00640a9421d9e2634341c58cb4835b084410b8e008357095c21a401b8356102400d41ab803606ac0e18241035a069c18f8f331f063b3c30f862d01ee0c0406d41ad83560c3466881ab035a14ec0be858d043a0aee608878d149d087673c8e691cee38846f88e73070a0aea0d6ccd10356006c18683e7086e070c767830104821aec1b284830d2d06ae29383b300360ef41dc82410c4a0f0411d8303034e1ce47998f830b5608745908261057200747678cd1035606b43d8843708f636143ab86d30d1a126a312ccd104820ee4312834909061c1a369c96101062332312c9d515f23b5a293c3bd0da512de25b89e4893726947d588cc87cf070c0c8817e850f0c7480a878281e312a4817401b877a006a046c3f10331006e00d87cd01e21954046420b803202a406c401b81e2195400d808d854a02342d4811b0b9a41d417a854b0149006e66880f10caa14ec369801b04820c0c0ab87e10a4e0d2431282871ea606841f3878f021e126c10546d399a21b4c12084b68da733441dc89e48a4f0d242df85fb0da6002200dc3a70a4e14a400d47e187721b8a3d5c63f0f551f761c48d088faf233457c88d28d731ae465945a3806a13fc60740f184821704668853b0fba0d2478b8f530b461f5c078820b071237a413b8daa8fbb334412083b90b4113c65048af913c10d262788349070e0e2473843499aba0e146ac420b84160d223edca7d1bfa2ada078ce6b1cea399c68180f11bdd1f664ec836513f51f5e73c8e3f1cd2341424d8d5e8fab06c445d47d3837e06d4459434999460d246aa47d19cca33f410a8de88f9b090403a47b988f62974576900d012626a2383c96713b227ec63383648cc327ac4ea896313d210f41b244f19cce398c1c58d5486931eec3dc83490e0e198c27884d90cc2351a3e5c2a500e91f2611d81fe8f8b341413b8cc68f8326cc4e6896313de11fc4f544618a6a11823d8ca0713b60b1c4dd46618712387a218c0270cc10fd61fa84308c57271450382b5137514de3038462846b32cc6ad82151a6d082e651820b0c561ae41c4820f1c3d049e0938006814f14dc053823484171ec46588217041635223dec05f11d9018601780608f7713042638e748f7300bc01c8cc68f63356c659820f1a8d1e9e02f81b7145115e62bc8ada8f47243416289d8850f335c682826d04ee33dc1438cc68f4305cc028432b8e020caa3cfc51f1b1d1e7606c82608f1f310c3c7826b04ee38e23cac74f05551e4e6bc8b991a811e466e7899a8db7056433344b79402276425b89fa82f705ec0bb800685470c7c06c82a28caf098462580da81b3036436d46518cae19442c6441b8836243a312c6310c4a1732341c0eb0d051e3e5c98dda8837106c47d45079b5a37b41358e448837240c483847f1221104e209841b07060e246d8425d8a0e09723c1c40f06d9055e4d88af91375049e0ab81268b7b0b3c48d425d92320b3c51840dd81ba03642de825c8eff103c1b947478c9a173237aca3312360b3c4da450785920b0c49740cb9896032a207c507081d05760ae8747014901a60348a4a81df141c28483ac809703bc585804a8b83170437a477b89320b723bcc69d02511dd616182c9078d1dbe5a7838918650af63088fa0856f276457c89fa80eb01d415b8a5b057a0f1a3b5ca5f1576285a35bc4ed0d6d1d6e55689e509da2aaa1a6c4c106991d163c18eab17b50d361a68348829706cc0a5449b8712126a336c4c91781)) (q (ReplayFast.packedGroup 6 0x24b4521400b801611da06ec00b01b90be600582f880b3002c02c41978016065a033c00b00cd11d60058474824f002c093410180160402046c00b011910c6005843089eb002c28844ef80161dfa06cc00b01b105ee005817a81df002c077440f8016103a264c00b0f0510a600584288757002c1d54201801608021efc00b07bd0eb600583ac893b002c277405180160142002c00b000906660058198824b002c09240db8016036a04bc00b012d014e00580528093002c024400980160022003c00b000d11be005846e81af359c0058c4b01ad10ae13282711b4d055600e8fcf0b1e05541ba43d384e61482105c00b0cae00741054321949e26d43ff88d8863f00447574221837a147404a82210ad10c6e64e8e9b1569053600581c302990c1649f80eb14750a2e595844284371ef44f5420386260c64508416789b21322030c06f09fa3c1201fc5b50b05002e0308b2d0ada0184005803f160608241718b3080c315b410180150156002c10d828b02ce0182101c00b04360a2c1908167807e083c26c8045063e0c6c1e98bc70712059c101830487a700fc26c804506360f4a145c03f1786081c24e8dba80c300fc27a800b063e0c6c030890505150c8601f81e906420c6c2154061808a00bc26084d900c1156e2fd8601004d154e2a9869288ef0a5427743118c8e050434142578a3e08aa0f1c6410ab5059632f81e3176e0c42061c06d098e0cdc27f816502c200a43da8c0f068e144c31d8705015a3ac4450851f0a8e1e140c780c300862caa042c567010906a60d4837b070635920d4c2571ad902760d4809c81a307342b5404f809e0342172c80308ee0b92257c1b50fa910ee0e08477023a00543bc408d811a1442010c4af0041105e2e9843b082d0c5e18b86390b36186a1fac1bf1f2e0fd2292c2771d1114866e08dc31b1636e469882e3042a333a1e4c045005e131c45c820f09b21c141e48af5060a059c751853f036e30fc0fb44fb802a1e42270c04717ce2c1a266c5d308763d62264c20f1d6607da261ca39061a25c2256c30914a109562eb82551fb902ee05d8a3c892b23cc79b88e287db2cec256428b807e2eb4589821b0a41079600a82e683a300541e081e512110376033829105160742033c06701b900ce019831087c70f8c1ee433d92ce03ac4da41e593ba1a2c4ed413b8c4e187c013813a82b315442c0402d899a00b4139821103c901ae67d833d1cb6379c6108c1f1aa6395c0b186b50e22085401684c303a60ce426b80470e5a1ddc22e903d160e02bc05686410a3a1664086806b0f0a1d8c80184fb001a1acc2e8815880d71cec0c7806b07d90cf672d8de719f6395c2618215067a058a22ec4c3042a011c0a9442f8b521d1a02cc009000a3f3c02c442b8036091220ac6af0b250fd605b8aed10050f5e373832886b70114103815285ff23fc5558a9f155a23ac3d389e4847b147411e42f987ea001a151c01505b9037617c80dc84bb0d6c7b7425b837216641698c1484a318ec287900284971474217423d812a06dc1698c4f04433a4c37f868f0e5e2c2405b41cb84ba275448582c51365071627f8220834f1f2c2e041a585923a3a0d0c1a114fa06e44a141a183821a520cbc009052606820a9c02d17dd04ee14b81fc822b027c10a85f282270e1c3c9409d881e0272030caf709e500560308015022605f40af80ab00162c5c10d856d0db20942089c409002a01840d281531d6d032e5268a510a1e28ea05dcf37146101862048061017a005407c81cb017501861df8197002a06440e281cb0276044c76780ab1e2e018417f823d04b6032c2924061802a072c09d8191038a3c5c1318ecf024202ac0d3824b022a0182125ccd1056d065e05e8015076a0eec1df81cb047e0b7c12583d70bc905662648ed31455054e18f831b05bd03d63918679042a083c5888434802b005401f81e902a6065c1dd800b0c6218d4270831f06420c6c20484050fce069c3b780f482a7005418f831b08120b7a065cecf032213ba04fc691100100561dd83b5047e072c11c809f07fe102420280cb02a6005466881ad092a18cc0ac8ecf00421f9a0acc4ef0f4206420a9c0f5069220743d840f58e721b8a065c1cb0472027c20283c108c60c0c30285ff017a032c0a9802710223b3a065ccd108560a8c32b8f32813f02f4092823f04720ed41dd83c1026e0ab42048405007a105422e858d0c0617f406582df01ea31e40048297013e056436d849501be33a4371445d882a08fc1dd81370812101416f83f3055a04841e080ab056e1794350806110260a3c0c0441587820fcc05e823f04720ed41dd8133026e0ab420281cb024202ac22e84630c0e1054413806180c2178a413c4630c0a0c0c32b4825924a158a215c9fb13b2270c61689b4833f084c1088d0a80f30e8403c842b033d208e0378366903b36144ec40e181c23b02350c81d056d139e2738e5d1c1609ac6e14061821e1c8c03086a0903b2ca427687d28c4301e41b841ad835a1882215c42b06e520466b781fe8a4b334429289b48057127c01547f98bc210b223ac22f08e918de06f85e480c3011c030456b85ae3ccc7c1856b0c6d11ce23987f9102111ce520847314790186030802f16f9206e211866684af095c1c18e7c902f204c6b28d77070a35ca409c8131d0e0e1c74a481387160e2474147cfa02a) (q (ReplayFast.packedGroup 6 0x2acc55881510bb205fc0e385bd07fa2adc3ed8c14807300b40ec83c5076610dc0af82a1006e00b42b986190c26119c22c8039019e2ad455c808518fe1a6c2608362810b00dc150803508da11ac263836106c61c14597838518b900e622c83c5076610dc0af803f006e0a8401a846d08d6107401c84c707120d843828711165e000c1a98b8d068a318201cc03f054200b42b986190c26183c2338b9b18da00e456b822715b500fe1508037007e021406a8467155200fc1c9811908ae0d0c08c8455086e0354071802d0ae6184c23681890306183c233816d0d4a1ea42fb83a9158d0466234846701aa11b4562803f0752033c55940d5876200fc23683b7153e033e1508037010b0df41c48c7e807f00fc042840501f90216016803f061a100c2c6403f88da119c55e8085070e033c01f802d08d2119c1d083a301aa046481b8fff14cd046606780e3005a15cc30b8183031a183c233836914be3ffc7608425084e00141d582ad156e1e6c4a140d587460e840428387005a035481b8425084e0da4071802d0ae6060c3078467000a0eac55b8c3f128503560428387019e038c01685730306183c23380d506d204641fb85a7156e30fc1ff8942823302141c3846701c6033c01685730306183c08c8943187e0ff455b40d5810a0e1c234846707522aca067c46908d6119c1bc8ab106d22b82042c0d507620e440ba80d507460e8404280e30756033c016857308d2060c30784671566250c52f8421187e001455b40cf805a3c8c01f82a1006e0e246368c8d1836033c39a8713028a2cca06ac483078902160168f23010a3ffc01b846d08d211ac560837908a60d42042c02d1e463ffc1c8803708d6119c1d883b5156223dc041817d134100fe016846b08ce1b1c01f83911e460f2c008808507623ffc565408586e21284042403f805a1b1c83b83f10022159c1ea8d750b5e00fc06a83b7079903561e2803f805a1b1c2b3907707e200441ea8d750b5e0354071818d0c1e119c1d483a107620ffc1fe81990b1a194c2d68387128600fc2de4387854200dc1c4838719310f56234846b08ce40541ea83b107b10fc683b83010e490f667ff8ae087ab00b4236846908d6119c1ba8ac515820fec7e743cf82f2001a1e6c3710ca2103a1c2c00317c10dee01b82a1006a197a1aac08311f10d46236846b076e0efc1d889931542020c477434388da119c1db83a913290a8661e8c4d079e1c6c35f868b163100de5ab8037167a2d6c57e802f028a1c6c33f82a1024204dc2c58b5104222d0a150cb6d005a0d0c1bb8b73070a2d9c5ad8afd028a1c5c3348483098e00dc59e82a116c20d442058fff0d8e2d2c067c55d019e0f521a8c02d08d616c42e484bb16a10d0e57e8b6d11721c14388814516b50a86241802d0aca2d6c1e787150e422dcc1508b5f16aa10741ec801d08b60fc430084ee806f00dc57e403986f6289a01bcb5b16ae05143888705144e2db2016c35116ae0d54265802d06a22dcc5b38385089a1d2c3858342805b00dc1a88b57005a2cf41a8803906aa2d6c3028b6c805b0d445b98b43079a2d84241849116be0a8439386bf0059124620e8f14879b0d443188354806f0d441bb839116e62d5c5af82a10e3a1c144908b42805b0d441aa803716a200b457e435186a2314c32b8ca086a30d54262846d08d211ac2338683189a00d41e6838906c20d8c63487050e1231ec388877306a212443d78c93083a0e4431a86328d07195c58c86830d17058c5d946838d6a1c441e78c3c8cbf0dec1b04657879a0d5401a86570c0a31b232bc4cb06c600d41c483610e0a1c2c388874b079e317432b844d18c9195e2348467083a120c1c88ab28c6b0ec4559463388da2a7a1e6c355006a0f3464683610e0a1c4463083cf191118c61e6802f15f9186e1d48abc8c0b1ecc1bdcecd079d0d56654835517950d862638bd286ab2cdc62c8b79071231c41aa814588da11ac0a242a186f60d8214cc2a10532006a2dec46d14ee119c1d88a7c83df01d40f785c08adb0c1c12245639bd20e246f7439799fa36ec66b404b872e012a185cd191c0a117474641b78ad2317c24b40898112158c4898a0f059226aa044c61b143e02243028a110ada235c2b18913036e0ff450e830b08f61d5434e85bd1f010c2e318896d0ac6244c50e810d0ada235c1858a250b7a2fea318c4490612289230dc4030111181630d83b1077a28643028a208c37287c318861b143918c62b685631226235c0868ef91355186e1fe80888c0b15b446b8221076e28522b1c4090113158c5088241011116f602f89aa8ac702242b183bd143d158e2b185bd142a13541b28a25088e0c344b645bd877202222b1ca2313560b2c50740899442288c04489130c0a244c2de8a1f0ada235c77a87570f021d543cb8a23135613b40f186150ac5181616a89aa8b7b16f41d88a188b7b15b446b8a230f4e26aa044c405143e288c51089ab09da15b446b81bf141e0b2c04483ff143915b611c856d0b7a005448982cf077e2be450f454986b215222ffc94b184a266a2dec239135516d616185bc838307040dc894a8b2700242f084c88adb08fc2b6458f8c761a9a028c051040116065268b2315b915b611c8a1089a70ec44f844b38bfa0022136c4d304da1484135806a84db09b4259456b82c6375a288c28f0add11de46c8a4d1466) (ReplayFast.packedGroup 6 0x23d40df900f06561d721b4c1ed13f90d8659289fc859f08fc5478361077600dc16783bf06e90d861b48a4d002a0d821b4c369047e2a3a1b4c99d077600dc1df835d15ad0d863ba89fc859f2a3c00a894d058a29320f6c2cf06c200dc0f6899d06d20dd656b84d506e70c3456f436983da267447a82cf037a0c3456f863f06521bfc347836907622afa0f6c361006e23d404181ec86c30ddc191836086d3017c0de8ec283db0b3c47a81bd03da23d402f80b486c323d402f8a8f059e00dc0de83b715ae3a6c37f868f075223d47618abe8163024c05842a583d2091c152433581463ada17fc60b0c22151a168c03f061d09f615d83610a4108ce45e88d3089223520e7c335039d06ee119837080e312bc0dd859480b303f4153802e806f2794038893f14761dd401b8aa904fa0b44475805f04822aac323805911562ab41fe8aa485a308fc13ec5e5006f2794038893f04fa29e41df88eb006e0ef4555403780be06e401b427d85a20ef4201827c806f2e0c37f868f1d8600da168c3bf11d509f6055807107620bfa038c07114f2101413e8aaf155218f41208237011200544758aa9037e27945558fa5060e3fcc4c6427d80e20c2453c426d846e0222038c01511d610241368071077a2aac3ad9063006d09ce05185d880e32aa42048aad002a23ac0de826d00e21bfc3ac827c84db27941688aac84cf14743238ff082fb05042ea817c84230f9c1098211197501ae136806b04e6099a1b1c7e108690d8619e88fe86a325dc5178a5101060d420b9c2d109da0cfc19486150b7103060b9830d018108761d8836081830d8c0608405043a276446884030b820ef44fe822109a50d8e183817286c308844fa421d86ee0efc0b241738262259c2258a00826304c44fd8967080a24341fc89f7021a100c18489ff13b2191461789b482630ddc2e340f98f323f5c11440f78bf6117a062c21d19721f7468b40a3860e070c07c80f7060205cc09b80a302620a82051c19d01460314010849c82e705cc1dc830d080a04dc66884b682e7005407b80f9048a05cc05183aa84030804154430b86163a5a134c3890791066e16782688017066c0054275867213820c1c53f030509a60dc86ba834f0ab40d34079881e01e2133c26904ea35fa035c52100d6099c13642bd857a36a20b3c4bd02cd0d562228c8686a70c1c20d424d9f1602d40c38091011e3ab41789011043e09347ea4305931a03f418241ab8952103c0d54305860a00ba1a8c50f0b1d0ae613a82731b11080679985ab057104062fe8603040211d40ae400f801e0402113c22712a633640148d38869714b4294852b0e0631ba1a2c3ff07fa0b9a16ac2d50d650d0e2ea8fec865f12ac25181ff0afd0c5e0a08fec80c300a425e806085f3156c2d942f581fa140c01742f388760e544c342e981fa00ba16ac5970ba215d431c808515c50a860b983ce853f020c81142318b960cba06dc00905ea036a0b2c9e50183123c4fd403b8ef60b9a017ccc71b0236ac0178d271b3636bc1c4803a805f36ac267802f066e349c6cd8daf00da0e24171836114a6144c38280571d622cac81c80c105d2093483a8da08077294c2908d811b5600ec136824712421c3c38486870ee619b42f881651a4d01462b782f300a1089e01a802f007632ba0eec1dd01b21f120eeccd70ec233020ecc08311f9071e50589c9056a26f20ccc5cd069616a4317418f81ea178a0c6c54b0011055669c8d2904d6353206cc27107a5031e2c38585018e126202cc64300be0b547fd818b1fed01366d98db7071634a200cc019031a159c5908607047e063c05f80bd000e047c14f8ba9007e040c1df83bb1aae18da00cc567060609840aa86070ce20c24186818d0c0617f400c819901b22ddc06f8059014a00fc0cb85af053a334402640598a960e94118820a8033159c181826102aa006400e86070ce20c2430185fd03ba01640e38245080a10520e3c54b0476065c0ae801a8333122c0e7418f817e02f406c405986e6355c250805882ab05540c6c303174105561d4860707260c0c30386030ace0984338815482bb009c0ff4155803a0dd40ae84a102a9062652e8ef481430e9c050411184460444063414f8022053a025c04b086100b60168316818700b40614183805a14f20bec02d1dd505d60168fbc82d300b475c4151805a1aa20a6c02d2049051601686aa824f00b43564119805a063a06ac02d0cdd033e0168764810b00b43af403f8c0612ca01cc117029900b601c8483005900e6016846d07620edc1c38a9e806f0ec454f402d88d2119c01c802d134611b4562803707520ed41aa8ab2805b11b4233861b007e00e429b802c807f00e401b803f0782033c1d9846d08ce2654551808311e100fe01f83b5078900fe01f80d5007202141a140d58072119c1c38085131d00fe06a8039006e0a8401a802d08ce131c1c480cf0786263c55a88ed06c20d8c3828711007e0d140b48c8518ee1594212842707420e8c199833105f2002201fc46b08ce2ac401c803f03062e445c683a107460c2417e8333046e0cc40a287c1024e1daa06ac039007e186423380cf070e263c55a85bd010a046406a8b8c823300dc30c816918ca03561bd8de4810b00fc0428036819f0e4c1b483c4810b2e6c0b48c9880730f141d4803f005a15cc30b8469030611ac2338039070e)))) (q (q (ReplayFast.packedGroup 6 0xbd403a8365086e0d2203ac01507760c12025c03b0b0a161c04e8111002a0c3411f83bf0096006403a862d186213740d3409d8076193400a830d047e0efc2df80090bc203dc02583b50776132406f81ca8097092457c824a8077005401d823f0b8200ec156842f002a00ec11f807480770ed41dd813103b608fc00a830d060600ec1b280bb023a0794326824d054616a42c984c9013a119463784230022005c07d8629047e0a8c05f804b01ba03d451941e583b600ec11f81e5049902ee11f83bf002a0f0449f80bb1319093600a8365047e092201dc30d026208fc00a843708ca3cbc2c9861d00760d2400a8304826304c401b40bb86ca02ec53f831114d104c618181db061a045408ec23f002a0efc08e83c113fa04c478583650ea6272c4d8896112123bcc3a041db83b60c341df823f002a092c0f2864d0bfe03f411f81e5054616a42908377017a02fc209840f00f2001c148824d09ce043c1c48b85003d09361df8a4a80f301e4310424b81fa17fc0174249861a0bd211ac2c506b9087e6c2873e84331fcc3fa4185847e0efc00a83c113b6243c50480c1030a27f2108cab515f229fa0f5c7a5068e32ca0edc3bb006d06be7018d3d071237d20a3c0c106ca243c0a389f2835333b40d0c9fd0a1e202c1b289e0822b04540cdc1a917a9051e0dc824a825b143c15e4023802a0f0449f81a1025a1a7437d831b14fa008c53f40cd89fa135c19c84bd0d66011c19c871d0cba03340a38366830b06e415e416f80da3f54450416b9a8e07ac70f4149842208d2094c6f50eea1e8a093c0fd04f904362b18d3680e308fc03840ed837a06cc46240c78a3a031a073c09507e9031e3208546816312140e7409981320c34063409980e22a34479810d14e22b6c2c486f90f121bdc37580c703da292c04c81c3014602c453183431fde04f4567817f086e115c5a080368163045c16d83348133252c04c8071151a23cc0f680e302d502665258071151a23cc0868a7115b6162437b86eb0dfe1a3c063815f037a221444481ed013205ac07680e7016209bc8088bff030e408c05c8055051502c60b580ed1112221404c82c50b121be43c486f70dd61bfc34786fb0dbe1b242ea815f0c9206f42fa85f70a1a142c21b874f024e40445ff8ee904f6052422787490e9a3ac434386bf043e022c0588e9e824f091c124826b14c616a415589fb03d2017c10c40998b121bf43c086f70dd61bfc34785d50c9206f4287848d0f5636a42bd85770a32146c12686b100fa1b4410f82f105da06141378098818f0434038830f03da0e9c4798071151a0434538899b1eee1bec36f86e50dfe1a3c37b86eb0dfa1e045258127010600dc0948a63018e091c794894b01d605ae0cd89fa818f266c47981ed00e204345388127010600dc32683a7151a3ddc37d86df0dca1bfc34786f70dd61bf43c08a4b0252298c03d872f0282221444482ef1dd2173c30885d70bb62b3c05284a703b6031c55e8a1b1f120bfc25e8fae8253050432481bd055e0d0c1248fef15b62b3c3268455094e06bc2b989fb157a3de413d412794962a347bb86f70dd61bfc35286fb0dca050447981bd074e24b40b7816b157a10dc075894b024e2b6c09481af14c504a67bb86f70dd6292c37f86a5028206f40b580eb129603a4347888511123ca412382ef05d6176c09441af8c9a0abc18b8c6b0b9e2b2c30485a7007f076c01f41278282404c1a18247024d04a6324902315a602d40478091043e3ab47ea41279e52298a086c12700e22a3452582c5035e04340f6864911e604841eb86fb0d3a27ec09480eb0602266a0d7c3fd1595049e204894a80e3049c065832308120f1c18381ed07fa06bc0388977132e043477a87550d3a259c0b3c05f034901c620480cb060e0c8c1e38071024e0ff40d781ed01fa059c77a8647067a3e94136416783da191c19183c702ce0ab416c853114c227dc600826c82cf00bc19183c70b623bd43aa87510ea61d5c34e8ef71de61a341528fc9136a27dc159810d025608dc044851f0f3e20b40b38798854b061c0c5812b015a05aa0d7c0fd06460f1c4cd8a4b01d60cb4017877513f505167d289b4824f0c1c20488d9024e0b6402c877511a1049e46c8323078e236c159877d00b1032e1838309064610241e381ed024e0a9c0a2863b01960ec41db8991006e147404a850f12ce3b747e440cb83da0c8c20483c70612049c0a2863b054e03ac0f683b1076e290c01b80cb0a3a1bba0a2c99f01d62942093c40901fa0c24196802f024e29443ba8a00824f0cb420480fd005e049c4bb877512cd049e0f6840906120c8c1e381af024e236417e835106e9049e1918409078e0cb407e802f0eea0acc1918409078e07b446889c3035e0bf411b89d10e86022418a814113ee147c049810d024e051436a86ed0f320a9480841ed859e0c240f642cf83da0cac4ce82cf11ea22344488adf06c20dcc56b4361880610141b0437b875200da0f6c2cf151e27f40f6894d080a27f45478a4d05862c9a1bcc08306eb0edc01b43738a460bf45394369888e29621b0c32b0b02163407e85010a410cae1b9837506d22534195840915b90cae16788f506d225342028ad7037e0cac21b863d08fa1d74380836086d30c1c54782cf06d10cae1958375860e2a3a195c30d080a2b5c051832b0bb22b42195cadf059e) (q (ReplayFast.packedGroup 6 0x95c0d88a0c823b1ae46598cfd0b4633c2088c62508c606b205fc2151c45029e0b185f280e7205c01b406d814e00ea025c51f01260c640df8be9045e1e7c41681890ea21d7402a805b1dee3c443cc84ff00da012c03980bf0885012e0a880d503ee012c36240bf812602fa07cc045014102fe0a0813f01f1028627f806d0052019421986771d621acc12a81c480cf20245f4861510490186287843f071d00ae015864f00360ee42e0873903223f3c03080df06e20db41a5806680c30ee429b402b803635bc01587c880b3361404c403f800a19342538036801304a42f140058bfa00142c28587014207b40388009023e048c5428061061a260c01f843700b21a243958f6f06b217f41db83fd006e10b42208a8a80b301c408f807506e900261868061080a002405f81cb058a172402c40bf80c2161c2c280a103da04440448093017e0a7c1ba40bf80c2161c2c28123007e02840f68071061a264411f892d07160dd2030c5870b0a028404c8d850b0a161c05081ed013200fc21b807102220224091830d0bd6047c7168a8508023dbc1ac83fd0ff100fe03885850b0e044405081ed0112048c28b830d0b6217ac01f806101da026479b824908020f84323905f0b7615145428f6f092e12f47d284fd20661dc428a4061807e01c42c28587022202840f680890246018408f8a850362024c05f80b70d461a240a081430e5629ac5458f6f08a2152205fc07100c2047c1bc803e80c300fc2c28587014207b418681b31eee1bfc3528061080a08440b68f3b003204f417d811c80c300fc2c28587014207b403881111eee1bfc35280890406048c28b80090ae60184181840714de1d044a240619eee1bdc77b8f1103ae1e6404981b30dfe1a942cf872f0d1e1c043248341125a3b0c7b784971bca13fc03f807b0676018413a80f90b3a175c12780bf0abd00fe03885850b0e02840f68123061a051c4c18991047e06f44dc86490ce624b44cd86ff0e5e0edc7b78383006d00260388a33061a25dc0d981a70bfa16142c3864d0bd6065452581a103da12944dc8f77006e10dc21e86ff0dee1bf4524872f1dee1e040ed8009007e145c0888a431b5211e40448f6f097a0f6c78841db8b4e0dac0ed41a1832a292c0388a33061a25dc25283b9006d0656186897700e20ef41ba81a701060ec41264071848201c2007c195001d064e27b81a080eb06c403a4079881e01e2058c1390161002e0c9800a80c307540304225844a006a110c2210a5d09ee258827c83df0ab40f741e588de09bc27a418d8a9a06320c4c18915d903b60f2843b01da09ea117cbc51de908066e48108809b0084100400d8ae208bc0d7800d071209ac026422f9a9e34b41358d3c81ef08bc01d40ed837a03da01fc3a7007d005600a80ec81cf005407340cb802a032a04cc015013102c600a80b084ff005420841cf802a073a119c0150465016600a8058801f0054007427d874e0cba13dc01505e509be00a8bf28437005410d4259802a15b2126c01508ed00e61d3803884970054190420b802a082a012c3a70049092600a8494848b00541724243802a1fba11fc0150da508e600a8ea0843300543eb4211802a0a9a0f2c0150729076e1d3824282470e9c09141d1802a1a62054c0150151072e00a88b6835700543e341a9802a1f0a0d3c01511b1068600a88c6833b00544644185802a22f20bbc01511b905ae00a88ca82af0054467414f802a23820a3c015118104c600a88d0823f0054471411d802a237a08dc01511cd042600a88d28207005446a40fb802a22fa07bc015118503d600a83c281df005447440dd9be2085473b40219ade00840ff40d78c9e0ecc1dc8592819b0b0c16389fe8187045c19a40bf8aaa156404240bd819a1a0205dc50b05a902ae0368389098e030c597409d8c962a441658a32811b06fc7e58ec280eb020c7e14067820600740464053833a31d2025c107021219aa01dc0150489008e01a86e0802b012c00a83bf047e00ec05e80bf04720eec04e80bb078208c4055807500ce170c011800705ee05dc0294023815602ec00a823f16c60ab41dd8239017e00ec1df81050016008c07180f5043101d603385c3022a03bc03c80070016339403a838b030101d616e800b04fe2d8c1138075030211847a98389001a057c07a85270aa6346a055c09d017600ec1e083bf055a0eec11f84f100960eb42e782bf0182068433d818480970f0401d83bf017608c400a823f05ba02fc05e83bb00a64104003811b023e08e41da80d70522002c22d8463086e02742e18b63055a18a429c8c79207e06ac02580ff006e02ac034c0f500d1014e01d83c1077e02ec1188239017e02f411f80dd00a60ed41a280d681bb0ed41dd80dd01be00da06ec3bb077e027405d85c3002a08fc01d83c1046202fc077804b050e053c18740bb847e005409483bb006e0ed41a484370d72328c0558215021902ae1dd803b047e0efc00a83c113fa13c40d4814703a102761dd8239017e00ec11f83bf002a0f0432d84fb0b820ed404e8bdf19461ae41a484370b1a206c3d6843102d6083c0ab84f113fe06a412c409d847e00542e084fb07760efc1e080ab0b42084435b8d5b1cca34043dd851300da38f203ac1ad001633a2025c3b507760dc201dc04b09f600ec2e4804b847e005402585c1061a08fc1df80150496) (ReplayFast.packedGroup 6 0xee23f80268053032c094858d024d009e03683b1004e28cc06580c3080a246a013c06d004e0edc0144027804e192401d40298dfe1a3c0d3802900da04a4023897d148201d41d88a46808f01b437e8781004e00a404d898d04a2011a04dc027034e01a67ce803680773b440d3402780da00a40d38129007602741d8895101361bfc3478075004d011e1d88974805301b41d8806d080a04a40148923014a291a014ca4301ca293c31f815f034e06f4189809500d214741a0892d1da20cfc28786ff0dee1bf4347872f0f023b0c7be8497018e00a402382b117ae135c340871106ae16640c1825a804f0edc01340e5880601b2052c0a5076e2902052c06d025200ec0d3823d0806293a034c63f034e0254036840500d2136c06f4055812a147432481bd06261bfc37b86fd0d1e1cbc3c08ec3073e400c02a84d70a1a142c7e084f30ba21d9c04287110b3a0d5a036c1a700da0084256806d01120c1c072809301c2147c525864712b6029436b87850f3226dc0f18547041e08344b78a4f05b200ca072ca4b037e038432381451fe5029652587591fe625da046c3191dea20b43aa875103061e5c752406d846e28cc03680e5086e292c4da80a512ee0c3431182730b6a246c02f808d0276290a052ca4b1f22111c21e8a51007e2922036c0e1146603945258a4f00da0c344da897709da192c223837b014901b652780e5086e01b431182730f0d01b652780e11466039452581bf0c8e11cc03684ed0c960ebc0b9825f0be204f2036ca4b00da26f2072ca4b046e050203dc50f0a16143479f87530f123bcc3a8873d0e560fac1f285d308323dec01880e500f63c740ac85510f161c7439986b30cba40ec1e8834f092d05064dc8a3280af015c0a8413f81060da209ec3a9148d04ee1d487f281a7034c1c04139800a129a08cc5d502820c5409c82850506046437841398baa0c5406781390de60a0480941078ad21bfc3978f6f09fa00a483181b709ae011c25e80950dee1bac0b787ed0e8a0284083814b044104e60d8817c809f068c02782a88253120c094840508061cda094c405027604e4038812882770edc186813a82730c341db813902770d24182413986121702097c11b1d8e37a422e8e5e825b06bc1c586c082371c3c38486bf0ee6046c5e08e7502c637ba08dc56b1c79045628f87be8217228436587a481ff14946da40f981f2095a07bc1b906521bec34e812f1df903d606f80c1025901b64d88f9112b50026004806c81e7002407b40598012016200ac0090029032e00480ca81e3002411840e1801207b204cc0090131037e00489fc81b7002428040d780120962061c009049502be004820a814f002440540a5801208e204fc0090d3d0276004897a8137002452240798012255203bc009023501ce004898880d3002448f404980122a5201dc00914ad00ae0048938804f002451f402380122a72010c009007500763d287090ee61c3c34387051d620e2426283e9004640e45c08bc1015e14ca00dc00904fd005e07a800987720022008c96906ca2582007c0d90572382a005c4350f9a0d8a004c00b065a002401b800b0fe2037c2418115055a1f62005c03700122f7c004800b001e085c00d854d0022042c2db89ff04760662008c00901be006c1de801108120be40b685368023002406f83bd002216c42058241059a3ffc2d7813d01c10046007853b0016085c144876d0d7e0024053400f8012066a005c09f00130ecc00883bd0016002400d834b04760904007854d01e21cc43138299053a02940ae81ef0a6a005c18783710042177c015843700d6027440340118012003c00885a9003608ec07840118012002c00782410476189c30f83bd06b2006c0f4873101e2057414e80170a6a0dc427c80110dc6086404d801d0f721712008c22707e600cc3e88011021a085465140118a763b1c607870f1bde3aec73a400f801609042a6818d099201e43d684250f9d002e004801b077a00242a5854d04760c3418080f10e86030c20580f1014a14241f6870306e1002611d832d00120ab4005801101e6045c007830d1df6101405181c3060205fc00387ad00ee09bc6378371096204fc130818f096d003e005800f06de199c03b8124801f002c09c800e803b030415f400f802203cc01385e1031a16bc19683030c9e152c0cb800b077a045c00481e500923b5421b881b000e003c00e40499e2e3f3c0dd4027865a0044079830f0a6a17a4149818c803b0ab4034870680231024005c32d05ce0b7432a85a9081e0dc407f832d05ce195416e85a9081e0dc400e84c90012152c05285931dca036c3d68795061d0026120823b0e6204ec00580f1051e14d400484a9081e01240278655061e0b9c0bd8272801308ec39880f1051e14d409d824106960dc4008801700ee002401c80d7061d002611d8371002e07fc268849f001603c4147827b00ee188400387310a6a04ec120834b0e6e19542c98027061e1eb40e481790b22090474e85b10a7601cc004834d021d026e0c9809b12ca020c0ab40f183fa03c40fd416d8146070c1124151812202e20a3cd85043504fe1ef8252827b107c0c6412384ee00ba08ec383104500ce0198d02806b2284367870d03d500ce35c8cd7006608141cb40338d7232cc08e81e919fa00d42638ec70e0a1c3c758868719e2228401984b50126))) (q (ReplayFast.packedGroup 6 0x19477b867706fe08a203ec0df012607540da86470a3e0c6441089c90b3607cc0f8807d0ea21d5c77b86eb010a1a343c0822905fe2bc405c902709d2028203ec0df0a0a3cfa03dc1b501be147c03d87990dae1d6477a407b81be191c28f8075820608cc0ce859b00ea1d440a6807985fa05aa03bc08900b2042406f830712d2024c28f82fd004e271406f8a090c7604240d889d30afa1a5c08c86e907fa280a03acf0b01bd01ce07c8f1080db0c2403182fd06a5019e05d868080c7018c20281cb0252022406f89110dba0c1c47d4063876e101449f406180aa029202fc009005d01766c38d93040e332a02cc00900c5004e0d7812d022637e2004c00901fa004c00480d7046e008c17380590001004e00480fd1ea60c1c06b80230026087c000401381ae008c18380010382038c0198349064a1bec37f869d0e5e004c1d4839306b22be402e822d054204142c181cb00f23dbc4a3405d99a2080406f804d9ede27ca009c147127d00260048013014635bc18f8409080a04dc0908027075233444ff8017046e0c2405487fd0a0a0aec1d580d10616017422f82b50c56071c0ad89bf08fe257200bc001019a0ada004c405002e004c02680090ff90136202801700260134004c3090011013609b801319a2102420280a30242189423182bb0615004e033804d026e04d41138409080a028c09080270042000411680cd1b0a0eac04b805d00ea17ac181805f00c2004c2118bde80cf013409b84090242009c3fe86070bd601840668000809b028c6b78237009a07ea030c2270692017e1f9803300be04bc1a38e6480bf046c019405d8066357c73c8e691be20374171404d822e0b5c11b82fd0099012611b89ac8063347c666827719bd00ae0cf87d08047120c1db8403080a00dc11b82e70b820d22002c0df00022be410c849713e5000608f809b0002019c18680ed018e00144ec80230062260c21e847b0ea63bcc013859f06061d5c34687510e7a1cac0a180370752215c53580e1150a0c542ee8f851852191c24b8399005500c621c847b0eae1a3405c80b708120242011c005081a019c000809b061a03b42f580c713b2061c0c58023006e12fc23d87550ea61a74779901d0986059c20488fc80470ea404a8a84800b026c0008067061a03b406389d9004610240028049126a017c1174005800a193425385e1006e375421b847b0eae1a3405c8091016d008e033800101360c3407680c713b210240c58187000a19342f58023094e178401b8dd5086e11ec3aa87530d3a3bcc80e88fd02ce130a011c049126a191c02f81271e9d000654980011516008c4c180670812031c04f809b004603b4000854f08fa1d4439e8f7b0676047c3a98ef300ce16c407083c710ae0b8403d84cc8057403413c83ef092e0d7c03f82748047047c0708001018e276477a87510e561cf40158023152e00c401b855704ba2a240568f85060229b2018c02b01c2031c03389d901663bd43ab868d012a3f24204893c8057000406387fb13b2019c07080c7000200ac018805d012a0ea4543405d9dea1d5c3468fc9081224d2018c1bf006e0a3428786110cf500ae4ec80e1018e3bd43ab8781005606fc3468057013e026c0188037051a146428d8021002e00dc2878ef50ea61ca43a8873d00ba01f404086af06b2105c3fb885701a5017605680608063031c4ec806706ee06fc77a87570d1a015c3a8873d02be0ea402e81870316023c04a8f5b018a21440188409126100c677a87550d3a06fc02f812b0bde00c4064866480bb0ddc77a87570d1a1d4439e872b037e057c1178a591f92017420487df1262099c49983ef092e0d7c05e8bd6805713ac28685428003047c010806d13b2017c06380770002027c04d807301ce00ac4988ef507521d4c01b8729088a143c1c780ad86b21aba03bc06d13b203bc02f80731279000600080208047027c01180ef1426126c77a400180ce1024000806d13b201dc1d480370122039407d409180be076203bc09b000203b4111806d081a031c04f89d909021d44395811f00be02b447e893d005624c409f8f7d089224cc24b83590e8a04741f78aef0e3e24ac38985350bce0f8c583400180da1034063809f013627640af8073012209140d581a900ee03bc1808177062a175405a8377075200040a786810902147449987110e3a1d446f980850a1a142c08e872b09ca1acc62b839a816b175403b8355006d024602f83c680e71024033406d81c22764063806d023e0084039809f04f23bd4117875503161a74048803708ae0ea4139813b12610246063811f1dea1d5c34680b50f0208bc04889d90136008404f8279037e0ddc04080c3002e1abc1ac8675071a143c549413b834a009a061c3890a8613ac09d4073813e09e40df80731302262c77a822f07521d5c04880370ac21e04061850f0bde13ac04086af06b20e3409dcd1117121da2093c2c9004d039607780771d7a031a036c06d023d02ce1d48a8880db031c04f80b3006e09e403640c780ce026c04c406781362a345488067023d03161d4885480db0ea4542406793b2038427681bf00ce01b44ec40c38a86143c07787191315029628e8ea68137026c1ba409d902e0854062409b88062a444ec80e109da120c40b40758af21f4a036c2cb004d003e0078def024639e2035c129080e1632023c06b004d) (q (ReplayFast.packedGroup 6 0xc09483f9090612245a483b707620c3c1ee8293006e0a1c2f94011881210140138007001b000c010801704460032007c5ff0422036c30685028017009c003800b00123a7400785c9002204a40fa401180123a7461d800f8006007c08784e70f1e003c3d285eb0e0a0c3c7589046801f000c008801e8017000c20484050266009c0048e9d000e00843f2800b0bd6005c672818119ea003c3db4011821e139c3c7800f87122f8a003c007065a03cc01087e5045a008c14b8295016210a407882f6800f0cb4013800901e600843f2822d004607e41478297052a004420481cf001e001a008c0270fca0a5c147802103f208b4079800905ce0494007c0031d3a00f4012830f05a217ac27380130f1e2f8c087400d99ca33d40c0810b0f6d000e00680050242009c0018009002a00bc024845d0075003600c8003804e0024001400b861e3b6426f805280070cb4001803f16c6000c01f832d0042088c00181df03c217246b182df013a00443fe81f90201000e0028137004e00c4001800500d6002c1968d63057e0304006400380060ddc007801b009e294c015401b88120012007c003001e00660198015804e0024014400f80060ddc0028dbb0242011411182370002009c066804d1aaa28ac783804a8007003c00185c9008100463db801919ca2c740c0400f865a0b9c02180110012003a008c30d0ff9003e013800306ee010c19683b705be006c1118001055a004407686ff0d1e003c0fc8014801f077c0e987b7003233940c0800f09fe1fb4043833701d2015c0b74043800601060138009007f002c33c82151739000e0028409000a048402282370002037c4ff8641055a0c9c37b89530626088c1bb8dbb004e0fcc74f86b50d7a3ac4342803f02a62f940018041008606f406a800912a6002c238815510d6022c0b08d9c809f00cc0f08953005605240318ec70002008438282c304463ac40278e748067084c10a8032809f228471e404d8016399c1328e528053002c014404b9c7622847334049805e002c0198271198900be132826b005d00ee0058da504e2390a018c00b007500663c68207017d003e02e82150f39002e004800b003230ec007800b0ace2c8401380190ffa00140a48cd100620004198833300a20a6c14e80071676013a018c313058600cc01782151cea02ac71e400f801600ac00c87fd0009002e0078049004e01340058487042a081c025400b80620c742f682e304122014005404b8016079c6c94049801e0154013804904c60134025835b02420012026c32d009901560138049042a03fa026c0f3092614441d6404b9c4a09dc6c84049999209dc687400f8092121c67581dd01b2003c10a802f04ee357c61b80ab1c7d012601380d90246150201fccb51a1a2284679403b890e043a014c42b0a0d0056080858c80230c9482d8014800b00141838029121a001401d801101be18ec12187570f0208dc06f8089091a01b2014c03b0052001418389688023004401d896b060e001201dc011007600a408180df1412001401f89ef07c2012201fc029002200ec504810301be207c410890d000a0ddc0258048807700a4002803b007e042201dc90d005200144fd80df007609b47f987570f021a343a88ef7089218ec28f8115073a2bc40498f11204e08ac25e84d920721b34361866303ee13cc160859b011900a60028307005100fe01d8078800b243406f8001037200140268131007e03d47ba86fd0f0216c406f83b7101a203c1d8806113c500fe002813100020044486803f13de017c10e80de809b04c406f8005121a00044ff804d076e00441d8802104460c0402a89ef047a27d202ac00101be313c37e87810df21e2437f872f0d1e1bdc16981b900aa030411e850f0bf2273a02ac6eb01be0004324880f101a278c4e680950a3a3dbc76180a5200624b40a6806f09fa13a408385971f0e3eba026c90d0022000400289ff007e037c02689ef047a0ec44fa404d921a000400289ff007e013403480de809b037c4c6823d0762259201fc3b7000b00443f1890d02be00fc1bb801100ca16941d4821901be000432480f700b6361440a881903723dd437e87810dfe1cbc189800513e601341a0892d014a14745eb850d00aa135c033404d81be01340844065921a000402fc2c5004d00fe0008011007e059479b403f921a00040dc801101be029c4f5806514110046486812900be009c1848001061a0b1400885a1007e1982008c001058a037c32480c1002205c411a80830211017e184830d121a009c00082c501be04a40e88c9d0dfe1a9402f82e700e2259c326813918a227e2038c1290131017e184890d004e00041628129061a01c44b480eb00bd01c6486802706120004162830d01be01c4075860d030901c6184830d121a009c00082c505d101b606f81850fd61fa4025406581820af2031c30705fa0c2432c8237066233440cc8063015e16fc1f68e6080c7032c1d48110808b0084016c06d060e018c04480df061201dc02c8045030a25ac3f587e912ba01944ff802d05fa257a016c59b037e147c0498647063217540a6802d02d205d406786890daa13a427186f315e201cc05c4065881201b2022c06300da0c2402c8077011201c40da80df0c8e147c18389ff00ea0c1c03d80df0a3e024c03e84491fe600ec45784b9073a1d44285807f008a) (ReplayFast.packedGroup 3 0x900060c1c00040038002000c00280070612018c2c6800100060014003826d05fa0cc41848333008e002c1d483b10221000e000826d000e048402c81cd032200340018cd0801b088c016400b844602ba001c22309390006013800b00060fcc00380010042006c111814905861f442b18def006a375a005c027000e0fcc0018001004203341118def1bae34dc08680351bd1001e1968007055a0004173867d15f20262003c027000e002401e800b080a1024006400b80421f9411681f90071001e19680070012002c123801500220ab4009800e802b000c74e8cc11af636246c38d211b0635f400e82688027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21771 : (runProg 6 (evenMask 217) (s21771,get4 s21771 0) p21771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 47] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h84 h86 h88 h90 h94 h100 h104 h106 h108
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21771 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4176,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5297 u42 42) u84 84) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z2278 108),(R (R Z6344 u85 85) u118 118),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3215,(R (R Z7287 u82 82) u116 116),Z3215,Z3215⟩⟩,⟨⟨Z260,(R (R Z4654 u42 42) u106 106),Z260,Z260⟩,⟨Z1344,Z5723,Z1344,Z1344⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6624 u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3372,(R Z7747 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4917,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5960 u68 68),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2712 49),(R (R Z6826 u68 68) u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3619⟩,⟨⟨(R u15 Z728 15),Z5140,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1933,Z6106,Z1933,Z1933⟩,⟨(R Z2989 u42 42),(R Z7041 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4251 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1048 u22 22),(R (R Z5491 u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2329,Z6447,Z2329,Z2329⟩,⟨(R u127 Z3250 127),Z7342,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4695,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1387,Z5790,Z1387,Z1387⟩,⟨(R u113 Z2526 113),(R (R Z6703 u116 116) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3452⟩,⟨⟨Z565,(R Z4977 u90 90),Z565,Z565⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5998 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2820 63),(R (R Z6884 u70 70) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3665⟩,⟨⟨(R u79 Z750 79),Z5179,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2006 104),(R Z6170 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3037 63),Z7095,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4444 u42 42) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5558 u90 90),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2357,(R Z6540 u98 98),Z2357,Z2357⟩,⟨(R u63 Z3269 63),(R Z7568 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z406,(R (R Z4761 u42 42) u106 106),Z406,Z406⟩,⟨Z1404,Z5823,Z1404,Z1404⟩,⟨(R u49 Z2544 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3498⟩,⟨⟨(R u15 Z621 15),Z5024,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6034 u70 70) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2881 u24 24),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3737⟩,⟨⟨(R u15 Z768 15),(R Z5236 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6220 u82 82),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3101,(R Z7171 u116 116),Z3101,Z3101⟩,Z4002⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4538,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1286 u90 90),(R (R Z5632 u42 42) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2398,(R Z6579 u99 99),Z2398,Z2398⟩,⟨Z3319,(R Z7644 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z452 65),Z4851,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1443 u90 90),Z5853,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z6763 u68 68) u82 82),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3569⟩,⟨⟨Z676,(R Z5062 u84 84),Z676,Z676⟩,⟨Z1892,(R Z6079 u70 70),Z1892,Z1892⟩,⟨(R u113 Z2940 113),(R (R Z6993 u70 70) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3767⟩,⟨⟨Z879,(R Z5267 u84 84),Z879,Z879⟩,⟨Z2135,Z6270,Z2135,Z2135⟩,⟨(R u127 Z3153 127),(R (R Z7218 u82 82) u99 99),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4199 u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z974,(R Z5309 u84 84),Z974,Z974⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6410 u98 98),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3224 u118 118),(R (R Z7291 u82 82) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4659 u42 42) u106 106),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1363,Z5731,Z1363,Z1363⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6663 u116 116),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3392,(R (R Z7767 u98 98) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z517 15),(R Z4926 u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5968 u68 68),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2743 113),(R (R Z6844 u68 68) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3635⟩,⟨⟨(R u15 Z734 15),Z5145,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1943,(R Z6130 u98 98),Z1943,Z1943⟩,⟨(R Z3012 u106 106),(R (R Z7051 u82 82) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4348,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1153 u24 24),(R Z5510 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2340,(R Z6460 u99 99),Z2340,Z2340⟩,⟨(R u127 Z3254 127),Z7376,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z349,Z4714,Z349,Z349⟩,⟨Z1392,(R (R Z5798 u42 42) u106 106),Z1392,Z1392⟩,⟨(R u113 Z2530 113),(R Z6711 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨Z586,Z4989,Z586,Z586⟩,⟨(R Z1629 u30 30),(R Z6014 u68 68),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 Z2837 127),(R (R Z6891 u70 70) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3672⟩,⟨⟨(R u79 Z754 79),(R Z5214 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6182 u82 82),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u127 Z3051 127),(R Z7105 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4486 u42 42) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1236,(R (R (R Z5567 u42 42) u90 90) u106 106),Z1236,Z1236⟩,⟨Z2364,(R Z6556 u98 98),Z2364,Z2364⟩,⟨(R u63 Z3273 63),(R (R Z7588 u98 98) u99 99),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4771 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1408,(R (R Z5838 u42 42) u106 106),Z1408,Z1408⟩,⟨(R u49 Z2548 49),(R (R Z6738 u68 68) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3510⟩,⟨⟨(R u15 Z632 15),(R (R Z5037 u42 42) u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6040 u70 70),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6929 u70 70) u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3742⟩,⟨⟨(R u79 Z788 79),(R Z5246 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2099,(R (R Z6228 u82 82) u118 118),Z2099,Z2099⟩,⟨(R u108 Z3113 108),(R Z7176 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩,Z4014⟩⟩,⟨⟨⟨Z194,Z4590,Z194,Z194⟩,⟨Z1292,Z5654,Z1292,Z1292⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6591 u99 99) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R Z7651 u98 98),Z3324,Z3324⟩⟩,⟨⟨Z465,Z4858,Z465,Z465⟩,⟨Z1447,Z5882,Z1447,Z1447⟩,⟨Z2658,(R Z6775 u68 68),Z2658,Z2658⟩,Z3579⟩,⟨⟨Z689,(R Z5069 u84 84),Z689,Z689⟩,⟨Z1899,(R Z6088 u70 70),Z1899,Z1899⟩,⟨(R u113 Z2952 113),(R (R Z7000 u70 70) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3794⟩,⟨⟨Z917,(R Z5280 u84 84),Z917,Z917⟩,⟨(R Z2210 u44 44),(R Z6284 u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3166 127),(R (R Z7228 u82 82) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4226 u42 42) u84 84) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,(R (R Z5457 u42 42) u106 106),Z984,Z984⟩,⟨Z2303,(R Z6416 u99 99),Z2303,Z2303⟩,⟨(R u63 Z3238 63),(R Z7306 u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4663 u42 42) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1370,(R (R Z5736 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u49 Z2514 49),Z6672,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3399,(R (R Z7815 u116 116) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z531 15),(R Z4936 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1553,(R Z5980 u68 68),Z1553,Z1553⟩,⟨(R Z2775 u22 22),(R (R (R Z6854 u68 68) u99 99) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3642⟩,⟨⟨(R u79 Z742 79),(R (R Z5165 u42 42) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1952 104),Z6139,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7058 u98 98),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4378 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1165 88),(R Z5533 u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2344,(R Z6484 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3259 127),(R (R Z7395 u116 116) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4726,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1396,Z5803,Z1396,Z1396⟩,⟨(R u113 Z2534 113),(R (R Z6715 u68 68) u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3465⟩,⟨⟨(R u108 Z595 108),Z5004,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z6022 u68 68) u118 118),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u127 Z2847 127),(R Z6900 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3688⟩,⟨⟨(R u15 Z760 15),(R (R Z5224 u84 84) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z6194 u82 82) u98 98),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z3071,(R Z7129 u98 98),Z3071,Z3071⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4521,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1247,(R (R (R Z5571 u42 42) u90 90) u106 106),Z1247,Z1247⟩,⟨Z2377,(R (R Z6562 u98 98) u118 118),Z2377,Z2377⟩,⟨(R u127 Z3293 127),(R (R Z7594 u98 98) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R (R Z5844 u42 42) u106 106),Z1412,Z1412⟩,⟨Z2594,(R (R Z6748 u68 68) u82 82),Z2594,Z2594⟩,Z3525⟩,⟨⟨(R u79 Z648 79),Z5048,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1786 u36 36),(R Z6055 u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2920 49),(R (R Z6969 u70 70) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3758⟩,⟨⟨Z811,(R (R (R Z5251 u42 42) u84 84) u106 106),Z811,Z811⟩,⟨(R Z2107 u42 42),(R Z6236 u85 85),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3125 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4622 u42 42) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1302,(R (R Z5689 u42 42) u106 106),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6599 u99 99),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,(R Z7683 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z481 u42 42),Z4879,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1471 u30 30),(R Z5915 u98 98),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2670 u36 36),(R (R Z6781 u68 68) u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3595⟩,⟨⟨(R Z697 u30 30),(R Z5104 u90 90),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1920,(R (R Z6094 u70 70) u118 118),Z1920,Z1920⟩,⟨(R u113 Z2958 113),(R Z7015 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3811⟩,⟨⟨Z934,(R (R (R Z5285 u42 42) u84 84) u106 106),Z934,Z934⟩,⟨(R u108 Z2218 108),Z6292,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3194,(R Z7237 u82 82),Z3194,Z3194⟩,(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4239 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z991 u24 24),(R (R Z5481 u42 42) u106 106),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2318,(R Z6442 u118 118),Z2318,Z2318⟩,⟨(R u63 Z3244 63),Z7331,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4672 u42 42) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1377,Z5747,Z1377,Z1377⟩,⟨(R u49 Z2518 49),(R Z6695 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R (R Z7852 u116 116) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z545 79),(R Z4970 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5991 u68 68) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2808 63),(R Z6880 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3649⟩,⟨⟨(R u79 Z746 79),(R (R Z5173 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1990,(R Z6160 u116 116),Z1990,Z1990⟩,⟨(R u63 Z3024 63),(R Z7069 u85 85),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4398 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5541 u90 90),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2350,Z6492,Z2350,Z2350⟩,⟨(R u63 Z3265 63),(R Z7422 u85 85),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4746,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1400,Z5813,Z1400,Z1400⟩,⟨(R u113 Z2539 113),(R (R Z6727 u68 68) u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3491⟩,⟨⟨(R u108 Z610 108),Z5009,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6028 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2855,(R (R (R Z6907 u70 70) u82 82) u98 98),Z2855,Z2855⟩,Z3719⟩,⟨⟨(R u15 Z764 15),(R (R Z5230 u84 84) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R (R Z6200 u82 82) u99 99),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z3093,(R Z7136 u98 98),Z3093,Z3093⟩,(R Z3919 u90 90)⟩⟩,⟨⟨⟨Z149,(R (R Z4526 u42 42) u106 106),Z149,Z149⟩,⟨Z1260,Z5589,Z1260,Z1260⟩,⟨Z2384,(R Z6567 u98 98),Z2384,Z2384⟩,⟨(R u127 Z3297 127),(R Z7628 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4819 u42 42) u90 90) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1427,(R (R Z5848 u42 42) u106 106),Z1427,Z1427⟩,⟨(R u49 Z2598 49),(R (R (R Z6754 u68 68) u82 82) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3543⟩,⟨⟨(R u79 Z659 79),(R Z5058 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1871,(R (R Z6064 u70 70) u98 98),Z1871,Z1871⟩,⟨(R u49 Z2929 49),(R Z6978 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3762⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2130 u106 106),Z6248,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3138 63),(R (R (R Z7199 u82 82) u85 85) u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4638,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1309 u30 30),(R (R Z5718 u42 42) u106 106),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6616,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3352,(R Z7687 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z496,Z4894,Z496,Z496⟩,⟨Z1492,(R Z5942 u116 116),Z1492,Z1492⟩,⟨Z2700,(R (R Z6808 u68 68) u98 98),Z2700,Z2700⟩,Z3615⟩,⟨⟨(R u94 Z709 94),(R Z5111 u90 90),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1929,(R Z6099 u70 70),Z1929,Z1929⟩,⟨Z2978,(R (R Z7036 u70 70) u118 118),Z2978,Z2978⟩,Z3823⟩,⟨⟨Z960,(R (R (R Z5293 u42 42) u84 84) u106 106),Z960,Z960⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z6314 u85 85) u99 99),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3201 u30 30),(R (R (R Z7255 u82 82) u98 98) u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R (R Z4162 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4178,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,(R Z5299 u84 84),Z969,Z969⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6348 u85 85),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u94 Z3216 94),(R (R Z7288 u82 82) u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z262,(R (R Z4656 u42 42) u106 106),Z262,Z262⟩,⟨Z1345,Z5724,Z1345,Z1345⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6628,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3375,(R (R Z7763 u98 98) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4923 u84 84) u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5962 u68 68) u82 82),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2717 49),(R (R Z6827 u68 68) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3620⟩,⟨⟨(R u15 Z730 15),(R (R Z5141 u42 42) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1934,Z6108,Z1934,Z1934⟩,⟨(R Z2990 u42 42),(R (R Z7043 u82 82) u98 98),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R (R Z5492 u42 42) u106 106),Z1129,Z1129⟩,⟨Z2330,Z6448,Z2330,Z2330⟩,⟨(R u127 Z3251 127),(R (R Z7359 u98 98) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4698,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1388,Z5792,Z1388,Z1388⟩,⟨(R u113 Z2527 113),(R (R Z6704 u116 116) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3455⟩,⟨⟨Z567,(R Z4978 u90 90),Z567,Z567⟩,⟨Z1606,(R Z6000 u68 68),Z1606,Z1606⟩,⟨(R u63 Z2824 63),(R Z6885 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3666⟩,⟨⟨(R u79 Z751 79),Z5183,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2007 104),(R Z6172 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3045 127),(R Z7097 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4454,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2358,(R Z6546 u98 98),Z2358,Z2358⟩,⟨(R u63 Z3270 63),(R Z7569 u99 99),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4764,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1405,Z5824,Z1405,Z1405⟩,⟨(R u49 Z2545 49),(R Z6732 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3500⟩,⟨⟨(R u15 Z622 15),Z5025,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z6035 u70 70) u82 82),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6916 u70 70) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3738⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2080 104),(R (R Z6222 u82 82) u116 116),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u108 Z3107 108),(R Z7172 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4005⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4542,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1287,(R (R Z5634 u42 42) u106 106),Z1287,Z1287⟩,⟨(R Z2400 u106 106),(R Z6580 u99 99),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3320,(R Z7648 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z459,(R (R Z4852 u42 42) u106 106),Z459,Z459⟩,⟨(R (R Z1444 u84 84) u90 90),Z5863,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2652,(R (R Z6764 u68 68) u85 85),Z2652,Z2652⟩,Z3572⟩,⟨⟨Z678,(R Z5064 u84 84),Z678,Z678⟩,⟨Z1893,(R Z6080 u70 70),Z1893,Z1893⟩,⟨(R u113 Z2943 113),(R (R Z6997 u70 70) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3773⟩,⟨⟨(R Z887 u22 22),(R Z5277 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨(R u127 Z3154 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4096 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4212 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,(R Z5312 u84 84),Z978,Z978⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6411 u98 98),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u63 Z3232 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4660 u42 42) u106 106),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1364,(R (R Z5733 u42 42) u106 106),Z1364,Z1364⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6664 u116 116),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3394,(R (R Z7768 u98 98) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z518 15),(R Z4928 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1542 94),(R (R Z5970 u68 68) u85 85),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2755,(R (R (R Z6845 u68 68) u98 98) u116 116),Z2755,Z2755⟩,Z3637⟩,⟨⟨(R u15 Z735 15),Z5147,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1944,(R Z6132 u98 98),Z1944,Z1944⟩,⟨(R Z3013 u90 90),(R Z7052 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4360,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5514 u42 42) u90 90) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2341,Z6464,Z2341,Z2341⟩,⟨(R u127 Z3255 127),Z7387,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z353,Z4716,Z353,Z353⟩,⟨Z1393,(R (R Z5799 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u113 Z2531 113),(R Z6712 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3462⟩,⟨⟨(R Z587 u44 44),Z4991,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6016 u68 68),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 Z2840 127),(R Z6893 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3680⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2058 104),(R Z6184 u82 82),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u127 Z3057 127),(R Z7108 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4488 u42 42) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1239,(R (R (R Z5568 u42 42) u90 90) u106 106),Z1239,Z1239⟩,⟨Z2368,(R (R Z6558 u98 98) u116 116),Z2368,Z2368⟩,⟨(R u63 Z3274 63),(R Z7589 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4772 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1409,(R (R Z5839 u42 42) u106 106),Z1409,Z1409⟩,⟨(R u49 Z2549 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩,⟨⟨(R u15 Z634 15),(R (R Z5038 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1737 u42 42),(R Z6051 u70 70),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6931 u70 70),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3746⟩,⟨⟨(R u79 Z789 79),(R Z5247 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2102,(R Z6231 u82 82),Z2102,Z2102⟩,⟨(R u108 Z3116 108),(R (R Z7178 u82 82) u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4593 u42 42) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1296,(R (R Z5656 u42 42) u106 106),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6594 u99 99) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R (R Z7658 u99 99) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z471,(R (R Z4869 u42 42) u106 106),Z471,Z471⟩,⟨(R Z1468 u30 30),(R Z5886 u82 82),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2660,(R (R Z6776 u68 68) u116 116),Z2660,Z2660⟩,Z3589⟩,⟨⟨(R Z692 u30 30),(R Z5072 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1905,(R (R Z6090 u70 70) u116 116),Z1905,Z1905⟩,⟨(R u113 Z2953 113),(R Z7012 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3799⟩,⟨⟨Z922,(R Z5281 u84 84),Z922,Z922⟩,⟨(R Z2211 u44 44),(R Z6286 u118 118),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3177,(R Z7234 u82 82),Z3177,Z3177⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4228 u42 42) u84 84) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,Z5463,Z985,Z985⟩,⟨Z2313,Z6428,Z2313,Z2313⟩,⟨(R u63 Z3239 63),(R Z7322 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4664 u42 42) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1371,(R (R Z5737 u42 42) u106 106),Z1371,Z1371⟩,⟨(R u49 Z2515 49),(R Z6691 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R Z7817 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4959 u42 42) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5982 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2776 u22 22),(R (R Z6861 u68 68) u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3644⟩,⟨⟨(R u79 Z743 79),Z5166,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),Z6140,(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7065 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4386 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1174,(R (R (R Z5535 u42 42) u90 90) u106 106),Z1174,Z1174⟩,⟨Z2345,(R Z6486 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R Z7396 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4733,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1397,Z5807,Z1397,Z1397⟩,⟨(R u113 Z2536 113),(R (R Z6719 u68 68) u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3467⟩,⟨⟨(R u108 Z601 108),(R (R Z5005 u42 42) u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z6023 u68 68) u118 118),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u127 Z2849 127),(R (R Z6901 u70 70) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3697⟩,⟨⟨(R u15 Z761 15),(R (R Z5226 u84 84) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z6195 u82 82) u98 98),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3073,(R Z7133 u98 98),Z3073,Z3073⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4522,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1251,(R Z5577 u90 90),Z1251,Z1251⟩,⟨Z2378,(R (R Z6563 u98 98) u118 118),Z2378,Z2378⟩,⟨(R u127 Z3294 127),(R (R Z7595 u98 98) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4780 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,(R (R Z5845 u42 42) u106 106),Z1413,Z1413⟩,⟨(R u49 Z2595 49),(R (R (R Z6749 u68 68) u82 82) u85 85),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3536⟩,⟨⟨(R u79 Z656 79),Z5049,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1787 u36 36),(R Z6056 u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2921 49),(R Z6970 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5254 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2108 u42 42),Z6242,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3127 63),(R Z7187 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4624 u42 42) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1303,(R (R Z5690 u42 42) u106 106),Z1303,Z1303⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6600 u99 99),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3335,Z7684,Z3335,Z3335⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4885 u42 42) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u94 Z1479 94),(R Z5918 u99 99),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2671 u36 36),(R (R (R Z6783 u68 68) u85 85) u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3596⟩,⟨⟨(R u94 Z703 94),(R Z5106 u90 90),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1922,(R (R Z6095 u70 70) u118 118),Z1922,Z1922⟩,⟨Z2965,(R (R Z7031 u70 70) u116 116),Z2965,Z2965⟩,Z3813⟩,⟨⟨Z935,(R Z5288 u84 84),Z935,Z935⟩,⟨(R u108 Z2219 108),(R Z6304 u85 85),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3198,(R (R Z7249 u82 82) u98 98),Z3198,Z3198⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4240 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1037,Z5484,Z1037,Z1037⟩,⟨Z2319,(R Z6443 u118 118),Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R Z7333 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4676,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1381,Z5748,Z1381,Z1381⟩,⟨(R u49 Z2522 49),(R Z6696 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3432⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4972 u42 42) u90 90) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5992 u68 68) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 Z2811 63),(R (R (R Z6881 u68 68) u116 116) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3651⟩,⟨⟨(R u79 Z747 79),(R (R Z5174 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1998 u40 40),(R Z6163 u118 118),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3025 63),(R Z7070 u85 85),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4410 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5552 u42 42) u90 90) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2351,(R (R Z6534 u98 98) u99 99),Z2351,Z2351⟩,⟨(R u63 Z3266 63),(R (R Z7424 u85 85) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4747,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1401,(R (R Z5818 u42 42) u106 106),Z1401,Z1401⟩,⟨(R u113 Z2540 113),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3493⟩,⟨⟨(R Z612 u68 68),Z5010,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6030 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2859,(R (R Z6909 u70 70) u82 82),Z2859,Z2859⟩,Z3722⟩,⟨⟨(R u15 Z765 15),(R (R Z5231 u84 84) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6202 u82 82),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R Z3094 u44 44),(R Z7144 u99 99),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z3978⟩⟩,⟨⟨⟨Z152,(R (R Z4528 u42 42) u106 106),Z152,Z152⟩,⟨(R Z1282 u90 90),(R (R Z5601 u42 42) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2395 u106 106),(R Z6568 u98 98),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3316,(R Z7631 u116 116),Z3316,Z3316⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4831 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1430,(R (R Z5849 u42 42) u106 106),Z1430,Z1430⟩,⟨(R u49 Z2610 49),(R (R Z6760 u68 68) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3553⟩,⟨⟨(R u79 Z660 79),(R (R Z5059 u84 84) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1873,(R (R Z6067 u70 70) u99 99),Z1873,Z1873⟩,⟨(R u49 Z2930 49),(R (R Z6979 u70 70) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5264 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2131 u106 106),(R Z6254 u98 98),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3139 63),(R (R Z7201 u82 82) u85 85),(R u63 Z3139 63),(R u63 Z3139 63)⟩,Z4046⟩⟩,⟨⟨⟨Z249,Z4642,Z249,Z249⟩,⟨(R Z1310 u30 30),Z5720,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6619 u116 116),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3353,(R Z7744 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R Z506 u90 90),(R Z4904 u84 84),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1499 u85 85),(R (R Z5954 u68 68) u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u49 Z2705 49),(R Z6817 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3616⟩,⟨⟨(R u94 Z713 94),(R Z5112 u90 90),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1930,(R Z6100 u70 70),Z1930,Z1930⟩,⟨Z2983,(R Z7037 u82 82),Z2983,Z2983⟩,Z3826⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5294 u42 42) u84 84) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z2274 108),(R Z6336 u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3209,(R (R Z7256 u82 82) u98 98),Z3209,Z3209⟩,(R (R Z4164 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4180,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z972,(R Z5307 u84 84),Z972,Z972⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6404,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u94 Z3219 94),(R Z7289 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z269,(R (R Z4657 u42 42) u106 106),Z269,Z269⟩,⟨Z1351,(R (R Z5725 u42 42) u106 106),Z1351,Z1351⟩,⟨(R u108 Z2493 108),Z6659,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3378,(R (R Z7764 u98 98) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z512,(R Z4924 u84 84),Z512,Z512⟩,⟨(R u94 Z1536 94),(R (R Z5964 u68 68) u82 82),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2719 49),(R Z6828 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3632⟩,⟨⟨(R u15 Z731 15),Z5143,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1941,(R Z6112 u85 85),Z1941,Z1941⟩,⟨Z2992,(R (R Z7044 u82 82) u99 99),Z2992,Z2992⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4342 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,(R (R Z5493 u42 42) u106 106),Z1141,Z1141⟩,⟨Z2338,(R Z6454 u98 98),Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R Z7361 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4710,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,(R (R Z5796 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u113 Z2528 113),(R Z6706 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3456⟩,⟨⟨Z576,Z4980,Z576,Z576⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6006 u68 68),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u63 Z2826 63),(R Z6888 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3668⟩,⟨⟨(R u79 Z752 79),(R Z5211 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2013 104),(R (R Z6174 u82 82) u85 85),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3049 127),(R Z7098 u99 99),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4456,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5563 u90 90),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2362,(R Z6548 u98 98),Z2362,Z2362⟩,⟨(R u63 Z3271 63),(R Z7575 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4765,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1406,Z5828,Z1406,Z1406⟩,⟨(R u49 Z2546 49),(R Z6735 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3505⟩,⟨⟨(R u15 Z630 15),(R (R Z5029 u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z6036 u70 70) u82 82),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6919 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3739⟩,⟨⟨(R u79 Z786 79),(R Z5243 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,(R (R Z6224 u82 82) u116 116),Z2083,Z2083⟩,⟨(R u108 Z3109 108),(R (R Z7173 u82 82) u85 85),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4006⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4546,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1290,(R (R Z5637 u42 42) u106 106),Z1290,Z1290⟩,⟨Z2401,(R Z6587 u99 99),Z2401,Z2401⟩,⟨Z3321,(R (R Z7649 u98 98) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z460,Z4855,Z460,Z460⟩,⟨(R Z1445 u84 84),Z5864,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2654,(R Z6767 u68 68),Z2654,Z2654⟩,Z3575⟩,⟨⟨Z682,(R Z5065 u84 84),Z682,Z682⟩,⟨Z1894,(R Z6086 u70 70),Z1894,Z1894⟩,⟨(R u113 Z2946 113),(R (R (R Z6998 u70 70) u98 98) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3774⟩,⟨⟨Z888,(R (R (R Z5278 u42 42) u84 84) u106 106),Z888,Z888⟩,⟨Z2203,Z6280,Z2203,Z2203⟩,⟨(R u127 Z3162 127),(R (R Z7225 u82 82) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4217 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,(R Z5418 u90 90),Z979,Z979⟩,⟨Z2295,(R Z6412 u98 98),Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R Z7294 u85 85),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4661 u42 42) u106 106),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1366,(R (R Z5734 u42 42) u106 106),Z1366,Z1366⟩,⟨(R u49 Z2509 49),(R Z6667 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R Z7793 u99 99),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4930 u42 42) u84 84) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5972 u68 68) u85 85),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2764,(R (R (R Z6846 u68 68) u98 98) u118 118),Z2764,Z2764⟩,Z3639⟩,⟨⟨(R u15 Z737 15),(R (R Z5158 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1945 u40 40),(R Z6135 u99 99),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7053 u85 85),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4371 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1161 88),(R Z5519 u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2342,Z6472,Z2342,Z2342⟩,⟨(R u127 Z3257 127),(R Z7392 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z354,Z4722,Z354,Z354⟩,⟨Z1394,(R (R Z5800 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u113 Z2532 113),(R (R Z6713 u68 68) u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3463⟩,⟨⟨(R Z588 u44 44),(R (R Z4995 u42 42) u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z6018 u68 68) u116 116),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u127 Z2841 127),(R Z6897 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3684⟩,⟨⟨Z758,(R Z5221 u84 84),Z758,Z758⟩,⟨(R u104 Z2059 104),(R Z6186 u82 82),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3062 127),(R Z7115 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1241,(R (R (R Z5569 u42 42) u90 90) u106 106),Z1241,Z1241⟩,⟨(R Z2369 u42 42),(R (R Z6559 u98 98) u116 116),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3291 127),(R Z7591 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4773 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1410,(R (R Z5842 u42 42) u106 106),Z1410,Z1410⟩,⟨(R u49 Z2550 49),(R (R Z6746 u68 68) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3519⟩,⟨⟨(R u79 Z645 79),(R (R Z5039 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,(R Z6052 u70 70),Z1783,Z1783⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6961 u70 70) u98 98),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3749⟩,⟨⟨(R u79 Z790 79),(R Z5249 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2104 u42 42),(R Z6232 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3119 u116 116),(R Z7184 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4022 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4594 u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1297,Z5662,Z1297,Z1297⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6595 u99 99) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,(R Z7665 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z473,Z4872,Z473,Z473⟩,⟨(R Z1469 u30 30),(R Z5887 u82 82),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2665,(R (R Z6777 u68 68) u118 118),Z2665,Z2665⟩,Z3591⟩,⟨⟨(R Z694 u30 30),(R (R Z5095 u42 42) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1918,(R (R Z6091 u70 70) u116 116),Z1918,Z1918⟩,⟨(R u113 Z2955 113),(R (R Z7013 u70 70) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3800⟩,⟨⟨Z923,(R Z5283 u84 84),Z923,Z923⟩,⟨(R Z2212 u44 44),(R Z6288 u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3182,(R (R Z7235 u82 82) u116 116),Z3182,Z3182⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4237 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,(R (R Z5474 u42 42) u106 106),Z986,Z986⟩,⟨Z2314,(R Z6438 u116 116),Z2314,Z2314⟩,⟨(R u63 Z3241 63),Z7328,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4668 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1375,Z5744,Z1375,Z1375⟩,⟨(R u49 Z2516 49),(R Z6692 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3417,(R (R Z7849 u116 116) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z543 79),(R Z4966 u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5984 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2778 u22 22),(R (R Z6878 u68 68) u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3645⟩,⟨⟨(R u79 Z744 79),Z5168,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,Z6148,Z1977,Z1977⟩,⟨Z3018,(R Z7066 u118 118),Z3018,Z3018⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4390 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1181 u85 85),(R Z5538 u90 90),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2347,(R Z6488 u118 118),Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R Z7397 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4740,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1398,Z5811,Z1398,Z1398⟩,⟨(R u113 Z2537 113),(R (R (R Z6721 u68 68) u70 70) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3488⟩,⟨⟨(R u108 Z604 108),Z5007,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u88 Z1649 88),(R (R Z6024 u68 68) u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 Z2850 127),(R (R Z6904 u70 70) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3699⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z5228 u42 42) u84 84) u90 90) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z6196 u82 82) u98 98),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z3082,(R (R Z7134 u98 98) u116 116),Z3082,Z3082⟩,Z3885⟩⟩,⟨⟨⟨Z146,Z4523,Z146,Z146⟩,⟨Z1254,(R Z5583 u90 90),Z1254,Z1254⟩,⟨Z2382,(R (R Z6564 u98 98) u118 118),Z2382,Z2382⟩,⟨(R u127 Z3295 127),(R Z7596 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4783 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R (R Z5846 u42 42) u106 106),Z1414,Z1414⟩,⟨(R u49 Z2596 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3540⟩,⟨⟨(R u79 Z657 79),Z5051,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1788 u36 36),(R (R Z6062 u70 70) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2926 49),(R (R Z6972 u70 70) u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3760⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5259 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2109,Z6244,Z2109,Z2109⟩,⟨(R u63 Z3128 63),(R (R Z7189 u82 82) u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4630,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1304,(R (R Z5692 u42 42) u106 106),Z1304,Z1304⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6608,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3341,(R (R Z7685 u116 116) u118 118),Z3341,Z3341⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4886 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u94 Z1480 94),Z5922,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2672 u36 36),(R (R (R Z6790 u68 68) u85 85) u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3613⟩,⟨⟨Z704,(R Z5107 u90 90),Z704,Z704⟩,⟨Z1923,(R (R Z6096 u70 70) u118 118),Z1923,Z1923⟩,⟨Z2966,(R (R Z7032 u70 70) u118 118),Z2966,Z2966⟩,Z3816⟩,⟨⟨Z940,(R Z5291 u84 84),Z940,Z940⟩,⟨Z2231,(R (R Z6310 u85 85) u98 98),Z2231,Z2231⟩,⟨(R Z3199 u30 30),(R (R Z7253 u82 82) u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4242 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,(R (R Z5488 u42 42) u106 106),Z1038,Z1038⟩,⟨Z2326,(R Z6444 u118 118),Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z7340 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4680,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1382,Z5751,Z1382,Z1382⟩,⟨(R u49 Z2524 49),Z6700,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3434⟩,⟨⟨(R u79 Z555 79),(R Z4975 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5994 u68 68) u99 99),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2814 63),(R (R Z6882 u68 68) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3661⟩,⟨⟨(R u79 Z748 79),(R (R Z5175 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2001 u40 40),(R Z6164 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3030 63),(R (R Z7072 u85 85) u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3864⟩⟩,⟨⟨⟨(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98),(R Z4418 u90 90),(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98),(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98)⟩,⟨(R u88 Z1216 88),(R Z5555 u90 90),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2352,(R (R Z6535 u98 98) u99 99),Z2352,Z2352⟩,⟨(R u63 Z3267 63),(R (R Z7431 u85 85) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4751 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1402,(R (R Z5819 u42 42) u106 106),Z1402,Z1402⟩,⟨(R u49 Z2542 49),(R (R (R Z6729 u68 68) u70 70) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3495⟩,⟨⟨Z618,Z5011,Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6031 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2860,(R (R Z6913 u70 70) u82 82),Z2860,Z2860⟩,Z3733⟩,⟨⟨(R u15 Z766 15),(R (R Z5234 u84 84) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6204 u82 82),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z3096 u44 44),(R Z7150 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨Z153,Z4530,Z153,Z153⟩,⟨(R Z1283 u90 90),Z5606,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2396 u106 106),(R Z6571 u99 99),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3317,(R Z7632 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z449 65),Z4838,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5850 u42 42) u106 106),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2633 113),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3559⟩,⟨⟨Z669,(R Z5060 u84 84),Z669,Z669⟩,⟨Z1885,(R (R Z6068 u70 70) u99 99),Z1885,Z1885⟩,⟨(R u49 Z2932 49),(R (R Z6980 u70 70) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5265 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2133 u106 106),(R Z6256 u98 98),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3140 63),(R Z7215 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4066 u90 90)⟩⟩,⟨⟨⟨Z251,Z4646,Z251,Z251⟩,⟨(R Z1311 u30 30),Z5721,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2477 u44 44),(R Z6620 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3357,(R (R Z7745 u98 98) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4910,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5955 u68 68) u70 70),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2706 49),(R (R Z6819 u68 68) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3617⟩,⟨⟨(R u94 Z716 94),(R Z5114 u90 90),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1931,(R Z6102 u82 82),Z1931,Z1931⟩,⟨(R Z2986 u42 42),(R (R Z7038 u82 82) u85 85),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3827⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5295 u42 42) u84 84) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6338 u85 85) u116 116),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u94 Z3210 94),(R (R Z7264 u82 82) u99 99),(R u94 Z3210 94),(R u94 Z3210 94)⟩,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4186,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,(R Z5308 u84 84),Z973,Z973⟩,⟨(R u108 Z2287 108),(R Z6409 u98 98),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u94 Z3222 94),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4658 u42 42) u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1362,Z5727,Z1362,Z1362⟩,⟨(R u104 Z2495 104),Z6660,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3380,(R (R (R Z7766 u98 98) u116 116) u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z513 15),(R Z4925 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5966 u68 68),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2738 113),(R (R Z6840 u68 68) u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3633⟩,⟨⟨(R u15 Z732 15),Z5144,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1942,Z6120,Z1942,Z1942⟩,⟨Z3002,(R (R Z7050 u82 82) u116 116),Z3002,Z3002⟩,Z3832⟩⟩,⟨⟨⟨Z35,(R (R Z4344 u42 42) u106 106),Z35,Z35⟩,⟨Z1142,(R Z5509 u90 90),Z1142,Z1142⟩,⟨Z2339,(R Z6456 u98 98),Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R Z7374 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4712,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,(R (R Z5797 u42 42) u106 106),Z1390,Z1390⟩,⟨(R u113 Z2529 113),(R Z6708 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3458⟩,⟨⟨Z579,(R (R Z4984 u42 42) u106 106),Z579,Z579⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6008 u68 68),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u127 Z2834 127),(R Z6889 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3670⟩,⟨⟨(R u79 Z753 79),(R Z5213 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2029 u99 99),(R (R Z6176 u82 82) u85 85),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u127 Z3050 127),(R Z7104 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4482,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1235,(R Z5565 u90 90),Z1235,Z1235⟩,⟨Z2363,(R Z6554 u98 98),Z2363,Z2363⟩,⟨(R u63 Z3272 63),(R Z7576 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4769 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,Z5834,Z1407,Z1407⟩,⟨(R u49 Z2547 49),(R Z6736 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3506⟩,⟨⟨(R u15 Z631 15),Z5032,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1735 u36 36),(R Z6038 u70 70),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6920 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3741⟩,⟨⟨(R u79 Z787 79),(R Z5245 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2096,(R (R Z6226 u82 82) u118 118),Z2096,Z2096⟩,⟨Z3110,(R Z7175 u82 82),Z3110,Z3110⟩,Z4007⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4550,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1291,Z5643,Z1291,Z1291⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6588 u99 99),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3323,(R (R Z7650 u98 98) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z462,Z4856,Z462,Z462⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5874 u68 68),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2656,(R (R Z6769 u68 68) u98 98),Z2656,Z2656⟩,Z3578⟩,⟨⟨Z686,(R (R (R Z5066 u42 42) u84 84) u106 106),Z686,Z686⟩,⟨Z1896,(R Z6087 u70 70),Z1896,Z1896⟩,⟨(R u113 Z2947 113),(R (R (R Z6999 u70 70) u98 98) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3793⟩,⟨⟨(R Z889 u22 22),(R Z5279 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2204,(R Z6282 u116 116),Z2204,Z2204⟩,⟨(R u127 Z3164 127),(R Z7226 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4219 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R (R (R Z5424 u42 42) u90 90) u106 106),Z980,Z980⟩,⟨Z2300,(R Z6414 u99 99),Z2300,Z2300⟩,⟨(R u63 Z3235 63),(R (R Z7304 u85 85) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4662 u42 42) u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1369,(R (R Z5735 u42 42) u106 106),Z1369,Z1369⟩,⟨(R u49 Z2510 49),(R Z6668 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,(R Z7813 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z525 15),(R Z4933 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5978 u68 68),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2767,(R (R Z6847 u68 68) u98 98),Z2767,Z2767⟩,Z3641⟩,⟨⟨(R u15 Z741 15),Z5161,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1948 u40 40),(R Z6136 u99 99),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7055,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4376 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5525 u42 42) u90 90) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2343,(R Z6482 u116 116),Z2343,Z2343⟩,⟨(R u127 Z3258 127),Z7394,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z364,Z4724,Z364,Z364⟩,⟨Z1395,(R (R Z5801 u42 42) u106 106),Z1395,Z1395⟩,⟨(R u113 Z2533 113),(R (R (R Z6714 u68 68) u70 70) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3464⟩,⟨⟨(R Z590 u44 44),Z5003,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1645 94),(R (R Z6020 u68 68) u116 116),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u127 Z2846 127),(R (R Z6899 u70 70) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3686⟩,⟨⟨(R u15 Z759 15),(R (R Z5222 u84 84) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2060 104),(R Z6188 u82 82),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u127 Z3063 127),(R Z7116 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4518,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1242,(R (R (R Z5570 u42 42) u90 90) u106 106),Z1242,Z1242⟩,⟨(R Z2370 u42 42),(R (R Z6560 u98 98) u116 116),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3292 127),(R Z7593 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4776 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1411,(R (R Z5843 u42 42) u106 106),Z1411,Z1411⟩,⟨(R u49 Z2551 49),(R Z6747 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3524⟩,⟨⟨(R u79 Z646 79),(R (R Z5041 u42 42) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1785,(R Z6054 u70 70),Z1785,Z1785⟩,⟨Z2912,(R Z6967 u70 70),Z2912,Z2912⟩,Z3756⟩,⟨⟨Z810,(R Z5250 u84 84),Z810,Z810⟩,⟨(R Z2105 u42 42),(R Z6234 u85 85),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3124,(R (R Z7185 u82 82) u116 116),Z3124,Z3124⟩,(R (R Z4024 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4596 u42 42) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1298,(R (R Z5680 u42 42) u106 106),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6596 u99 99) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,(R Z7682 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z480,Z4877,Z480,Z480⟩,⟨(R Z1470 u30 30),Z5906,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2668 u36 36),(R Z6778 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3593⟩,⟨⟨(R Z695 u30 30),(R Z5102 u90 90),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1919,(R (R Z6092 u70 70) u116 116),Z1919,Z1919⟩,⟨(R u113 Z2956 113),(R (R Z7014 u70 70) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3810⟩,⟨⟨Z924,(R Z5284 u84 84),Z924,Z924⟩,⟨(R Z2214 u44 44),Z6290,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3189,(R (R Z7236 u82 82) u118 118),Z3189,Z3189⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4238 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,Z5477,Z990,Z990⟩,⟨Z2316,(R Z6440 u116 116),Z2316,Z2316⟩,⟨(R u63 Z3242 63),(R Z7330 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4670 u42 42) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1376,Z5746,Z1376,Z1376⟩,⟨(R u49 Z2517 49),(R Z6694 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3418,(R Z7850 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z544 79),(R Z4968 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5990 u68 68) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2806,(R (R Z6879 u68 68) u118 118),Z2806,Z2806⟩,Z3647⟩,⟨⟨(R u79 Z745 79),(R (R Z5172 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1989,Z6156,Z1989,Z1989⟩,⟨(R u63 Z3019 63),Z7067,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4396 u42 42) u90 90) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5540 u90 90),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2348,Z6489,Z2348,Z2348⟩,⟨(R u127 Z3263 127),(R (R Z7413 u85 85) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4744 u42 42) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1399,Z5812,Z1399,Z1399⟩,⟨(R u113 Z2538 113),(R (R Z6723 u68 68) u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3489⟩,⟨⟨(R u108 Z607 108),Z5008,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6027 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2852 127),(R (R Z6905 u70 70) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3703⟩,⟨⟨(R u15 Z763 15),(R (R Z5229 u84 84) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R (R Z6198 u82 82) u99 99),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z3086,(R (R Z7135 u98 98) u118 118),Z3086,Z3086⟩,Z3886⟩⟩,⟨⟨⟨Z147,(R (R Z4525 u42 42) u106 106),Z147,Z147⟩,⟨Z1259,(R Z5585 u90 90),Z1259,Z1259⟩,⟨Z2383,(R Z6566 u98 98),Z2383,Z2383⟩,⟨(R u127 Z3296 127),(R Z7604 u99 99),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4806 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1426,(R (R Z5847 u42 42) u106 106),Z1426,Z1426⟩,⟨(R u49 Z2597 49),(R (R Z6752 u68 68) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3542⟩,⟨⟨(R u79 Z658 79),Z5052,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1789 u36 36),(R (R Z6063 u70 70) u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2927 49),(R Z6974 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3761⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5260 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2128,Z6246,Z2128,Z2128⟩,⟨(R u63 Z3137 63),(R (R Z7190 u82 82) u85 85),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4634,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1308,Z5717,Z1308,Z1308⟩,⟨Z2454,Z6615,Z2454,Z2454⟩,⟨Z3351,(R Z7686 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z486,Z4890,Z486,Z486⟩,⟨(R u94 Z1483 94),Z5930,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2673 u36 36),(R Z6806 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3614⟩,⟨⟨(R u94 Z707 94),(R (R (R Z5108 u42 42) u90 90) u106 106),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1924,(R Z6098 u70 70),Z1924,Z1924⟩,⟨Z2972,(R (R (R Z7034 u70 70) u116 116) u118 118),Z2972,Z2972⟩,Z3817⟩,⟨⟨Z941,(R (R (R Z5292 u42 42) u84 84) u106 106),Z941,Z941⟩,⟨(R Z2241 u99 99),(R (R Z6312 u85 85) u98 98),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3200 u30 30),(R (R (R Z7254 u82 82) u98 98) u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4249 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u22 22),(R (R Z5490 u42 42) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2327,Z6445,Z2327,Z2327⟩,⟨(R u127 Z3249 127),(R Z7341 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4690,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1383,(R (R Z5789 u42 42) u106 106),Z1383,Z1383⟩,⟨(R u113 Z2525 113),(R (R Z6702 u116 116) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3437⟩,⟨⟨(R u79 Z557 79),(R Z4976 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5996 u68 68) u99 99),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2815 63),(R (R Z6883 u68 68) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3663⟩,⟨⟨(R u79 Z749 79),(R (R Z5177 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2002 u40 40),Z6168,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3036 63),(R Z7081 u85 85),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R (R Z4442 u42 42) u106 106),Z88,Z88⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5556 u90 90),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2356,(R (R Z6536 u98 98) u99 99),Z2356,Z2356⟩,⟨(R u63 Z3268 63),(R Z7433 u85 85),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4757,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1403,(R (R Z5820 u42 42) u106 106),Z1403,Z1403⟩,⟨(R u49 Z2543 49),(R (R Z6730 u68 68) u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3496⟩,⟨⟨(R u15 Z619 15),(R (R Z5022 u42 42) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6032 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2870,(R (R (R Z6914 u70 70) u82 82) u116 116),Z2870,Z2870⟩,Z3735⟩,⟨⟨(R u15 Z767 15),(R Z5235 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6212 u82 82),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u108 Z3100 108),(R Z7168 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4000⟩⟩,⟨⟨⟨Z158,Z4534,Z158,Z158⟩,⟨(R Z1285 u90 90),Z5621,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2397 u106 106),(R Z6572 u99 99),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3318,(R (R Z7643 u98 98) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4842 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5851 u42 42) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2635 113),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3566⟩,⟨⟨Z671,(R Z5061 u84 84),Z671,Z671⟩,⟨Z1886,(R Z6071 u70 70),Z1886,Z1886⟩,⟨Z2935,(R Z6981 u70 70),Z2935,Z2935⟩,Z3765⟩,⟨⟨Z878,(R Z5266 u84 84),Z878,Z878⟩,⟨(R Z2134 u106 106),(R Z6260 u99 99),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z7217 u82 82) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4077⟩⟩,⟨⟨⟨Z258,(R (R Z4652 u42 42) u106 106),Z258,Z258⟩,⟨Z1341,Z5722,Z1341,Z1341⟩,⟨(R Z2478 u40 40),(R Z6623 u118 118),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3359,(R (R Z7746 u98 98) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4914 u42 42) u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u94 Z1529 94),(R (R Z5956 u68 68) u70 70),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2707 49),(R Z6825 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3618⟩,⟨⟨(R Z719 u70 70),Z5139,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1932,(R Z6104 u82 82),Z1932,Z1932⟩,⟨Z2987,(R Z7040 u82 82),Z2987,Z2987⟩,Z3828⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5296 u42 42) u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6340 u85 85) u116 116),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u94 Z3213 94),(R (R Z7270 u82 82) u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩,Z4170⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21771 ok21771)
