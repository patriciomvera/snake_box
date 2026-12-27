import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s32728 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391821) (lf 9003001997752602951730) (lf 57349)) (node (lf 2214830105) (lf 6198790635077291409424) (lf 2214830105) (lf 2214830105)) (node (lf 16040714443) (lf 7896161326730020814902) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 120952655151174) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 57728185999399) (lf 95667712540696) (lf 57728185999399) (lf 57728185999399)) (node (lf 135804116164759) (lf 115455096930312) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 16375513096) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 107213658357800) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 1116985074618040360) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 81370840555540) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 9002749779680795328532) (lf 1007735) (lf 1007735))) (node (node (lf 6107144219) (lf 16643981347) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 1008922871206674476) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 14966997074) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 93469628776486) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3391835) (lf 134148203790404) (lf 1335435)) (node (lf 15100813465) (lf 7822176171160722800656) (lf 15100813465) (lf 15100813465)) (node (lf 1728595) (lf 8265096221399022469198) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 990907373118521426) (lf 7852679219) (lf 7852679219))) (node (node (lf 702640716170477700) (lf 878301992559493136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 58827831877675) (lf 8265096191712208519192) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843353) (lf 1004392886252634124) (lf 1843353) (lf 1843353)) (node (lf 17249018041) (lf 7453151215494289850380) (lf 17249018041) (lf 17249018041))) (node (node (lf 117108525670547) (lf 1080956280485314600) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558553) (lf 8264961092519480180776) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 122606552907812) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 828743699860488212) (lf 2023615) (lf 2023615))) (node (node (lf 51129505521685) (lf 963877535123947578) (lf 51129505521685) (lf 51129505521685)) (node (lf 1597507) (lf 8043735274921919152174) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004648) (lf 105015306403890) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522847) (lf 11409063978) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 1098999263142838342) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 131951059927056) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8929188018558074372242) (lf 105013293342740) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306159701) (lf 1099008066416705644) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745239183) (lf 878297595049787416) (lf 11745239183) (lf 11745239183)) (node (lf 11142328850567594852366) (lf 100066027552796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029675210) (lf 945832893937762316) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 120955675049996) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 119857706909740) (lf 5838921751) (lf 5838921751)) (node (lf 106115288604825) (lf 9150593959243499175976) (lf 106115288604825) (lf 106115288604825)) (node (lf 106994141370981130044981282) (lf 1062972118612672548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 945837292588253204) (lf 17249050873) (lf 17249050873))) (node (node (lf 10805813389) (lf 1116998271643877440) (lf 10805813389) (lf 10805813389)) (node (lf 1663051) (lf 119859653066816) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1004413779926663224) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 12348604472) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740061023700435124228) (lf 3277173) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005338443943) (lf 7084252369413516525592) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295916693) (lf 105014769303560) (lf 14295916693) (lf 14295916693)) (node (lf 1135043461982863572) (lf 747687700647411720) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10805715085) (lf 10940022812) (lf 10805715085) (lf 10805715085)) (node (lf 11289920815357025861650) (lf 8265105201110486532124) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510321749) (lf 9932890132) (lf 6510321749) (lf 6510321749)) (node (lf 16980599021) (lf 945832893065248780) (lf 16980599021) (lf 16980599021))) (node (node (lf 10330428900450345598996) (lf 13087719478) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16845856947) (lf 16643981356) (lf 16845856947) (lf 16845856947)) (node (lf 8929278100447367282850) (lf 860285396771553322) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 11006705700) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 981902379597906006) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5033730061) (lf 123159664394326) (lf 5033730061) (lf 5033730061)) (node (lf 138554371817700) (lf 115455096930372) (lf 138554371817700) (lf 138554371817700)) (node (lf 3473729) (lf 15838576710) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286727) (lf 3457359) (lf 101162049634360) (lf 286727)) (node (lf 2214797329) (lf 7600743184681767469072) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998050958) (lf 9150512907644345892928) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946281) (lf 129755190755398) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 3441023) (lf 13624500363) (lf 13624500363)) (node (lf 57727112224777) (lf 119856968712216) (lf 57727112224777) (lf 57727112224777)) (node (lf 16711868629) (lf 122610311200776) (lf 16711868629) (lf 16711868629)) (node (lf 2039929) (lf 111055641018376) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496403) (lf 837761900606865448) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669479) (lf 8264925063722461151272) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008927827197329564) (lf 1098983322371915796) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 909407) (lf 9002758786880050085908) (lf 909407) (lf 909407))) (node (node (lf 10537361547) (lf 878304194132918326) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 1008926169741606956) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 1564776) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 11140923430) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 1098989367538040900) (lf 7158066364012550996100)) (node (lf 8265006124671490523280) (lf 9150341744470226436112) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 63228026200147) (lf 9150593980134220103758) (lf 63228026200147) (lf 63228026200147)) (node (lf 7718199347) (lf 1062964973599031378) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771370446980) (lf 878307490117713936) (lf 85771370446980) (lf 85771370446980)) (node (lf 837765199679471754) (lf 92369446043676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51133398278219) (lf 9396019212) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 90169349013516) (lf 8389615723) (lf 8389615723))) (node (node (lf 702645114753925252) (lf 107214061027372) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136281) (lf 7896071247040891846696) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401457348640) (lf 909832139095752740) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 9445859000902036996286) (lf 909808493555908628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164982626875818004) (lf 1135009371618508858) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 680003) (lf 123157516910646) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 990889780932476978) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 129753781469226) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3211625) (lf 8707809069770579001418) (lf 1105927)) (node (lf 1026913085091496068) (lf 8265006115321614434320) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132995625029) (lf 12818571332) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087124272316500) (lf 9395339272) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222791) (lf 927848735823216664) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 123155772080156) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956382669815962) (lf 1004423672578670604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 828739301813977100) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429659287) (lf 138549404860460) (lf 14429659287) (lf 14429659287)) (node (lf 864792845495894168) (lf 864786790262095916) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1876163) (lf 1004400584578973734) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 1098959680724336660) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572181645) (lf 954876383787122766) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979639883) (lf 138551351017536) (lf 58829979639883) (lf 58829979639883)) (node (lf 8389501035) (lf 1004423675531460664) (lf 8389501035) (lf 8389501035)) (node (lf 3424567) (lf 12348883000) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 100617059360903) (lf 9150287705672744402968) (lf 100617059360903) (lf 100617059360903)) (node (lf 16443482325) (lf 105015708942344) (lf 16443482325) (lf 16443482325)) (node (lf 2023543) (lf 90166933094408) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 864780749122306076) (lf 1812111379) (lf 1812111379)) (node (lf 837769598262853778) (lf 9298167905236374257692) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321693) (lf 105013293121556) (lf 6510321693) (lf 6510321693)) (node (lf 17249050869) (lf 8707773006888699510796) (lf 17249050869) (lf 17249050869))) (node (node (lf 101715094462613) (lf 12886237248) (lf 101715094462613) (lf 101715094462613)) (node (lf 102816351084699) (lf 954863182198259756) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 12819251250) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 909817289648930852) (lf 3383707) (lf 3383707))) (node (node (lf 1564833) (lf 1008926174237950042) (lf 1564833) (lf 1564833)) (node (lf 7315628101) (lf 131956025983066) (lf 7315628101) (lf 7315628101)) (node (lf 7584211047) (lf 12818645060) (lf 7584211047) (lf 7584211047)) (node (lf 3178821) (lf 13556842570) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 8707773031077955321912) (lf 1204357)) (node (lf 6509830161) (lf 6198808649475800924176) (lf 6509830161) (lf 6509830161)) (node (lf 16175079631) (lf 9150539929242110165056) (lf 16175079631) (lf 16175079631)) (node (lf 1657395039200723052) (lf 134155384815686) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140957189) (lf 107214597963811) (lf 1140957189) (lf 1140957189)) (node (lf 101166412513444) (lf 138548666662936) (lf 101166412513444) (lf 101166412513444)) (node (lf 2040023) (lf 129757338238984) (lf 2040023) (lf 2040023)) (node (lf 13872528070710259515448) (lf 134148203773960) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 46731190509573) (lf 954855490918711336) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968320663) (lf 113260972589096) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232471708) (lf 12819136548) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105583) (lf 9932668948) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 963877534855512118) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 105564793733166) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 15838576735) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 8707691956389057855526) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 120953259130948) (lf 2483101701)) (node (lf 417827) (lf 927820693310373904) (lf 417827) (lf 417827)) (node (lf 102158438002440724053245970) (lf 9298167936022699835476) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 1099000918718709842) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973575) (lf 963877532305375248) (lf 1140973575) (lf 1140973575)) (node (lf 8633913991695749628042) (lf 8043537106642709839900) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003542139091) (lf 860288693293219852) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 747674510937079820) (lf 8255135803) (lf 8255135803))) (node (node (lf 954848892909928580) (lf 1597484) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279021593) (lf 9298023796645367906344) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843421) (lf 1004418176631062564) (lf 1843421) (lf 1843421)) (node (lf 8658067553) (lf 1062930883168206868) (lf 8658067553) (lf 8658067553))) (node (node (lf 86322065875085) (lf 954870336271843392) (lf 86322065875085) (lf 86322065875085)) (node (lf 5704818693) (lf 105565599039546) (lf 5704818693) (lf 5704818693)) (node (lf 16040960235) (lf 1062972119552196658) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 101167015591986) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 9003002010946742485066) (lf 4765048839)) (node (lf 30239321546759) (lf 8855391997673941401616) (lf 30239321546759) (lf 30239321546759)) (node (lf 46734814781461) (lf 76972189384712) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320661) (lf 76972793364488) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1187857) (lf 981891931351760920) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260750) (lf 7822284264148849655836) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057755) (lf 1062926485121916940) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619436) (lf 8707691942095406694412) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429642887) (lf 13087653934) (lf 14429642887) (lf 14429642887)) (node (lf 9150449853405433495704) (lf 12482723884) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1892547) (lf 1004413778718703654) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 93469494558756) (lf 17248821441) (lf 17248821441))) (node (node (lf 270363) (lf 1008919579315667022) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 138552290541646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389501029) (lf 1098983324787834936) (lf 8389501029) (lf 8389501029)) (node (lf 3359035) (lf 13556596804) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2885804043) (lf 3539321) (lf 2885804043) (lf 2885804043)) (node (lf 8486285992611741450374) (lf 7822176175558769311768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1098999269653364884) (lf 6375899144) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 11408850952) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 954870333855924252) (lf 5570453523) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 819747494782402600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 81370236370964) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527069) (lf 990868890815528972) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805780629) (lf 14228676692) (lf 10805780629) (lf 10805780629)) (node (lf 16980074653) (lf 954868679756480556) (lf 16980074653) (lf 16980074653)) (node (lf 7315693605) (lf 778308) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 1062939679261229092) (lf 3293449) (lf 3293449))) (node (node (lf 1564827) (lf 1135026965952036954) (lf 1564827) (lf 1564827)) (node (lf 1495254456089526340) (lf 136354475212896) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7449731119) (lf 129757338239044) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 129756465823826) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1062950674377801784) (lf 1204359)) (node (lf 12953329821) (lf 8855139796094808195088) (lf 12953329821) (lf 12953329821)) (node (lf 1843345) (lf 9298167925027583557696) (lf 1843345) (lf 1843345)) (node (lf 17248952557) (lf 1062960575552520266) (lf 17248952557) (lf 17248952557))) (node (node (lf 3020005381) (lf 89619861700624) (lf 3020005381) (lf 3020005381)) (node (lf 12349415588) (lf 9150449835259330035736) (lf 12349415588) (lf 12349415588)) (node (lf 16711950549) (lf 666609717040283660) (lf 16711950549) (lf 16711950549)) (node (lf 16712130745) (lf 6051198665889813790732) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182981044251920580612) (lf 981877088682983464) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 131952670539816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 828752497765449764) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 120956211920916) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 1135014320695902262) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441222253865320480) (lf 138550143057966) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66527500754985) (lf 16376389748) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522845) (lf 9002956955159259398182) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 134148204068932) (lf 4630618117)) (node (lf 1466531) (lf 105562780467216) (lf 1466531) (lf 1466531)) (node (lf 133605361361107) (lf 9298167939321234718810) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315699) (lf 129755190755432) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 1080971122617221136) (lf 5301723143) (lf 5301723143)) (node (lf 59926403915789) (lf 864776894657429532) (lf 59926403915789) (lf 59926403915789)) (node (lf 138003407855819) (lf 105012756267020) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598971) (lf 9395798028) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910023) (lf 107215269134380) (lf 1677910023) (lf 1677910023)) (node (lf 136902151184567) (lf 9150539916047970631720) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843361) (lf 105014367158308) (lf 1843361) (lf 1843361)) (node (lf 8658034753) (lf 8117477200926966628372) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832345243) (lf 981891934036115520) (lf 14832345243) (lf 14832345243)) (node (lf 12027736550504854511682) (lf 136351925076026) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 122607895085112) (lf 16040943819) (lf 16040943819)) (node (lf 3391789) (lf 11946229810) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13745036271623) (lf 3482023) (lf 1098993765584797778) (lf 13745036271623)) (node (lf 88859811084653856798556166) (lf 8855419019271705673744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327672045589) (lf 122605478772744) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641205973) (lf 828743699054886920) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1224996691971784716) (lf 756694358065217564) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 32439284424723) (lf 9150512887853136592924) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398294557) (lf 860277698713649172) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 990868890010025996) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13745439023113) (lf 963877534318641198) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751532957909018) (lf 14362001452) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925283) (lf 1062972118746890278) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 11006427172) (lf 3195139) (lf 3195139))) (node (node (lf 221207) (lf 981901280086278228) (lf 221207) (lf 221207)) (node (lf 1053962173196812426) (lf 131955623329876) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 14965850180) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3350935) (lf 15838576708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 31338833174565) (lf 954846689523761176) (lf 31338833174565) (lf 31338833174565)) (node (lf 12618104422856248573974) (lf 14965850120) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130775) (lf 13556596744) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 1008895937198424092) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 954855485616783400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103322218715) (lf 945837291984273428) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131228) (lf 90169885884436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (node (lf 138551351525532) (lf 1008919572671741996) (lf 138551351525532) (lf 138551351525532)) (node (lf 16443613413) (lf 13556768842) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 9002956954059747770404) (lf 3457297) (lf 3457297))) (node (node (lf 1826967) (lf 1135030262339436640) (lf 1826967) (lf 1826967)) (node (lf 61028197556295) (lf 138555109113976) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 122609103093830) (lf 16175194287) (lf 16175194287)) (node (lf 3293511) (lf 134155183489116) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 909828284765208632) (lf 155653)) (node (lf 2214830097) (lf 684626311150501904) (lf 2214830097) (lf 2214830097)) (node (lf 13893197967) (lf 9150539923744552026166) (lf 13893197967) (lf 13893197967)) (node (lf 16040714415) (lf 122610311200838) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 57727112241161) (lf 100065759117336) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568553951382) (lf 122609640030216) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 101159633616904) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 878297596123529256) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 1134999473395957800) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 1062954525352886292) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 91269397528596) (lf 1007727) (lf 1007727))) (node (node (lf 3959644179) (lf 16643981379) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 1080980466318344236) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 14765514844) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 101166210285606) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3440987) (lf 945866977925742660) (lf 1597579)) (node (lf 12953329809) (lf 8043537100045640073232) (lf 12953329809) (lf 12953329809)) (node (lf 50033618231379) (lf 8043744299713359953998) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896947) (lf 1004423677276291154) (lf 7986896947) (lf 7986896947))) (node (node (lf 702640716170477700) (lf 837759150552727568) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32438747488267) (lf 9150539907251877609496) (lf 32438747488267) (lf 32438747488267)) (node (lf 2039961) (lf 1004393985764278284) (lf 2039961) (lf 2039961)) (node (lf 1153058410315284664) (lf 7748299120674179547148) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86321931657349) (lf 1080971124227833896) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023607) (lf 7822257249148155150376) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 105014366879780) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 7748461254658811691028) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 981891933633462330) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 9298167915131978907694) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 122607492448306) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178789) (lf 11409080362) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3309923) (lf 1099008059235991622) (lf 11074117765)) (node (lf 125905424130181) (lf 136349106503696) (lf 125905424130181) (lf 125905424130181)) (node (lf 8929206032956583854226) (lf 122606687084582) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329415253) (lf 666609712007053320) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892722831) (lf 13087473688) (lf 13892722831) (lf 13892722831)) (node (lf 11142328850567594819598) (lf 105563585773596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191345281055680184474) (lf 1004418175020449804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 9396092940) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893331) (lf 119859854393388) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184553) (lf 9298167911833444024360) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892581) (lf 1098983323445657636) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 9002956945263654748180) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506840682637) (lf 1116999922857476160) (lf 121506840682637) (lf 121506840682637)) (node (lf 6107553867) (lf 123158187999296) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 1004418177973239864) (lf 1941613) (lf 1941613)) (node (lf 3162419) (lf 111063023042616) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061028098481635332) (lf 3309941) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 100616656707719) (lf 7600761203478323494936) (lf 100616656707719) (lf 100616656707719)) (node (lf 134705007206611) (lf 1564680) (lf 134705007206611) (lf 134705007206611)) (node (lf 1117027414004498644) (lf 11006148616) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 87970662170764) (lf 13087506460) (lf 87970662170764) (lf 87970662170764)) (node (lf 102816619585683) (lf 8265123215508996046876) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057749) (lf 14966489108) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599005) (lf 1098955282677547020) (lf 16980599005) (lf 16980599005))) (node (node (lf 10330428896601853558792) (lf 12483584058) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550758555) (lf 16912449580) (lf 12550758555) (lf 12550758555)) (node (lf 1876069) (lf 105014769516586) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 129753378816036) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 1008923977362178134) (lf 1319067) (lf 1319067)) (node (lf 7315628107) (lf 131955757547606) (lf 7315628107) (lf 7315628107)) (node (lf 138554573168868) (lf 122609640030276) (lf 138554573168868) (lf 138554573168868)) (node (lf 3506497) (lf 16375513158) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 1062950674377506872) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 8264825971336519286800) (lf 4362346521) (lf 4362346521)) (node (lf 1843407) (lf 9298086860234290741312) (lf 1843407) (lf 1843407)) (node (lf 13577380161132323242088) (lf 129749620613190) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 57728185999369) (lf 123155503644696) (lf 57728185999369) (lf 57728185999369)) (node (lf 1843415) (lf 6980100104) (lf 1843415) (lf 1843415)) (node (lf 70926621122665) (lf 115454224400392) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46731190509587) (lf 878304193193394216) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669463) (lf 100066832859176) (lf 135802102669463) (lf 135802102669463)) (node (lf 9298167940976811344028) (lf 1099000914557960212) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138689183988937637950) (lf 93468420816916) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 864791194952532022) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 1080987063388209196) (lf 1564859) (lf 1564859)) (node (lf 7449927751) (lf 852063) (lf 7449927751) (lf 7449927751)) (node (lf 3490073) (lf 129753513033766) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3178845) (lf 990907372917112900) (lf 1089541)) (node (lf 303139) (lf 783705503087034384) (lf 303139) (lf 303139)) (node (lf 50033618214931) (lf 8265123246295321624660) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577896691) (lf 1062964968028889170) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771571798148) (lf 927831143100301328) (lf 85771571798148) (lf 85771571798148)) (node (lf 1053944579064422562) (lf 7084306414808068325404) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 104576584825608357357961242) (lf 14966423564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 738667309266403340) (lf 8389615707) (lf 8389615707))) (node (node (lf 7822122132367603810436) (lf 360483) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953443865) (lf 8043645199630836695080) (lf 35737953443865) (lf 35737953443865)) (node (lf 12987084341976450695200) (lf 1004413778584485924) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 945837291111743508) (lf 2105473) (lf 2105473))) (node (node (lf 10478164982626875817996) (lf 1135014320964337722) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663171) (lf 131953610063926) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 105015306682418) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 134151828045866) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3260777) (lf 9002956974950468698186) (lf 2617319431)) (node (lf 125355399856260) (lf 9150449830861283524624) (lf 125355399856260) (lf 125355399856260)) (node (lf 64327672045651) (lf 14965850175) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101522781798484) (lf 828739301008310280) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706439) (lf 954870333587488792) (lf 13892706439) (lf 13892706439)) (node (lf 131403384938639) (lf 131951865233436) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810525) (lf 105012756545548) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 7453313345080875483148) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159251) (lf 11677319203) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780456) (lf 1008901980485435436) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876131) (lf 1004403883113906214) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 91270471270436) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345237) (lf 963883583041880142) (lf 14832345237) (lf 14832345237)) (node (lf 50033081278475) (lf 116562057658446) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389533805) (lf 101162049855544) (lf 8389533805) (lf 8389533805)) (node (lf 3506487) (lf 129754720993336) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1812045835) (lf 3424633) (lf 1812045835) (lf 1812045835)) (node (lf 127005875364007) (lf 756688303235072024) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832803989) (lf 101161445556232) (lf 14832803989) (lf 14832803989)) (node (lf 8121147507) (lf 11140382728) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422724115) (lf 878307490923020316) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376620322978) (lf 9150666010240467468316) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057693) (lf 81370236354580) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653533) (lf 9002920912068589207564) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10268893333) (lf 12885450816) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 1008906378532012076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 12819300408) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 945846087204765732) (lf 3178761) (lf 3178761))) (node (node (lf 1826977) (lf 1008926176385433690) (lf 1826977) (lf 1826977)) (node (lf 6241689613) (lf 136354072559706) (lf 6241689613) (lf 6241689613)) (node (lf 7584211023) (lf 6980100164) (lf 7584211023) (lf 7584211023)) (node (lf 3195205) (lf 129755928952906) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 9002956965054864048184) (lf 1335429)) (node (lf 6510092321) (lf 85771570872336) (lf 6510092321) (lf 6510092321)) (node (lf 15101190289) (lf 9298113881832055013440) (lf 15101190289) (lf 15101190289)) (node (lf 1657395039200723048) (lf 945866978798223434) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 24740957921293) (lf 107215269134371) (lf 24740957921293) (lf 24740957921293)) (node (lf 11342758052) (lf 8264961083723387158552) (lf 11342758052) (lf 11342758052)) (node (lf 1761433) (lf 134153237331976) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259417144) (lf 990902974870536200) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182728842672787832836) (lf 954870334661230632) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 116559507521576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 11006631972) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 9932685332) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 981891933365026870) (lf 12550627467) (lf 12550627467)) (node (lf 1441187619047669792) (lf 116559910174766) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040911015) (lf 15839518828) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 945847186716393510) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 1062970465587003460) (lf 4630585349)) (node (lf 1351843) (lf 954842291477250064) (lf 1351843) (lf 1351843)) (node (lf 102158438020455122562727954) (lf 9298239993616737894484) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 120953259155548) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 981891930814890000) (lf 3154255887) (lf 3154255887)) (node (lf 24741897609229) (lf 8264898035527627112476) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510733439131) (lf 105012756250636) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 93467883945996) (lf 16980599027) (lf 16980599027))) (node (node (lf 954848893111279748) (lf 102265520603180) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 94300641436780481776779288) (lf 8265069178910537269288) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 15101304993) (lf 990896932388569124) (lf 15101304993) (lf 15101304993)) (node (lf 8658067521) (lf 1098959680724041748) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361557) (lf 963875884313002048) (lf 10537361557) (lf 10537361557)) (node (lf 11953940565910645915652) (lf 116560715481146) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 1098983324385181746) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 11945934898) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 1062960569982451786) (lf 11208351879)) (node (lf 56628540153895) (lf 8265105194513416765456) (lf 56628540153895) (lf 56628540153895)) (node (lf 64327135158293) (lf 122604941836296) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 1062926485121237000) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9346855575561) (lf 1008913529116033048) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 8265006121918684200988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555816989) (lf 1062972117002059788) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619420) (lf 9002839847275296391180) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429905047) (lf 878301994572759086) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120665752) (lf 12885426220) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1892515) (lf 1004418176765280294) (lf 1892515) (lf 1892515)) (node (lf 9482761497348356702400) (lf 97867541135396) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 270359) (lf 1080977173353726030) (lf 270359) (lf 270359)) (node (lf 1053962173398212802) (lf 117661971955796) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389500973) (lf 1099000916973879352) (lf 8389500973) (lf 8389500973)) (node (lf 3391803) (lf 14093533252) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033287691) (lf 3187075) (lf 5033287691) (lf 5033287691)) (node (lf 8486322021408760414342) (lf 8264898033328603856920) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1761367) (lf 14965833736) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 11945787400) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 963877533110681628) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 837761893560320040) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 122605479182356) (lf 8389369885) (lf 8389369885)) (node (lf 16980549869) (lf 8707854071681992327180) (lf 16980549869) (lf 16980549869))) (node (node (lf 12416393365) (lf 14362894422) (lf 12416393365) (lf 12416393365)) (node (lf 16980123805) (lf 1008911876090232876) (lf 16980123805) (lf 16980123805)) (node (lf 7852564549) (lf 1826884) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 1098968476817063972) (lf 3326217) (lf 3326217))) (node (node (lf 1826971) (lf 1080987066810892384) (lf 1826971) (lf 1826971)) (node (lf 1495254456089526284) (lf 138553498501216) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16175194347) (lf 134153237332036) (lf 16175194347) (lf 16175194347)) (node (lf 3162439) (lf 134154512400466) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 9003074058645175894072) (lf 1335431)) (node (lf 15100813469) (lf 756683905188560912) (lf 15100813469) (lf 15100813469)) (node (lf 1974417) (lf 9150666030031676768320) (lf 1974417) (lf 1974417)) (node (lf 140753663541484) (lf 1062960569982378058) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3020136461) (lf 878297594512916496) (lf 3020136461) (lf 3020136461)) (node (lf 1400875) (lf 9298023787849274884120) (lf 1400875) (lf 1400875)) (node (lf 2040021) (lf 1004384090159480844) (lf 2040021) (lf 2040021)) (node (lf 17249018101) (lf 81373255860236) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182981046450943836164) (lf 981891932425502760) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 136350717116456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 1004403882979688484) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 9932963860) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 864793393975787578) (lf 1286173) (lf 1286173)) (node (lf 12953526433) (lf 7822239238048180518958) (lf 12953526433) (lf 12953526433)) (node (lf 66528037642281) (lf 105015306387506) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 9003001991155533185062) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 1099008059235991620) (lf 2483200005)) (node (lf 1351717) (lf 116557896908816) (lf 1351717) (lf 1351717)) (node (lf 133605361377491) (lf 9150666047623862812768) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 129749620686943) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 1134996725959720976) (lf 5301985295) (lf 5301985295)) (node (lf 1351139264859291660) (lf 1008892084880769052) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 120410684874907) (lf 76972189859852) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846315739) (lf 9395814412) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 113260637044780) (lf 3691192343) (lf 3691192343)) (node (lf 101717107875993) (lf 9298113868637915480104) (lf 101717107875993) (lf 101717107875993)) (node (lf 843877) (lf 90166933577764) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 8707773011286746021908) (lf 8657969249) (lf 8657969249))) (node (node (lf 88521223348365) (lf 1008911880586788928) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027664488512300269574) (lf 113262583201856) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943787) (lf 105015709057080) (lf 16040943787) (lf 16040943787)) (node (lf 3457325) (lf 129754318340146) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13745036271621) (lf 3506545) (lf 1062970465587101788) (lf 13745036271621)) (node (lf 88859811120682653817520134) (lf 9150666003643397701648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135043605) (lf 105014366601224) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 81368424022024) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1224996691971784712) (lf 878294296783290396) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 63225878470707) (lf 8043735265026314502172) (lf 63225878470707) (lf 63225878470707)) (node (lf 8389369947) (lf 1004392886789505044) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 76972793823244) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 18143619751945) (lf 981891932828155950) (lf 18143619751945) (lf 18143619751945)) (node (lf 11585104751532957843482) (lf 14630469676) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990851) (lf 1099000915765919782) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 111061680865316) (lf 3219847) (lf 3219847))) (node (node (lf 221199) (lf 1008922877850550356) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 136353669906516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 111063492804676) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375425) (lf 16375513156) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 22542605918217) (lf 1008889885857513496) (lf 22542605918217) (lf 22542605918217)) (node (lf 16577650899) (lf 111063492804616) (lf 16577650899) (lf 16577650899)) (node (lf 16712130743) (lf 14764703752) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 963862685005742120) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709890977949) (lf 990896931314827284) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056891) (lf 738671707312914452) (lf 1056891) (lf 1056891))) (node (node (lf 1946378259) (lf 15033983072) (lf 1946378259) (lf 1946378259)) (node (lf 16912957596) (lf 1117005965339246636) (lf 16912957596) (lf 16912957596)) (node (lf 15906676901) (lf 14966931530) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 8707854084876131860516) (lf 3490065) (lf 3490065))) (node (node (lf 1564815) (lf 1135030264486920288) (lf 1564815) (lf 1564815)) (node (lf 12322848423038629232654) (lf 7822257256844736544822) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040943823) (lf 115461539381318) (lf 16040943823) (lf 16040943823)) (node (lf 3342663) (lf 15838576744) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 945857082321043512) (lf 286725)) (node (lf 4362346525) (lf 83572547584016) (lf 4362346525) (lf 4362346525)) (node (lf 16040714383) (lf 8043735281518988918842) (lf 16040714383) (lf 16040714383)) (node (lf 8855513644349823500462) (lf 12818645062) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (node (lf 31338833158153) (lf 105563317338136) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101255893) (lf 120959097602056) (lf 15101255893) (lf 15101255893)) (node (lf 16577650871) (lf 101162049536008) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 95668786282536) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053717661) (lf 1062930883168428052) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007711) (lf 747678906567671828) (lf 1007711) (lf 1007711))) (node (node (lf 6107389979) (lf 16912769148) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 1117009263874179116) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 14764728412) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 11140628518) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3473755) (lf 990902974870536260) (lf 1335443)) (node (lf 15100813457) (lf 8264898028930557345808) (lf 15100813457) (lf 15100813457)) (node (lf 63227757764691) (lf 8265105228598277226574) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255332435) (lf 115461539561554) (lf 8255332435) (lf 8255332435))) (node (node (lf 79174300680324) (lf 878304191582781456) (lf 79174300680324) (lf 79174300680324)) (node (lf 58827831894059) (lf 9150593950447406153752) (lf 58827831894059) (lf 58827831894059)) (node (lf 1117015867253227672) (lf 860280996711710732) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2056315) (lf 8707529812508821061644) (lf 2056315) (lf 2056315))) (node (node (lf 117108525703317) (lf 1116985077504344104) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772715033) (lf 7600923341861002149928) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843297) (lf 90166329393188) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 9002839851673342902292) (lf 1958079) (lf 1958079))) (node (node (lf 10477894764999764770828) (lf 1008908582051905594) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 581699) (lf 105565330604086) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 945860937054306354) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195173) (lf 120957688315946) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3342691) (lf 8117513259410799607882) (lf 11074183301)) (node (lf 92370051022980) (lf 138548129792016) (lf 92370051022980) (lf 92370051022980)) (node (lf 8929206034056095482002) (lf 1826879) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 738667307118723080) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 878301993096364056) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 116558702215196) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675162) (lf 990896930777956364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 129751768203276) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893319) (lf 123151745122339) (lf 10268893319) (lf 10268893319)) (node (lf 136902151184537) (lf 9150666016837537234984) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925349) (lf 1099000915631702052) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 8707854076080038838292) (lf 17249050849) (lf 17249050849))) (node (node (lf 14832378013) (lf 1135012670153392192) (lf 14832378013) (lf 14832378013)) (node (lf 7181295691) (lf 131954281152576) (lf 7181295691) (lf 7181295691)) (node (lf 7584194667) (lf 990896933730746424) (lf 7584194667) (lf 7584194667)) (node (lf 3277107) (lf 115461069619256) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740061028098951421958) (lf 3342709) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127005875314855) (lf 8264843990133075312664) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510330785941) (lf 778248) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135041812513980628) (lf 828752495148040200) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1204243) (lf 837759151358033948) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 9298140883638609985564) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555767837) (lf 860285395295158292) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 7748542315054057996300) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345598984) (lf 13087752250) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16845856939) (lf 864791188308672556) (lf 16845856939) (lf 16845856939)) (node (lf 7315726437) (lf 1062972119015325738) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 134151425392676) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 1080981571400237142) (lf 1319063) (lf 1319063)) (node (lf 6241738765) (lf 136353804124246) (lf 6241738765) (lf 6241738765)) (node (lf 1957999) (lf 120952655151172) (lf 1957999) (lf 1957999)) (node (lf 3522881) (lf 115462277578826) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 1098979471933341752) (lf 1106053)) (node (lf 6509830169) (lf 8855121781696298680336) (lf 6509830169) (lf 6509830169)) (node (lf 1974479) (lf 8265096213702441074752) (lf 1974479) (lf 1974479)) (node (lf 13577380161132323242088) (lf 129757338239046) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140957195) (lf 3506559) (lf 1140957195) (lf 1140957195)) (node (lf 101716168335525) (lf 131951596797976) (lf 101716168335525) (lf 101716168335525)) (node (lf 16711950551) (lf 129755190755336) (lf 16711950551) (lf 16711950551)) (node (lf 66528306077753) (lf 6979878920) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944596496389) (lf 864783498371137576) (lf 15944596496389) (lf 15944596496389)) (node (lf 100617327796375) (lf 102265856147496) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520860) (lf 1004393987374891044) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 97866467393556) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 878307492667850806) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 1117015860944044076) (lf 1564855) (lf 1564855)) (node (lf 7449927719) (lf 1826920) (lf 7449927719) (lf 7449927719)) (node (lf 3522841) (lf 828753595465138214) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3244381) (lf 115455700910148) (lf 872488965)) (node (lf 319523) (lf 9664036880) (lf 319523) (lf 319523)) (node (lf 102158438020456222141603906) (lf 8855446078252865290324) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 1062972121699680338) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 927848735286345744) (lf 1171471) (lf 1171471)) (node (lf 1053937981793255562) (lf 7822176177757792567324) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 104576584825608357357895706) (lf 860285394758287372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 91268860657676) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848893111279762) (lf 1335340) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 66524816023593) (lf 8265006128515753967656) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450695200) (lf 945860936114782244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 990873288056537108) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164980977407000588) (lf 927847087293972544) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1728707) (lf 136351656640566) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 1062954527366152242) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 909820588183814186) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 990902975675990090) (lf 4764803079)) (node (lf 1368103) (lf 8265069165716397735952) (lf 1368103) (lf 1368103)) (node (lf 51132995624981) (lf 134153237332063) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250566740) (lf 76970377445384) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892968591) (lf 963859940656201752) (lf 13892968591) (lf 13892968591)) (node (lf 855780147877691534) (lf 136349911810076) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555817045) (lf 76972794044428) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366109) (lf 8117396131735627300876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 11678277678) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780440) (lf 1135002771930857516) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925351) (lf 122606687125542) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 6789149506826970382372) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832345229) (lf 981897981551394894) (lf 14832345229) (lf 14832345229)) (node (lf 58829174300683) (lf 131955220676686) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727060930605) (lf 1062950674377728056) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522871) (lf 134152767569976) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 6715398561535624495238) (lf 92369177608216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16443416725) (lf 122607894986760) (lf 16443416725) (lf 16443416725)) (node (lf 8121147495) (lf 828753594659684360) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 927831143905607708) (lf 5570207763) (lf 5570207763)) (node (lf 1089971177395601554) (lf 783718697226567720) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389369941) (lf 122605479165972) (lf 8389369941) (lf 8389369941)) (node (lf 17249050861) (lf 8117513225325939146764) (lf 17249050861) (lf 17249050861))) (node (node (lf 12416393367) (lf 13087801408) (lf 12416393367) (lf 12416393367)) (node (lf 12953542813) (lf 954865381221548076) (lf 12953542813) (lf 12953542813)) (node (lf 7852630117) (lf 14966784056) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 990882084149559332) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 1080983770423492698) (lf 1269911) (lf 1269911)) (node (lf 7315431437) (lf 138553095848026) (lf 7315431437) (lf 7315431437)) (node (lf 7584210991) (lf 129755190755396) (lf 7584210991) (lf 7584210991)) (node (lf 3260741) (lf 134153975529546) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 8707854095871248138296) (lf 1597573)) (node (lf 10805813401) (lf 7822122127965194256400) (lf 10805813401) (lf 10805813401)) (node (lf 16174932113) (lf 8855446067257749012544) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200706664) (lf 1004418179181199434) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1946296333) (lf 734172510832263184) (lf 1946296333) (lf 1946296333)) (node (lf 101166412513444) (lf 7600923333064909127704) (lf 101166412513444) (lf 101166412513444)) (node (lf 16711868569) (lf 134155384815624) (lf 16711868569) (lf 16711868569)) (node (lf 16712130805) (lf 1062960569982205960) (lf 16712130805) (lf 16712130805))) (node (node (lf 83418980732527781374738436) (lf 963862690173468712) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 119858042454056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 14966620196) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 111060607123476) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 1008913531129298998) (lf 14698111115) (lf 14698111115)) (node (lf 1441222253865320504) (lf 123156980039726) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16577781927) (lf 16376127604) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 1098969576328691750) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1098999263142838340) (lf 1409392645)) (node (lf 1368227) (lf 1008885487811002384) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222074355730) (lf 8265123247394833252438) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 1062970471157170268) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 1008895936393117712) (lf 5301739535) (lf 5301739535)) (node (lf 59926403964965) (lf 9150341751067296202780) (lf 59926403964965) (lf 59926403964965)) (node (lf 138003542139083) (lf 76972189843468) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 97865930522636) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 107214866432044) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 8265096200508301541416) (lf 106115288719529) (lf 106115288719529)) (node (lf 17248821469) (lf 990882084351082532) (lf 17248821469) (lf 17248821469)) (node (lf 8658034801) (lf 1062930883168223252) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230805) (lf 963877535526600768) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687948871) (lf 123157785346106) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726091) (lf 105015709040696) (lf 15906726091) (lf 15906726091)) (node (lf 3195179) (lf 11945951282) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 9003074068540780544074) (lf 11208417415)) (node (lf 30239724199943) (lf 8855401004873196158992) (lf 30239724199943) (lf 30239724199943)) (node (lf 64327672045637) (lf 105013292728328) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 738671705165299720) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035172900632860393480) (lf 1080971123154092056) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8781505959233624260750) (lf 9150449837458353291292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241869909) (lf 1098983321835044876) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025499227553884) (lf 909804095509397516) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 7896026202252887867526) (lf 927848737299611694) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 13825065004) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1004423674323501094) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 101166076067876) (lf 3162371) (lf 3162371))) (node (node (lf 270351) (lf 1135020366734786638) (lf 270351) (lf 270351)) (node (lf 981897982089117834) (lf 119860995244116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091627) (lf 12818366532) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440955) (lf 14764703812) (lf 3440955) (lf 3440955)))) (node (node (node (lf 5033385995) (lf 3219847) (lf 5033385995) (lf 5033385995)) (node (lf 8486322024707295297670) (lf 10200907800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834326425623) (lf 12818366472) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 12348489736) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 981874339434151964) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 864783491727196200) (lf 31339772796967) (lf 31339772796967)) (node (lf 105181121531399715726983196) (lf 909808494965243924) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980549853) (lf 1062926485121990668) (lf 16980549853) (lf 16980549853))) (node (node (lf 12416458905) (lf 14630469667) (lf 12416458905) (lf 12416458905)) (node (lf 12886425756) (lf 1116998268757737516) (lf 12886425756) (lf 12886425756)) (node (lf 7852564517) (lf 1564742) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 8117477209723059650596) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 1080987068958376032) (lf 1237135) (lf 1237135)) (node (lf 1495254456089477132) (lf 136355548954736) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16175194343) (lf 134155384815684) (lf 16175194343) (lf 16175194343)) (node (lf 3211591) (lf 14764802140) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 111055641034820) (lf 1597575)) (node (lf 10805780625) (lf 92368640737296) (lf 10805780625) (lf 10805780625)) (node (lf 16175079569) (lf 9298239982621621616704) (lf 16175079569) (lf 16175079569)) (node (lf 1990771) (lf 1098989372571549770) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 10939924496) (lf 86321394720907) (lf 86321394720907)) (node (lf 32438747504683) (lf 7896134288639582126104) (lf 32438747504683) (lf 32438747504683)) (node (lf 1745049) (lf 860277698176778252) (lf 1745049) (lf 1745049)) (node (lf 141303956283577) (lf 666609715228344332) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981046451145187332) (lf 1008898686447255592) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1515577) (lf 138549740404776) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 105014366863396) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 129752305074196) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 878307492936286266) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559289) (lf 7822257252446690033710) (lf 17248559289) (lf 17248559289)) (node (lf 13282196226605860044900) (lf 97862910771250) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 97867943788586) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 990902974870536262) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 117657408552976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8929206034056162730178) (lf 9298240000213807661152) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 134153237332072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 1135014318145765392) (lf 9731956875) (lf 9731956875)) (node (lf 1351139264859242508) (lf 1116978477548273692) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 138003407855771) (lf 122604942311436) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315707) (lf 111060070252556) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 113262784528428) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297257) (lf 8265123222106065813544) (lf 136901614297257) (lf 136901614297257)) (node (lf 942181) (lf 1062954526426628132) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 9002920916466635718676) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813397) (lf 1008913531800387648) (lf 10805813397) (lf 10805813397)) (node (lf 12027736546106338197510) (lf 116561118134336) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250187) (lf 101161445670968) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 134152364916786) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3539313) (lf 9003074078436385194076) (lf 22541666230281)) (node (lf 100617059377319) (lf 6198808653873847435288) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832804051) (lf 90166329114632) (lf 14832804051) (lf 14832804051)) (node (lf 9298276040563618513108) (lf 945837291111350280) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1224996691971768328) (lf 89620667007004) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 63225878437907) (lf 8265096193911231774748) (lf 63225878437907) (lf 63225878437907)) (node (lf 6241869853) (lf 860280997248581652) (lf 6241869853) (lf 6241869853)) (node (lf 16980599029) (lf 1062926485121695756) (lf 16980599029) (lf 16980599029))) (node (node (lf 31337759285257) (lf 1008913530592428078) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550824107) (lf 15033172012) (lf 12550824107) (lf 12550824107)) (node (lf 1990819) (lf 12819185706) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 115459727441956) (lf 3260675) (lf 3260675))) (node (node (lf 188431) (lf 1080980471888609364) (lf 188431) (lf 188431)) (node (lf 6241738821) (lf 138552693194836) (lf 6241738821) (lf 6241738821)) (node (lf 131957302051044) (lf 122609103093828) (lf 131957302051044) (lf 131957302051044)) (node (lf 3408193) (lf 14093533254) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 57727112241189) (lf 1080947480969183256) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430134423) (lf 122609103093768) (lf 14430134423) (lf 14430134423)) (node (lf 16577880279) (lf 851976) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 981877083783659560) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766869) (lf 990873288258060308) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056879) (lf 7748371182666264117268) (lf 1056879) (lf 1056879))) (node (node (lf 1946378251) (lf 16107462768) (lf 1946378251) (lf 1946378251)) (node (lf 16913006748) (lf 1135020364117164076) (lf 16913006748) (lf 16913006748)) (node (lf 16443547813) (lf 14094426194) (lf 16443547813) (lf 16443547813)) (node (lf 3522833) (lf 1062939679261524004) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627507527822) (lf 1117024662070427760) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12322920488879339945998) (lf 7822284278442500816950) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943791) (lf 115455096930374) (lf 16040943791) (lf 16040943791)) (node (lf 3162443) (lf 16375513192) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 990893079265837112) (lf 155655)) (node (lf 6509830173) (lf 7084234350616960499728) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717199) (lf 8265069192104676802624) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 6980100166) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 3408255) (lf 13624369291) (lf 13624369291)) (node (lf 57728185999397) (lf 116558433779736) (lf 57728185999397) (lf 57728185999397)) (node (lf 1761493) (lf 120952655151112) (lf 1761493) (lf 1761493)) (node (lf 9150697582724241866934) (lf 1062950674377408520) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 878301994170105896) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 7084333443002902364200) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520916) (lf 1062972117538930708) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 974959) (lf 7748380189865518874644) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 16913031292) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 1135023662652096556) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 14967079004) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 11140644902) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1062960569982206020) (lf 1597587)) (node (lf 15101075617) (lf 8855193839290336739344) (lf 15101075617) (lf 15101075617)) (node (lf 47834460741651) (lf 8265123242996786741326) (lf 47834460741651) (lf 47834460741651)) (node (lf 8255332403) (lf 115455701016658) (lf 8255332403) (lf 8255332403))) (node (node (lf 85771571798154) (lf 864780748316999696) (lf 85771571798154) (lf 85771571798154)) (node (lf 90068884532266470469812234) (lf 9298239960631389061144) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1794139) (lf 12818939916) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 9002677717688710758412) (lf 8389615731) (lf 8389615731))) (node (node (lf 117108525670533) (lf 1135014319756378152) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524279136297) (lf 7822284270745919422504) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585337444088922204) (lf 122606552924196) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1827007) (lf 81368558632980) (lf 1827007) (lf 1827007))) (node (node (lf 85837127537679366701088780) (lf 1008913531397734458) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 116560447045686) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 990896933328093234) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 11409358890) (lf 3260709) (lf 3260709)))) (node (node (node (lf 90169886736517) (lf 3178857) (lf 945866979402203210) (lf 90169886736517)) (node (lf 125355601207458) (lf 7822284257551779889168) (lf 125355601207458) (lf 125355601207458)) (node (lf 1744981) (lf 105015306608690) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681444) (lf 747674506507681800) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706443) (lf 878307490654584856) (lf 13892706443) (lf 13892706443)) (node (lf 131403384971431) (lf 117658213859356) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029609626) (lf 990868890211549196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 134149814779916) (lf 2072701) (lf 2072701))) (node (node (lf 12282175639) (lf 123156241842220) (lf 12282175639) (lf 12282175639)) (node (lf 136901614182553) (lf 11677319212) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990885) (lf 12819152934) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 9003001981259928535060) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537312397) (lf 1135014321366990912) (lf 10537312397) (lf 10537312397)) (node (lf 7181393995) (lf 136352327729216) (lf 7181393995) (lf 7181393995)) (node (lf 62129722712109) (lf 990893079467360312) (lf 62129722712109) (lf 62129722712109)) (node (lf 3359031) (lf 120958627840056) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061028098951421956) (lf 3252619) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127004935774343) (lf 8855139800492854706200) (lf 127004935774343) (lf 127004935774343)) (node (lf 134704470319253) (lf 1826824) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982748884) (lf 90164517175304) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1543675923) (lf 878304192388087836) (lf 1543675923) (lf 1543675923)) (node (lf 133603213598867) (lf 9150593952646429409308) (lf 133603213598867) (lf 133603213598867)) (node (lf 8389402717) (lf 1004403881905946644) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719069) (lf 8117477196528920117260) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428900450345582600) (lf 12885426211) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16845856923) (lf 927841584031383596) (lf 16845856923) (lf 16845856923)) (node (lf 7852597349) (lf 1098983323848310826) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 828752498369429540) (lf 3482023) (lf 3482023))) (node (node (lf 1319055) (lf 1135024766928781398) (lf 1319055) (lf 1319055)) (node (lf 7315480589) (lf 123159932829786) (lf 7315480589) (lf 7315480589)) (node (lf 7584211051) (lf 122610311200836) (lf 7584211051) (lf 7584211051)) (node (lf 3547567) (lf 120959835799626) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 8117477220718175928376) (lf 1138821)) (node (lf 4362346513) (lf 9150269686876188377104) (lf 4362346513) (lf 4362346513)) (node (lf 1695889) (lf 8855392024062220468288) (lf 1695889) (lf 1695889)) (node (lf 1657386792662171752) (lf 134153237332038) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 24740957888523) (lf 1597475) (lf 24740957888523) (lf 24740957888523)) (node (lf 101166412513444) (lf 136349643374616) (lf 101166412513444) (lf 101166412513444)) (node (lf 15101255833) (lf 129749620613128) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515496) (lf 129749620391944) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 46731190542357) (lf 927833893154439208) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 105564391079976) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135028616763703452) (lf 860280998322323492) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105591) (lf 101165002326036) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 927848737836482614) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 1135030259721961516) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 15839256684) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 828753597881057318) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1098993765584617540) (lf 1409359877)) (node (lf 352291) (lf 864770297587662864) (lf 352291) (lf 352291)) (node (lf 102157552558725185994768402) (lf 9150593983432754987092) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 1098993770618060882) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973579) (lf 954870333050617872) (lf 1140973579) (lf 1140973579)) (node (lf 1053944578863022218) (lf 7895963154052764991516) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510733439179) (lf 1004400582834143244) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332411) (lf 6789149493632830849036) (lf 8255332411) (lf 8255332411))) (node (node (lf 954846693886673028) (lf 548908) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524816023577) (lf 8855301938875533361192) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922144) (lf 945846088077295652) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067569) (lf 81370840334356) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164982626875768844) (lf 927848738507571264) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6778691653) (lf 138550679928886) (lf 6778691653) (lf 6778691653)) (node (lf 7181262891) (lf 1062947375842844722) (lf 7181262891) (lf 7181262891)) (node (lf 3211559) (lf 9003001993354556440618) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 8707854105766852788298) (lf 2617368583)) (node (lf 30239724216359) (lf 8265096187314162008080) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327135158341) (lf 105012755791880) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 909804095508938760) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 963877532842246168) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260774) (lf 138548935098396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510321755) (lf 1062954524816015372) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792889672658419804) (lf 828739304229896204) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 11677491246) (lf 12282159239) (lf 12282159239)) (node (lf 1116994424628641944) (lf 12214255660) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990887) (lf 122606687141926) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 747687705076613156) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117288054694580748428) (lf 1008919577168183374) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979607051) (lf 136353267253326) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584194605) (lf 1062972119954849848) (lf 7584194605) (lf 7584194605)) (node (lf 3326265) (lf 573508) (lf 3326265) (lf 3326265)))) (node (node (node (lf 5033271307) (lf 3506553) (lf 5033271307) (lf 5033271307)) (node (lf 8486322024707362447522) (lf 7084306412609045069848) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134705007206549) (lf 12818350088) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147479) (lf 91266444738568) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 927848736091652124) (lf 5570256915) (lf 5570256915)) (node (lf 1089973376418857106) (lf 11274649640) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241820701) (lf 105013293137940) (lf 6241820701) (lf 6241820701)) (node (lf 17249050845) (lf 9002956940865608237068) (lf 17249050845) (lf 17249050845))) (node (node (lf 101715631349909) (lf 13826023502) (lf 101715631349909) (lf 101715631349909)) (node (lf 16980123835) (lf 927847081589604396) (lf 16980123835) (lf 16980123835)) (node (lf 7315693637) (lf 1564740) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 90166933356580) (lf 3260681) (lf 3260681))) (node (node (lf 1269903) (lf 1135026963804553306) (lf 1269903) (lf 1269903)) (node (lf 7315628045) (lf 131956428636256) (lf 7315628045) (lf 7315628045)) (node (lf 7449960527) (lf 129749620613188) (lf 7449960527) (lf 7449960527)) (node (lf 3293509) (lf 120960372670546) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 9003002001051137835064) (lf 1138823)) (node (lf 10805813393) (lf 8264843985735028801552) (lf 10805813393) (lf 10805813393)) (node (lf 1974497) (lf 9150593972437638709312) (lf 1974497) (lf 1974497)) (node (lf 16175194349) (lf 990902975072010314) (lf 16175194349) (lf 16175194349))) (node (node (lf 3020038157) (lf 878294295977984016) (lf 3020038157) (lf 3020038157)) (node (lf 12349415590) (lf 8265006119719660945432) (lf 12349415590) (lf 12349415590)) (node (lf 1843413) (lf 860268902083624972) (lf 1843413) (lf 1843413)) (node (lf 136905775554745) (lf 1098993765584617480) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182981046451145187346) (lf 963877533915988008) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9076653869361651925142) (lf 123156577386536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 1004400584444756004) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 115458653700116) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 1080971125167358006) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 136351119769646) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642343) (lf 16375513183) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 990883183661203494) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 129749620686916) (lf 2483134469)) (node (lf 1400995) (lf 100065222246416) (lf 1400995) (lf 1400995)) (node (lf 120410953392339) (lf 8855446081551400173658) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 1062970465587028060) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 1008913528579162128) (lf 5301723147) (lf 5301723147)) (node (lf 59926403964941) (lf 10469343260) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510733373595) (lf 122604942295052) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 101164465455116) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 105564055535660) (lf 1677910035) (lf 1677910035)) (node (lf 106115288719513) (lf 8855392010868080934952) (lf 106115288719513) (lf 106115288719513)) (node (lf 2105569) (lf 1004423674189283364) (lf 2105569) (lf 2105569)) (node (lf 8658034785) (lf 7748542319452104507412) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361549) (lf 981890282822516800) (lf 10537361549) (lf 10537361549)) (node (lf 56630151012359) (lf 131953878499386) (lf 56630151012359) (lf 56630151012359)) (node (lf 15906726059) (lf 101161445654584) (lf 15906726059) (lf 15906726059)) (node (lf 3375405) (lf 120958225186866) (lf 3375405) (lf 3375405)))) (node (node (node (lf 91269532598407) (lf 3457393) (lf 9003002015344788996178) (lf 91269532598407)) (node (lf 56628540203047) (lf 8265123208911926280208) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132995510293) (lf 81370235961352) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028053) (lf 9932275720) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1224988445433233416) (lf 1135014318682636312) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1466419) (lf 8265069172313467502620) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 1099000914021089292) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025498824900700) (lf 945832893065232396) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1253401) (lf 954870335063883822) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 14227767340) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 122606687420454) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 11006410788) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 1135020368882270286) (lf 778273) (lf 778273)) (node (lf 1053955576127045770) (lf 123159530176596) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091621) (lf 6375915588) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522875) (lf 852036) (lf 3522875) (lf 3522875)))) (node (node (node (lf 5033517067) (lf 3375485) (lf 5033517067) (lf 5033517067)) (node (lf 1384489) (lf 864774695634173976) (lf 1384489) (lf 1384489)) (node (lf 12618104422856248672278) (lf 6375915528) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130791) (lf 557064) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 981891931620196380) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 927833887449907240) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709890978005) (lf 1004413777510744084) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980484317) (lf 9003074034455920082956) (lf 16980484317) (lf 16980484317))) (node (node (lf 828750302635278484) (lf 14631329882) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16913006778) (lf 1135012667535654956) (lf 16913006778) (lf 16913006778)) (node (lf 6778560549) (lf 1826886) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 8707773020082839044132) (lf 3408145) (lf 3408145))) (node (node (lf 1564823) (lf 1117015865977405536) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 138554572243056) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 111057050353734) (lf 16175194319) (lf 16175194319)) (node (lf 3260743) (lf 129757136912476) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 115454224416836) (lf 1204363)) (node (lf 12953329817) (lf 7084306408210998558736) (lf 12953329817) (lf 12953329817)) (node (lf 131956429406352) (lf 9298276011418640646208) (lf 131956429406352) (lf 131956429406352)) (node (lf 7852679251) (lf 1099000918181838922) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720901) (lf 13087408144) (lf 86321394720901) (lf 86321394720901)) (node (lf 32438613270539) (lf 9150512885654113337368) (lf 32438613270539) (lf 32438613270539)) (node (lf 2040033) (lf 738667311078342668) (lf 2040033) (lf 2040033)) (node (lf 16712114361) (lf 666609715362562060) (lf 16712114361) (lf 16712114361))) (node (node (lf 86321931657363) (lf 1008913530189774888) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558569) (lf 7822239234749645635624) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 90166329376804) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 134150351650836) (lf 2023647) (lf 2023647))) (node (node (lf 51129237069845) (lf 927843788759089210) (lf 51129237069845) (lf 51129237069845)) (node (lf 1153027620231119008) (lf 8265069182209072152622) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282160193960349040680) (lf 122607492431922) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490079) (lf 101166478721066) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 1062964968028782662) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 123154966773776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8043744303020015894674) (lf 9298276037806919712880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 1099008064269221996) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 756694357796782104) (lf 9731956871) (lf 9731956871)) (node (lf 1433647) (lf 95667980976156) (lf 1433647) (lf 1433647)) (node (lf 138003407790235) (lf 909804096918732812) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250203) (lf 115458116829196) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175955) (lf 116561319460908) (lf 3691175955) (lf 3691175955)) (node (lf 136901614297241) (lf 8855446054063609479208) (lf 136901614297241) (lf 136901614297241)) (node (lf 942183) (lf 1062939679261450276) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 8117513229723985657876) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506840682645) (lf 1080971125838446656) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504384708614) (lf 117660629778496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250155) (lf 122607895101496) (lf 16846250155) (lf 16846250155)) (node (lf 3408175) (lf 12348588088) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9739988966106397196292) (lf 3178869) (lf 1099008059235991656) (lf 9739988966106397196292)) (node (lf 96218610196615) (lf 85772107743256) (lf 96218610196615) (lf 96218610196615)) (node (lf 16443416787) (lf 122606552645640) (lf 16443416787) (lf 16443416787)) (node (lf 1135043461982863588) (lf 1098959680723648520) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956877) (lf 878297595318222876) (lf 9731956877) (lf 9731956877)) (node (lf 11289920813158002606098) (lf 9298113862040845713436) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605853) (lf 12819005460) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 1098955282677530636) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330320810210796666888) (lf 1080971124630487086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12550824091) (lf 16107044908) (lf 12550824091) (lf 12550824091)) (node (lf 1597603) (lf 14966669354) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 120957285662756) (lf 3285391) (lf 3285391))) (node (node (lf 778255) (lf 1135023667417153620) (lf 778255) (lf 778255)) (node (lf 7315480645) (lf 119861129461846) (lf 7315480645) (lf 7315480645)) (node (lf 138554573168874) (lf 115461539381316) (lf 138554573168874) (lf 138554573168874)) (node (lf 3440961) (lf 14764703814) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 31338833174537) (lf 1134990677302935576) (lf 31338833174537) (lf 31338833174537)) (node (lf 16577650839) (lf 115461539381256) (lf 16577650839) (lf 16577650839)) (node (lf 16577880247) (lf 15838576648) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 92369915838504) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 1008898681950535720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733455517) (lf 105013293416468) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056863) (lf 738671709728833556) (lf 1056863) (lf 1056863))) (node (node (lf 3959660571) (lf 16107724912) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 981901273039798316) (lf 1564735) (lf 1564735)) (node (lf 134156258156708) (lf 14093639762) (lf 134156258156708) (lf 134156258156708)) (node (lf 3178773) (lf 1098968476817358884) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 5756068777307456864272) (lf 1318945) (lf 1318945)) (node (lf 12322920488879339913230) (lf 8265006136212335362102) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 122609640030278) (lf 16040911055) (lf 16040911055)) (node (lf 3375437) (lf 134156257230956) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p32728 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147c26244c38a3e130a263c51f098d419e1d59066867f0cfc8b151458af643f289dc3ad22753bce11b8ef28abf157c8a250cd84724332855c38d2155441e07582df220e046a8c9c161232320d43c4c86d0f11463e20d8bf485a309b4139859305a146360d981fca31700f41d95189a2260eca8c3c54f0cbd46163e5881d907620723e4c86d0f91460e02981fca30317e430d517f8836290a8bec64922f70ecc3f788629e1303ac7ca4f059e0a3c228bcc46b025945de3c28862a2eb165435151738baa175c2b05171832a04ca8b7c729059607f28b6c0c9018a00a21d9c3a3076545ae00a8549015545a62a8801d04e1458e1c6867b028e0c5a7c9c5150e7e14aa783c73f09ca043c8a690ed22c511061d684409e0b3c14783845b1f253c16229844f1e09459e272915aa2cb150c0555163840a05fc0d4502b88a640aa816c45b08a640b28b0c195017a07f28afc7370a324564211881f1042221443d8831103214ac0e98476a2bb1cdc272914d040e20f40d487998fce1e628adc213228d45660c286b1084612aa8abc21d02ed14be28a852ea2ab17d42f98560a2a70e340a38312a2a3145439b852b0d1e453e41a886b90da21aa8a6c515040e13942954eeb87be0fb4775514b9e8e40d422890569f331c3c38b86f89f2b0e8c01e811922260eca220c63b08813c267848f9908a23e52685cd0b1c6211446fa51499fb63c7c2288ff28883040c2204ae789de138457351478a2a1cfc29590d9073145162a8801d04e5450e0f181ed02ed45060f581f902ed44fe07c8442a27b148428e84a4a277147c290843ca27316542c9872885bf08c416f5137842a05da89ac3ad01f21102868c74321a144ce1d68440a263161c02685a100c61ff64268771905e1dc23dec7fd0f7944be05982c29de7170404482ae85a70e3c169424b846615f41254ee98ad2168276ec6010bfa158276cc22f00da0a9a1cfc751073d3b5676a8edd1db20f7c7794edd9daa3ba41ee8edca25b15a41d9512b84660a3418b82749dd30f8c76acee91dce0fa476a5129a25244ac5d2832f175944ae1908329178d44a65478a8306462a12893c0450251449639786d2a2473e141418fd6a0670f941f09032a23b08cc88e47ef905e1fba890c57d0cbd1e164178784a23f010c122511d8086092a88dc37306a544662bc86f30cbd445e37a911588d21982889c7f10f0f1f643c351118a9a153c362510f8e361c6438b826b063607d416a510d8bda0e1c05982c090ab21e443d8854a21717b42e68610a2131ccc1cb452d8a2a1cec29651078f861dfa882d0e90e821ca23e1c8730f852e3e2e785cb171d440e88185750ae240ea881cf710ada3dca880c10308890bf61c282fca1ff1db43f550618702418287ec043015543ee03f83d4a1f306340c483d4a1ef14840a88029030e07f287ac7db21e722143de50f19df209ec78150ef8a2a14b40d390ed90661e4643d8790a1d71ff440250e98d6a1acc2b042498b721812055c2330491029e053800f015509c611a8270a1cf01fc1eb50e587121d3419c839ea1c716f41eb83d300421aec2b050e187120e7a86fc1db01b143760c084aca1b701fc1ec50d98fc620e641d8838a1af01048488028a1ab1ac40c28358a1a70e2c36090d18be61ca2867c51f07161b0c39450cd8c76040c17650cb8182432611180e2a18f18ac2b086770cc5431622d80eb0235430e2b5823ea183164402883be90eb1e943b6c8750ed942fe026815700c542f611587a3047d42ee35c8728a1731d0c37c50b7851208f285ac7570fd142ce37b85dea1631b3422c864aa15f08ac01b82b9048142b61b181fc8ebf1d7c430864aa1571a140a98316a15318e436182eea14f114c076811aa14b15d412050a3840e0784295879b110a20c2850c11b213f1e9c3c1c8510f05427609e866f02ca1a4c84dc78b107621ba84cc46d0259425e0f381e505a61c7418c50958bf20b4a849c385027619c417f86930f8e221443441338d6e1312096c133002204b2845c3ab0b8202241eb4005800a000c845509181ea03cc0fe508784660a3412250838f8621cc42f47ada1061eb283fc0d1210e41fa847c38f05a142362918603081141a611c9068a117188416f50898f621fe641787f8a10f00cc0178f110056071c05547fd910a214a3f9c8730ff91d5e3ab87f2a10b1fcc841c873108d200e42c88028f6721cc3d947cf87c63f520a4c14903f91d963b287ce9f5b16b42d58fac90271d7c40950818b0e0ef2424c5a10eb71d6c42447c58ebe1f123fac75b0fe941fe019802d1d711ebe43a87ae859b0e3c166507d90e61eb283dc233049541e62c485a0a0ef083428a805d0a5a41d606e8779906e178e42c877882a305340a880288bbf178c2a285dea0e7053c0a58028a0e305140a18028a0df1adc0c684c48ed3174c04b83f287330e041cc47678bda1cec28b80b3042214b441888370ed21d9c40f877910ae12b406c83e70c21199e07b82ec8cc3199c2a386609f533acc15c8fa8a0db3aa47b182b71ea141ae15c8ec6a0d303dc31882eca0cf06240c683d8a0cb419480883ed200541961f383e12015418e180834c847b08ac11e42e5846a153c17282749d331c543898e5580a601540fe4e45808204c2721ce451c8600b40188e989c87391472a80371c853916017803500763912830c213072d) (ReplayFast.packedGroup 6 0x456a1dbc147063105ee398820709d64654419886110021e4441888050136174c90483f5035606bc1f986d70e061aa435586a703b605ec0be845b0c92217c3f9883f0eaa0f441db83fea1bf48145f88bf9240e290c10890df159a0db4905cb6117721ab4904c73109ce174c8db50dfa40a2fc4108873109d6465441988370f22178c86f809316c1437e86f81aaa40f106c58d5205882e2c6a901c13d02c948062bd8246a3ff063426351fd8bd60ff28fdc6ab095947e67798bcf172e033484750dda11e1f4486e51f78fb221fa8f4c20723d1473e10a8125039d472e8e7861090a71ab484085ed053a214c87987d123960b023c6c1970d86131a30ac15f0f1a20a2307c6150dfa183a5edc20523e92c6e5fa8b1b17e21cec5ed8bf923562b341b98bc723e7084c8f0d1eb239b1f8c41c852ea357081c2749195228e20cc5e3879123c12f6e39d85cb09ce149c419883710c2215c8f94b1b97ea2c6c5ed91ab159a0dcc2508a8f0832290c02e91cca35710645218203012a46ac3bb85e30f221f848fa8bc706de2ee48e891dea3eb1cf41cc51ab8942037402e8a8e97b72fd458d8bf90e5e172c8fa8497094246745ed8a8f091646ac5f28bc706da177c5dc86ad0daa21fc3ec888917d613ec7fb51f597ea2fe42e5872f16362b3427984a1151e080420c8a43012a017406e87770ef6218442d91f38daa1c0c30851f18ef61f8a8f7c0c1211d47b61cc82bd0f761f828f5c73f073147a68b190ed0355479e0c081aaa3cb03048e051e3816a0ff28f0c36f16c22ee404d91df82fe06aa8eec07f0151476e0d591d9a1da46528ebc6b7098d47563f2885ca3a71d543f451d1892e13bc5ed51cfa38a14ba3c5c78b0fc547365478b1b178e0d4c1958e74a397076c1ad51c98bc246028e3c4230955471641c885aa38720143ba51c18bf2423a8dfc603211d46f62f882c2a377178c3ca51b990261fb28dbd195236b1b548d9c861106546c68b1877901b50e7e1c4839ea35f1f8c41c8f92a35b02d45e751ab97f21ccc105832b072e1f7c3c4848b17ca04f40b2805d0832290a8d4c7ef0f3d469e7e58fbf07da3ada8d2c8411061468e3b18830a343017404980dca33f086487050758422025c83a9194a33b125c2768bdaa3371d843cf5199843e43828cbd07522c545be0f088448efb0364308877d10b945862b9917ca2bf1aac43651599eae15cc7b2512f8e6213ac8ca512d889e3c42895cec31ff60adc7d3510b85063d82884c8570c2143be2fc82cea1c70d6c3eb883ca1bb0a6c1ad50d1820618ec17750c5801a006409850c38ae642f2858c38f22dd42968958270a14714548514767899e1d9a168c23505a1425e337915ea127081c877452b8e6e14aa840c72f221540ce2b690b0911b0ca4849488b8a3e4582444c51722b1221e1f39032910b00cc896487b8d6a434243cc387225d21ce1c0910890db145c86e486783d2425a42cc3a5210120ee01d90a4905f08ac86148278756438a3f3c03d21890b061c382c0854f08bc15343d1874e0f421dcc3a507710efe1d283be85ff0e1417f425b845a096a12cc22d04b10b0e1c382c285f70e1417d42f9870a0be211fc22b047d0906115824085c308c4170439787020e5a1cac38107290e4e1c0839288630ea421843bb874a0eea1dec3a5077910b61d4842c886b0ea421a442f875210ba256c51709590ff628d83fc8f3b1f9c3ce47e58fce1f923ebc7e70fad1f363f387cc8f1b1f9c3c6477d8fce1df20f0c83b03c11e5e41d8796901720ec40547d99076209a3bdc83b0ef51e2e41d878a80171f6400547ab8fb21eaa3b9c7d90ee51d86417876090af216442b480990b220223ddc8590f75206e436881a90c321ec43c482190f62082400c87b10011f4e43d87d28f7321ec3dc4841910a21023b1c8850ec5207e442881e902f221440b4805910a20123e8c8850fa11f1e44287c690a32144430482d90ce20b241fc873107d1d564398754901b21cc406470b91161c2a441c8870e152116446870a90872224385484191061c2a2a0c8410a8120fe41f85408f4321142a0479f908615020f0c79f03c11e763d081e08f371e740f047638f360782005c76300151d863b0800a8ebb1d7400547598eb2002a3aac75500150d661c1835886b70e0c1ad44ab8a2e12aa23bc51908ed11e628c847887f7146c1fd43ff8a360ffa219c3a90865465628a852a8a4f145429345298a2a14a28b8c51f22e13e4e1098f928267147c099439f844e0e7a89fc3ad227d447e119911ea2c7084429650618e7e418287cc3ab21f143ee1d590faa20318ec88050db8756436a857c571215d42a611c90a8a1ab0e0c86a50e78756439a860c3a5218142561c79094a0df14048375087808a421a167c38f059d0b561c782d4848b08cc12242478466091a204c52308110aa611b82a8855b08dc15642ab846e0aaa260c51f09810f6e1d583da87ab0eac1ea43d387560f4a333c2390ccd0c561c6831486330e3418c431b871a0c6a21ec3ad08790dae1c5836a84e708d4139426f846a09ba13ac23504e90abe11b82ae85d308e417442ed84720bb2222c3ad088910fe1d6843e84db08d413644838a42120a189c38d06250c5e1c6831685e308e417842eb84720baa177c23905dd0ac611b82b087af0eac1eb43d987560f62221c3ad0885132628f84c8898b)) (q (ReplayFast.packedGroup 6 0x3adc15c8f54a53f2e3c2e98c3ca53b173436b529b82a6120a94cc6ab236d4a5e3378690a52b04ec949504f9daa221c81283ed209d2b9608080fd03f929fe27384e9099e2b9253eca7f0b9629f2553c5d30b9e2a9a56fc4e709d2138456f52938e6e05961068164a523003400b80a8a44f0e2c0c581fc85cb0b94913528f84ba0b52946c2b31a212c6e14e8b1aa51706f4848528986b64a241cc51eb853a1ac40c291eb06b64a263e987dc8f7701f43dbc5b705590aee2f6829d05761edc3dd90f30fc20b040ea91f4a50f084c8f552578d62495a884c4f30b961cbc103912f221246da916c2030e5e02549165285812a080c89792838ef20362940c0c904d20b4a93fc21124fb487406d51a38a2a04f48d1852ea4d749ac0c882e8a4f715e432f52798096096a92dc60324b549ae866926b05d549de1758547223949d62df82aea4e7107c938d1bf019a180c7798408a4df081c897526d8d561b52935c639098949a638b90a9062d499e1fe9265901220da8d9c0f705d1449627186ad224a46cc8b15263a32a46cc3695261888a11c28dbc731236d497e8b682d2a4bb0eb41d584c2a4b703341695257853a443492b835aa4b30064094524d866a4384387871124991e663cc81aaa4af1f4c3df52558bda093443c525382e604b28c7c5cd0e62458c8c79109906e1c0c88452518f321b4a927c75b0a81492e12e82cf059a1c74925524d84ba0b4c925c1f50631060e0c18358a37f03348df52498b421d6c3f55247849a0a5a922d1b32329490e2a285550cc549062be8246a47f0914123800f0a8a0ab291ec57b20f548ee40d883497eb2fd41fe52398d6a0aba0d3c10f034d48de4108832a46b017406d5233873206ac3cb87e2a46302d406c521fa43e0eca917c0b50ef948b62e5907ea1ef205c418852e8f8b027c87b475d827204dc16f87c50eb948ae0c38189005148a63179134a44f0c3417652259042201a8d6c5ed016620c441b90f30bc6215c88691ad01b1488e3998b60a4233b0475c83dd1d79482e40283fca3f30f847ec467d8cfa1ca28fbc3c323a317c41fe46358c6a1ca28dac5f1058146b615b8610a357011483d519d8b4246463ad87a487cb46441f583e51fa146467ea83e11fcd41fe05985ed0ef92fe6399839897eb470c06c4bf1840648448974beb8ec62f3e4188528978f01140bb4bb98e6246525d6c17f0d5a0d6a5cbc5b7055505ee16c841b02f5290e109873f0a5d0526290814882f7290c0bd4b61841e025c9024a43882e0b620bdca4302f62fc24c1c123023e00a24c0c25d063207d484a46a7853a0d6a0bdc21102f62f1c39f82d916c2025c20691ad240905ee108817b06e60db49058bf885b30b64521841917d50b665fa817b0d4e09dc4c1898123220dcc1b88bc717722d8439e820f0b9e025c8fa921b240a1f8c3ed87dd0fc22e5c05681db016202bc05a877b0fa21ee442b8bcf01ba0aec15e86110c1e180c83f829b105e1c0c16a87a306b209743aa82d9175946465fa8bf90b9605ec5f58b610bbe025c76281cd233a3fda5f5cbf502f62fc439d919106e60dc45e38b61042647d48a387e10996215c2e784cf0c222fac2f285eb0bda1adc0c691f9098d46465fc8bf117ea139c8c885cb09ce1cec0bd836d17721ab436a887f1072149a8c8d15b178d0596297919102c9463e39d91b522c52b36049921a82f705ec566841917e12b360bd9223231d1e3e16682d30bfa0aba0bdc17b17ea1e3c20b8bf082f705ec3c78bf1159a2d845218093014e173c8fb86f723a23b0286ec1db24091e3e3c78a4297cb05fc547c1ab0f2220cc294478f959a13a49118bf516c2024c101817b23562a3c8a386fb015a076c05a80b3178e06ac5e78b9706de1e3c2fb90dd17712a3e0bd922317ea1d0c28a8acd16c2024c10186a701b21dd42f187d1106e1f848f58bc706de48545dc8a8f070605fc3b18135027a04ec5f28bad0a5e1a1419a83170df60b5c1ac5223959a05ec39d91aaa44308fc90fc7ab0fe148763bc852ea43702cc14e80d9221a48668798774a42f0874907921383ea05da8bfc6b1078612b2440d073063105ee5fc8acd0d4e22045f88b6106fa484c5fa874f242a2a3c0bd917e87eb1b0c264417b812613ac3988207130626048ca88330f22200443081af021a174c1fa817b0ae61b5a90ac21f06824382909c4eb0b9a1cc410389831302465441988370f22200443088570daa1b5c381860b0ace026c1fa817b007a06ba8f4c2070126458c8f4883703b6178c06c521182fe13ac10388330f2202540d5520f843a038a906c147062d478e2f591e29103105c44052078082028a902c39923e20362173c6bd031e0b9c1b5488191021d441be51f38bda47ca440cbf917ea172c353837d0bbe0dec11390e1066a22048fbcacd16c2026c0538ec491032b342098bcf11022fac36181970a62131c262908b219a0daa8f9cbdb21bf475430848818b961cbc27981810d560f0c36a91f709591e663cc888096370614358835a8f2b06ac8dd80d88d4f1a9c9028bf10f2a2b341b98bc70fe71cfc8f94795a40a2fc410384e90f2a451c5e34795a40a2fc4274820716361a9c1b78b611772026c0bf81ab0f1e1e543c887d10bc620cc8ca86fb06b60a6c14e8b970bf2423c05680c101b2290a354c18509591a9e9028bf121be2f1c5fc83d189ce) (q (ReplayFast.packedGroup 6 0x31ba69ec6a31a471a340bd4c8d8076057414292c8878b188c1e24c858b0e0e341c482890062013411f87a90f4a1dc43ad80630b42055c3449129069a36d2630c5d918b7155432f4c4982ae4be2320c00d003204ba311c38b07124ba21e2cd6f0c4632146ba8d890c8234f41e28c8c97eb1e943ad92f4878b00fc2c3862104620e8c0268289260a48a43ab883f07660ef422a844f07ee0f1471a8e291c3212bc99546419b12161c310823107460e2c1c6838f0c82316c0268bf504ee09b413780170a9a0ac468785ad07be1e7c69487f918920f5a5fac58704620e8c1ef8d291c3a343c2d68bf50f3d1906310838b071a0e3c3208277051209b4137933f002e15342d682b118c132163118d231a7236ac01f9319190a389413b93409a470e8c99a8d231b423824115803f263232146fd82770c3e113c11f87a30f521e9c3f78851110a192c99e85c9107d4cd66b49319190a09dc99a8d3d1c5200fc9a0c44f2673487c11f5335990a09dc98c858707460e2c1c6838f0c8234b430f844f266a09d42a6854f05e2007c07b82b119b2343c01e822f0b5a46a41d9533587460e2c1c6838f0092005c00c82f118b6155444282b10fd2343c1179338990b0e2c1c6838f04da09bc00c93348c8300fc1158587074608fc86187a90f4a1fbc3ad83b325ea167c32085c5107d188e3118c849be701340ae80629b37114490f4c859ad231fe1c5838d071e31ee17582e90a9e006413a4c4d87160e346f993111b35188e3118d8898930fdc1de46238c4631346378c8d07be31ec70e8c490b5a3182624c3df18f64cfc30e8629071a0e3c624827704da09bc00b854d18fe0f6425783e91909312670e803f071a0e3c6308c7f056a08f43d487ef07660fa41f68447190a3124627533f87be00fc1d1933d046215043d087f50f564cfc13b882ea67f0e341c7826d04de012400b854d18ea31ec1eb83f710b14cf62c38c74989b316c311c23107160e341c7862304ee0a24136826f1a3a348c6a18d3d0092005c2a6854f0b020e8c1588d0f0b5a0f7c69483d707ee21643fa933d0a81188e6268d750c46347469e83df1a52161c1d282311c3a343c2d68bf50f3e187499ec6291a5a0e341c783e907da34cc64e8463189312bc03f844307b200642a6827497eb387468785ad0066161c02683a504621fe43b887ef10b20efc03183b307ee11cc0ab844707d24cac69984af0a6234b425286290d1220fc42392f48c1300cc1f683df0c11188e2c3804d074a08c438d872503f60dfc0f8803117ea31246f6882f0c461e8c3d487a51ac61d5c3b8875b1c3a0efc030859f0812376c23980d10c0e16ac41f841f0c3a18a424b85311bbe131c21e522980624cf25fac0310b0e01341d28bf5110a1fa43f887eb0eae1dcc3d5875b10b2018c030823d0b3e168410480b5012e1cd42e785eb0ef92fd6018922907da0f7c41786098b0e01343d187a90f4a1d5c3b8875b10b2018c030859f041202d43048bf4a453111c0188587009a4c143ab83bf08e620bc3d487a50ee21d6c03185a102ae1a2425285311c6a115c2248d03245238a2982c0310f4620ba70ec38b071e170404482b0989b0e2c1bf838f1be6383c6268d431c7e0e8c01f86231ace0fb41ef8cd51c3a01fc982533d8fe21eac41746238b0e013411885ad056a08f43d187a90f4a1d5c41f87710eb621641df86290c4e188c031859f0b4217ac9588735103a211299dc031105d4ce62c383a50eae20fc42c85af0b5a0fdc1eb8e18a66f493c2d050bd8eaa42f299ac54f05e146762b5919d105d1d9e0c286b10ecd4cce43a8062a66321d411e532f8fea1d62996c7610f51427e01d815d213d4cae1c6838f26530f4c1ea93278a9a4c9600b8274a64716d486d5321a43e090298fc58707714c7625790daa637116c1d9488d8e5a223298cc38b071a040c31d82f0a62f0e2c1c792fca62b0e2c1c78b96a627071c1ba53118c620baa97fd30f071607a40f883890dee4bfa987c57b22394c361c5838906e94c2e022824aa613103c87353078a621442982c5c105614c0e1c6838902e64c0634f834ca5ff073c1ba52fd80fa0aa297dc1a30235427e08c909f105d4be6344834ca5ef161c02683bea5eb161c77452f381f204ba978c8510f4d4bbe363819b06f14bb62a3801101554bae3108648a5d31bcc1bb52e796260c7c5de52e58c5e44fa971d2e3063e0c9454252e394da0c8458752e189460d2296fc7150e421a8a96ec5ed0c214b6e1c186ad10814b6639e9205841e481296bc237046a0b3a96ac74f24294b4e3a4861a8c6b18e431a46d58d5a1b52968c095040606aa8e8c0bb23a14b3e387871d0c354b36337813d08f1499e10880b524ce14ba965c031050a15d4964c063258f21d411f52c5841a4b0e0b08789106a14ba960c1970d861312931c73124c54afe05e80bf005147c68f8839686b305fc3568358a57b1c4474c82d2a577084491852b98ce6050417f52b784464aae1a192aaa56b0db43c752b389d606aa958c13d0cde11da957c2851ec14ab62bb83b2a5571d3487052a99cea3f241448f54a53f20d441b886b10ae1a4c383860a8f9b14bc95387cd1079435e03e823721ad2e3e03e80a897174a7c5c78b8aa52b081c0c084d323b544be1949294a1c705fc103912f0d5a438a953c32902764a9633882fea5473b0c15c8f60a543) (ReplayFast.packedGroup 6 0x15dc1288cad192e03ac03482a1196101a6034845708b6331466a86f51a1d01a60f08cad04aa32940758577007e0e8c121838b071a0e3c5d38bb317260b6c127823f0f461eac034425581d60bdc121838b071a0e3c5d38bb304aa2e4a17bc0eb0aee00fc22b845b198a335417b8cb106af1a7c88b42f784860a8617a8279047e1e8c83e87c305be14fc12d804b189d09461288cdf08ae4c340e68d82853f0814919425184a24c5c6ae425787160e243d487a70f0a214408d92ef0c95094e31082df05c2192c32482f505ee2eb4365869310d61f52128cd690aee00fc1218d6319be094412b8d9484a303ac2bb803f0746090c116838b071e1884151883b047e2e6c1288253049e2e7414f82a123350a8e31080eb0f461ea43d387c30f0a214416f82e10fce0464325864905ea0bdc1ab820109e61cb40d5869310d61e4a12ac2a304a92fee2bb8d9a84af095c5fd8d2d07ba33ea5fdc07704860e3c1ef8e1901d62e6c5c982558aee00fc1d1822d049e095485e4b9b87160e341c78bfb17360a745b44e1987160e249748dac84af095c2bb803f0c463864694c2b52641095e12b8d8f0de634a2152c0f1054937b62bb803f0481095e15a8577007e0e8c6968d330482095c3d14d3387d2369a696c38b0712073437a8378854b18a42194257848608b41c5838d071e2e9c5d98b9305b60a92034c243045a0e2c1c7825704aa1e843aa85a700d20ac2694c5790b6a178268ec69f0cc5343e34f866099b31ce4348839710e31f944384ccf8e720e5a665c4a917a93136235925280e345ec325404f845a01c4027800a980b1bd43304ba18a8a155432e4727871a2e9a0f0c1e1189a1c9c64e4b7f8eaa1dfa393d31907160e341c7838905d246cc175801f0aaa18c41588d0f06ee34b468e8cd908a21c6c1c587270e2a0e3c1c48375039a41bc69984710df24c8c69484a9180a2e8414e8b7e989b0e2c1c68de905d6151c626911d19a931361c5838d05d6151c71e8c4d223a325a626c38b071a0ba417585470aaa0e3c00f82b10c3a333c6268ccb223a32ca665c45b223a0e8c121822d194a16b46278ccb110a16248d44ccf9bda333c1c5838d24ed37b671e838b07124bfc1bb4d4382ba3e52626c1e1189a15cc2b68d1d19664c3c6f64c4d83c2426c2b78de91a8633549878e3e83c30b5c0f085770aea31320f0c1e1194e0e2c1c682e9213b004400f80a4992700fc649823e9c5f005c0524ddf802233a600f80a29927377c12141e183c238f4674886f007e33fc649845b2671324e6f480d12632090c7178c9308a2012c70e4de987160e34988486f84861f6613d8c6283c333a46f440738c3e114c07683a9048608b41bf87a30f521e9c406878510a210c421990a702321924325866f027a1aac26f818104021cb4349909d10de012c3ec81e10eaa01cc256509b85ae313271ec38b071a46ca152c257054a20fa6efc2791ad533a61c5838d236633a26edc68d0c9133a66748cde9b3700fc1218d6384fa487c4174ce999d200fc121827d105e1ea43f7931b007e090c13e882f26320e2c1c68d9b262238ba674d3191bbe0ea465982430b1209f416b822d07160e341c782e923660bac62680e5003e33a430e85550076114c158882f1ac61e8c406883f086616b42d784a71bda4c8c6ed4e39857208f271ac2b51ab938a62c3859e9c4b18bc8994e1d80660ecc87f80609a8f00fc99c43c5839604c2121cd4704860f12702c45f226535d60ab8f949a731fe43cf4bc7851600cc3f887eb0ee61d6c03183291dd1090e6c48d391ade2f1c1468d6b04862f1c1468c631c0a09dc6ba4e098a8644726bac0330e2a0e3439083891aea32140ab824b0d4644a2702c033178e0a3413b80451ad6337c6f98d74978f0e341c7826d001a0e341c7916504dd090e121803318c5090e3b9884f0fe20ecc1218e05051a35ac3b9884f1c0a0a340fb81e9071a0e24704868920f62f1c8944e099c0a09dc1c6838f1dd2160413a800d20f5090e22381f70e2a07a41c68721071e0e242a1857d0af609bc13a8277051a090c00c86a31ad644a40bb81311c3a38a41f68e3f1c4a3822714ccb919aa389634692f49c3b07dc0f4838d071244a40bb81c91c3a0fa46c14e1d9c7e115471a4e0f8a9a1782702c38d071e09b400680aa9bf70e2c1c6838f05564c9c1544d399a7237a42b78e390ae6188c71e4dd58ee2321269cc5691add0f161e28d390ad615a468e4d399bd215dc69c43c5878a351a6e8c54d0bb137162bc865d1b7715542ec4db587160e3407b82f09b43426c0b04cef8c0e167a601c31f180531fe2da90e698eb15e4378865c878b0f146884c6fa5c62c2a62ac46d0de619821e2c715071a1c841c783c518aa38146ea8e0f074600fc63786890d4631d4144823f0f521e943f7875b110a3ba4223844f08b616046fd8cef04ea03e40b9800d025d31be63f8da1071a0e240bd868d1b760d340b9815718d233ba62acc6f18aa3622634c45b1e1131561c6838918d231543448bf504ee4b825fac03f17ea08fa62ac03f071a0e241a6834b02ae09dc11f87a90ee21fbc1d98c851926116c0b98c54990b01340314c698b0e00fc1d28715071a1c841c486a302f631a40268289047e1e8c3d487570ee21fbc1df8063110a11cc0ab8447225212946e8853108aa3712634cc930d1a31a2637cde9190a)))) (q (q (ReplayFast.packedGroup 6 0x1c4c38f8d3d1c2134ce699930d0b0e36fc6d180eb18f2359429d84471a864bba6b2c5871b7e34cc9868c7902ba4504389871f227a1a8c54385871a1237fc22892ee9a6707e438f83170b12161c6df853b0b02041c64d8d27050e34cc0ab8c79006208fc3d487711a9e018c024829904e534ce2c381071936349c3d98cbd267e34cc6b292ef0a3e148c1ef90fb1bf14cfe0838c9b1a4e161c6df853b0a7e1c4c28e85210e3e3844351868d094a111c977803f22f94cee144933a9db3338c0b98ed8a5d341f43b54ed999c603dc76c90dd8082071c09450998aaa151c2f04e2380fa0ab270ac0f7038e11b47224e03838e39126ecc69f1c05315667187b31956315425181c72131315662a8ce29b831dcc3fd4d339ae637643448ce30f66363428f8cab2646385414390dd1b0e147c991869f1a66147c6e18dc108da094270ac03f0ad608fc3d2875b0b4237e486e83dd25d1380e0b98e149bb3380c99f8dd919c53856236913c9bb337646c68c73006215ac11f87a90ee211b489e90bf18e5380e99f8d8d0ad6338c69987b30a3e00fc655823f26461ea43b887ef0766111c86e8e150892380c89e8157190a322270ace2307ba3852699c4671a654cfe6c6933d8512319a982c30105d5465e28f852300fe0f6a85ecc9b19c5426e0e4851d0a3e11ac2844c9b99363b640e4851d0a3e14242358c9a9db31ecc6554e4181ee0f12716c211232d3836176836a9937338c64d91ab0a8a361c28f852307a6357e6bd83e31b25326e3d98ce5261e326a67bc45f1a111ece67b8cdd0f65341e2318d088f674cf467b8d070f66350428f852307a615148d547b399ee36349828d5f267a341c6b287b3217a38b26b2c5871c191ece720909b1aca15ac115851f0a461ecc2d383d29c83426c6b280370f4642dc6484db1803e04a23d9c3a90f6620fc76c86290c3e0d546d892c91c814cf61f68d729abf33dc84d8d5e9acb0ae41598d64a60b337467b4da58336142267bd33d19ee369498252e1a5c21faa99ed30508d633da99ac58900960a0c12c50b78ad642da995c56b047911be0e5851d0a3e11bc71f53278b6e0aba990c4651a65349e2c38d26a35f084c39f91af072d4c6e0b9917699ef33dc1f08ceca61b161c67953059b0e0fac6b94df98b0e37e297fc56905121682977c5871bb14ba62c38e02a5c7471430842a589520a92970c75b0b394b26318929b81ee0bba93bc6f50a0d48ce3798664a45f01442c883bca453187c6d590a6a423453c34947d78a3e429c313c64b05c3066c702404f8c421e1c2b983a30fce03ac32586490402060431382e105be137c255813b104620a43e487d70f3a4a9c0278baca36b147429085130a3e148c61a8c2702824ac405b881b0f3546ce310864aa2ef11ac89e516588c234ca89fc51d0a3e073428450ff8ebe1fb2707c5431c1d358628e851f1ac142ee378846921754376378851d0a3e11bc28350bd8a42147c29183d507a6007c2aa8444a177147428f8506a137147c29180890b820f6a71fc6f50a1538d631882ee9c331bd42864e058d8e143208ac0ed2312045205cc6fd232902de05b80b90ea936ce2be911c9b5b148428f8cfe823304646d5d1770c95369e05d91b49b4b147c28e8d9b839614226b3d1c50c25358e39e839499f71fc43b98cfb190932be290851f01ca03b40758cc3195e18ec2224d618de2141a699c5210a3e340a696c0f7224d34a6223845b08a2335c6618d098c5e44ea681c0f9087d33fe1d6910099f71fac3ad87f10ee61fa43ab85870c4601342cf80610bd608249174ce58af646aa66ec51f0a46332e2da83d2998b147428f86f70a0d32e6279809504061cbc86e923290c715cc42f88630f861fbc00283b299630f9490846278c4e1ab41704ca589ce1a448a79194868b087c1a290e0852308d41198290992f145427186450a56453c3484c938e8642ea627c33b0631311e5728e049883014412c4bfba14242ba5cec6b709812e6e2db85dc907716d41eb47d98b820f623eac15709491ebe0ba816d03f91e4e283818d0a211e1628385110d97063426446c986ba0bba311c587009a0ef22c7c30104e516362c4927886ff161c2d042f786020bb216dc68525350a8e01b80311c990a860988257803e02a2129ccad0aee00fc1219303196232e417a82790b22014411f825b0f5e1e92128c449199501ce257913e80d335bc0348d1100e609442bb8c9284a315dc01f8447243d01ce6538d111ade01a422381e100e6094c1288bfb1b5509463118d9501d6090c31087d904a1094e5fd8cfe80e74c5c18e8577007e0e8c2238243045a0dfc12b807319ca310466e8d031a120ad42d6862104822fec3d187a7107e21442c7858d0c96192436486cb108221a4349407384ae4c5c18e8577007e111c03982531ace34a471f42539b1e4c5c2bb803f0486094c71a824084a7188407583a3045a1e8c3d487a70f861e1442887e70c96172441f85890546094a039c577007e111c121822d188e35846d68db317f60ad441d80731b4a0fa422e8da684af34b42bb803f05421ea43c282db04ae03ac6998dac85b733ec1f48d0285430e2c1c68389047e09dc1bb86570695095e223838b071a0e2408d81190336055c1bc8657069901a60348d6e84ab15d4310823f05be1f0c3d14251807615d412b823e80d334440f08243007e) (ReplayFast.packedGroup 6 0x41c40bb461d830218723eac889246e14a20d4c2070351187610381aa8b4f08148ef44298e6e4a5a17fc03b24510b6631082de854b1cdc10690f72561068e01d90a1047d00266b980090b4e10a415282d9001215a417f803d01da0ecc3f887870f5608fc0d145a78f66338c62a8cd308de0fa46644429854a10a418e82d9001235dc2b482fb217a0bfc01e80ed07661fc43f587870ee61d6c6f985a118a61a2488b92fb18f10a9615284288347046c28e851f033638640d144299ada1a7c88b8dd919c600f42b482ff07661fc43c382d901da002465592fb1b0d068e65081a31a6d0f3640b88688013002416cccf71b0100266bb800905b210a46718c551bb235046e78287079910a60048d9305b210a42d390bb1a6d169e28f932307ba34aa214c00905b24cf401e856905fe0ecc3f5875b05f616842cf86890c0e0f6c2b4803d05fe0ecc3f887ab047e35021edc57922321bcc6dd43cd8ad214742908ce318aa11b46a0803f047e2fd43d486890ee212940ab8c8519210b660048d770ad2013c85e82ff007a0ecc3f8877300860b642be80ab261e09dc6488df31b9d0b662be83cc8013013c00482d90afa010c1e6c28d01550b660048dd919c600f42b482ff07661fc43d5878701da1a7c04585c30e461c4c30d851d0a3e046c1e682d90b362fa45f78737252900260048d6d054b0a2c63340099aee15a400490bd05fe00f41d987f10ee635b46f98c66801335dc2b48009054a338c01e83b30fe21eac1e6c23f1a290a962b48d4708da0a942b482fb07661fc43f587730eb61684344913d02ae321462f40099aee0bfc6718009054b00cc01f8c5e801311242238569074a0bec28f82a5079a1d5c1ed883f00120efc211897487b7148428f842508522f7a1e6c51d0a3e1e8c11f8d331a6d0a962b485a70b56465c695823f0c1231f2027cd77074a0bec0fc871f009e1ecc85e8ce3194634348b2822b0ad6354c15283db1bb2352c18c828720d235243148d4d079a315411f8d590f46210c41f43db9ab6113c6a642a5809e338c3d98ca3217a34348b28d530ad608ac6bb83a505f61f546ad83db0c3e055c30e8d4d079a45f41d986890fd245dc406883f1aaa169c8cb8d511db20a946a4461d8faa356c02790bd1a1a15ac30e8d768fab013c67190bd1a1a15ac6ec8d4b050e35341e6933887b7013c67187b3194642f4686856b1aee356c1ed861d9a960a1c3468bf51a990f6e0b98a8702e611ac5448d54809f0bfc1ed8d4d0ad23e540278d5b0c3a0bfc6bb8d4d079a15a41d987eb0eb607e438f8157227a1a2434f92f51a960c641928ba68c934b9c5d3404f8c3a0bfc6a683cd0ad20ecc3f68851009e354c1ed861f1f2a19240ab8c4a8c3b0bfc6a683cd0ad20ecc3f688510fe21e1c0278d530c3a35542348d5b0c3e14743eb461d9a9a147c29183dd1aa2337487d8d5907de328a027cd4d0a420f6c17f8d77074a14742b483cd009e342489d8d5b0c3a45f47ca86890fa9013e1d987ed10a21fc43c387e90f86148428f83ad22023524118842107b6310c289845d08be35546ad8621009d0f6e290851f01da03ac6a98cff1a910f3601e803f217a343217fc447079a3424693803b0ad635dc28e852107b6378c639844d05120bfc6f387a9197a1dc434f87d519090f6e2238d09007615ac28e852108a2320c644828905fe1a7c3d484a50ee242fa1e6cd270076111c6bb82fb0a42147c2918d0b1bea114c6f1843f2276039400f861d0aaa0f6c6ee83cd18e5342e693803b088e041c6bb82fb0a42147c291845b1a1610fc89d80e5003e18742aa83db1c3e32541e6c56b04560e9402682ff0f461d5c3aa883f079a188a693cd271a9e3584690845b1a89358622381070a42147c6b08da308b6342c6b28d5a9b47111c290851f1a9a378c6b2c28d087e4bb489d4d61888e041c0cf4d4f9a4e111c6bb8d091bc634c46a98569007a353c644cdc3020e320c8a08c889a9f15f414682469a4f111c6bb8451089a114c6fa8de706ae32f665e85651ac237c2677c57d1a3932f6639802f020e45046dc8c89a27a0a2c0ae8689226131e66e48c89034300bc6f9419f8e261474290871f22821a8c252404f8fce45f47ca864b05be067c0d0804f09d646d2625c6892279210e2d385ab232e35422ccc0f702611616180834a8b070a242b5909f000e32322c0c1c7240d10c6677841e85f70bec97742ff851208fa17dc5871b7e0bec223845b08a238446848dfe85f736fc01e853b197a161c2c482fb1c221a7c1d987f10f561fa43e1831d0b0a14fc2c08d4f0b0631e417f8da30c620bb40bd80190b3209cc11f828d1a4d0bfe01e83b30fd220343e1851d0a4203ac7ca82df02ae056417f84a50f96117c40e8dff08f210c22c1c2f30602368c07582de85f736fc01e8d651a4e161c2c48cbd0b0a160c29d853f22fa1a2c2cc8d4f007a0ecc3f688510c9645f418e8c4b0a260a346fc88430f9238546d182fb06022c2a70ac03d07661fa43e180eb05be4a9c7ca4df9851a147c3558b149acb14ec29f8d649b7f161c65e853b0a7e42f46718d2722ca376401f8dff1c22113c6b2d17d076616649104d3da5e208fa544c51d0a3e2a2c54484d3038e297a699c1c90a1132f62c38dbf0a7634cc6d68c79197a37fc97780ed08a2350a65ecd3d0b0e34cc3d98ce31c2a32f269ec5871b7e)) (q (ReplayFast.packedGroup 6 0x5c006826320e6015a9efd3cb05254f764b6817b065e230a569ca9704022b4a9edc5450c094f6632d8868a7971c9438c87230e224f2a9ebc5b907ad44863189120a7ab01ec03c81fca6971c9439182c705924d2a856c7250e464eec9c190aca7a7003400780cea7a303fc1af82e8a79f16ec15653cd810a07f29e5d13904e94f262c98296a78f03e409453c5a52209d29e1c04101524f0600f812aa77f08dc11c89b71eee266a9dec4e723294da62729368a263145489888cea3b3134c0c090a29b4713ac8ec8da2a2bb1cdc8ae50eda1da06929ddc5bb0555207640e87e2a773043c589515da32607648ae539989fe4e628aec10f22b94ede463832913194ed683d828ea4234dbc3379210a767238c1b88986a763202c3f153af82ee46ac14c463d8de2178221dc43b0c794eb6108852ea757153c2aa8604a747146c6aa86b127451e6e09d86711b41053e18b8315029e09c217ec2fd0f351f3639b87cca753010409453a78b62176a9d2c23504720c529d1c82111054e862d885dc989717fc625539fa0f60a629cec72d0c8a1a429cdc015004602a29ccc4391a294e5e90a8a74a72b00cc6e0524d866a4934433c25d10cd1f3692387cca3270834087919322994e4e09e82a5252e114c9615391846e08d485b538fa6be29d29c6c66f0d254e2e0c681cea7131ab432286d2a70f033c0fe535181364d429c2c42109914e0e04082aca44b35549128d56a70307b42414abf821e2afa9bfc20d02764da29bec64516254dee8cb8a8490e70cbc4395245a48a1b529bcc73102c94dde5a9832f14e91b5e39686450dad4dd60878166a49f493c71453738a0247fa6d0cda10d214dc61ae82aaa6df1cdc297512f82f644bc5a7536d803e0064067536b8afa0a629b4d1930a514d9e0a9831aa6cb20fc3b55363828211da3c7d1cd0f1d4d86565810f17b14d7e55b810f16ad4d7619c86a2a54f08341048a24968b1cdc5a25185975204ec8c24ac19582043c5d3518597522f8433892a7230a11da6e0c04d25ee31066e080608f631ec4620517d865e45f27b6c3231ed94d6e08384708edb076484947598eda1d629acc4c70982064489953578e6e1f3610687cca6ab1cec29753538e76149a9a8c207269f13a48ed534d85260a6412e834ca6974a0c0fe53498a8a150c77b5347a39a4ad40545345809a459471446d789da1b5a9a1c73f02c94d0609d873b02c941961908b4e9d9741947688ec907be3b2a3ebc54b0a921f5a99fc15306314cf623591f2a5d300fc11f4c418b223102963c1cd10d1414e8298ef507c240da3ccc0ff25d1074e9638060835f06043cc926c835b4bb42634167835a07440d7416382ce074c0b142fd8f920bf299cc1cd06f94cd602092a2a64701fc0524f7b89d646ba7bbc19706d53da67b48f771ee20f747bd530d8d3e0d4a959c0552565473606291cc8f5b162499a87ad0b3d4bee607919718594bc65e2919717dd4bbe3388c96a50707bc94182cca5db065c0c6837aa5d30d7c17752e78a0a1be2972c737041a14ba95ec1c7014d33a60208ce8a18304ec0b247b18f621fe486052b3860e09ca957c3e707f94a8e03d81b701514a76250849f06994a660268e1ca52b02dc42f528386c602143c7522986c60aba8bec20b22f9488612e8296a3ef172c5b151f3839604b28e6c07d059946d61b782eea34716242cf51a186e6029a8cbc21322f945fe0fa80e2a2fb1cfc8e69060a2cb1ff40305147844643828a0c603083d44ee87081c1014d44c635891a499d3071c6748128a2030a945ac50f7839a029a85fcae50889313e12e8c4e9eeb10048454f6d8ce21a4a7b4cf751eda0f8c7b44f7587be0fa47ba50bba29e14ba85bc0c10599182e41b88570c1542861638604a13f01f4052506f96fe046a77bc40f0c093b660f181ef01c538e681d905507c23bda70fc0fb05d93866019804b266a4ba40304e158802439a6fcc13d02c937ce02282449bcf085c0714d4381d60b625fdc2c7055500de01b8bfa99ef15a46a14c4799ee311a6edc20d2345376610191a09b9f159c6ed4cbd841e32f2129c1e104a51f5626687d4992f1cb464b46098ade18226e4c4d125310b9602a82e49b7f4a8c7fd4dbb8e5e4a726d1c207256535b639e91f2919f081c4674c438422310a30ec4d30c39359601b8e389ac300ec11f4d5b8ad2462a649c38b1925356606492bc9aaf02ec8fb4d55830a45fa6a9c211228d14ae28a852a9aa31d3c8704d09829e34226a7c031216d1636141858c989f051c62742a3807e0a8a5fcc20517f122161d188849937041c64d4d4d88ce4b926a5c51f20dd013e0278d569a930ddc6a0c37d03160daa17fc45305fd34de25783d89a6701141e24d2b899a3e4a17ec67105f9349e03e8079211d0ffe8ca926507fd070e00f801101c2070c0514d15831a1312686c71d0e3218f48aa4d0b83da07940e74d0984c60c6266ec28b255d332605a83fa997b0e4c87a88789967085c05f81fc995703ac0d142598b120962129c2531965328e31a82ee9913148c06181fc98fb082c0b048cf89a64652466c8cd119e158263ccac3177a043c5424c558846136479f4c4b8bf61582621c0b32506458a5fac5cd0e5e18425efc0b50bd60ffa544c087096e0f624bac07d055d21a638887190df10d163a683449087133c8b14817842a485c04f809d0faf) (q (ReplayFast.packedGroup 6 0x10b298fc51b0a324c7aa38d1b928df145c28c80ed085d4b8e3ab92f6877701341dd52798f56353a8eec1c723b92f1e2c4804b0fd22f1c83e9278a4774d5491d847898c302ec97142fd8af23182073c0e901ce03ac17e546d8c9e1954625546b871a19ec39447d981121f62a34c6790d45519e00980210149395672a8274a8cb155c2a485e0a8c75184516809b1425518604a8097156d49d61b29274a8bf18d4175545d930e51644b84f319e8a3cc41ee8f3aa8b7005c062827321295166322817aa8af422ca2983d68c6718dc3198728a8ab20ec8459453818a423aa28c5b30bc118b6316862b0e5121c6107873910e20e5aa27c203012606aaa26c4a1150d512e2be8664a8931ae41b554478242049c8b651bd817646f2a22c5f1049e21e233bd3f50fc519d633b86750ac11b4638186d0a88717b443c54418bd618428f8c20f23e11d46112875121c147c68f880daa803500408d543f827a19bc39c83970fbe1e2440d886b18fa4ac42298690a87b1d348a3478b8f16506aa1dc73b275950e63a086f8a86f085c033c6f7039d01960e7808b00d10006033800100c950d62b987e70c4236aaa19c5eb02394fae2a2855527d550c6091811f071e45b40fe818913054fae35a93eaa85f08d416a542d841e3bfa1ccc20f07314b8e2f891d125c60b0aa15c4d70846415aa14d1f101b150460a381769e033c0481c53f1a1423f547fc845b1e314f8e22b8fd29ba3150c6e853999faa3fbc2288f18a6e716f41e953698b66176a9a9c7190e1a186a295c4cb0a554a260a3835286b70a7439e85ed06b60b040ea81db25110d6e3df90f30fa61f6c1ad81d123e94cfe6d391d125c7202c3e050df8012363208ec73d21be0e5208bc11d0006045a549c32b063e2a4a7d3cec305663e9a90fcfd71d860f847f442ff8aea0bfa172c0fb05c947ae10991eaa12f133484b4f4d8b763d327bec5771ef9475639b93f0a3a71cd49f14bfb8b762fea6b2c5711ac945ee35d9398a2b31adc9b9506d8d0a4cfa70ac5b91c2932963968ca48ebb04ec3ae4aa386560cb45514f798c060eac7bc93d69f5341b47918fa905663b128a4c64d1d3544b64f289ed0846277282cc5b907a53de60108edc90c715cc4314f4989ba13a46154ed788a63b5a780d05908a23d2277ecefd1ef23c0277ec44f08b63bf2326c573007a116c8bd864c9ee73dcc8969148a21715ec055486390c6192a850d0a11e3e115478850a188b2115c7ed4aa5865a2a9258fc323163d404e39d92e326a5403606080e29f1f164c1374bff97fe0c9454b4f678e765042742ce852835182e39d860b23293d3e16d84a49e9b164c8504f259cea3f241418f829ca315ac02681d29c8f39441408e469e4741b415a8fa89e0b3c147fd4f21840e043c9b44f059cfe0a247b14effa3ea3a168ea94149cdf45c441d405180a2466a734cf0504f63bfa6f6cded0aee00fc90f4e659e423c942278f2280ef01dc8e94e6181da11447ca427d8aea3ffa13ccf4d04f239a473082811cc909e613e828704f239ba13ec27d1d093d367a6828b04fe0a147a74f4d9f1e3d341418f669f1f0a2413d8f8e9efb15bc2b48f7ca00b15ac2b88577206d3e262c982709cdb3ffc22d8f1c84fb09f47364e9780664582745d1590aea15dc7ed4e198506386272fce5f08b611448094e5fa01a114c8024e5d80a208b403b919a9cb73a2c72d8e5d089e397a745ce8b08b6114474b4e8b9d22114c7454f7988a23de2735cf4b1cfa39ac7314f4b9f12442c7a54f89851209ec7c452999cfa0a1c7314f7f9eb24a647ab4f739ee64522128cf151e323c441288f169ee7114c22d8fd284af004412b4e6b851209f47354f6b8c3e192a77fcf0505063dfc8168efe9df73dac77d84531ee539c673f8e63056a39c29e7c2c7279d074e01881d29f0f01340258f86a7f718ec9fd5427840e4f6aa12c3832745508e7b08fa7056a3fea7d1cfa1056a3d5a569cf59056a3e8a102c20515a550861038be4a83b49948e8485d8e7a173c42e479b86521e6a9edc73b2839472e39d820d23952b4e9ed8ad2a83f2b9421f42bb8b9e0aeaa0ec5cf23953cfe79f844f1e59506e39e8396a83313a476053b79d861a3476348c5918a0cbc9db541781d60952a0ac73d0c2144b68968f16a38b4d4c8e2860ea8271cec8e55411a5c614a20d3c201034d478639f91e090bb184442e87e5073129962638444840b4f6c105820514c94e160bc9384a81f1b2c283540d8e6e42ec214534f8b7210041e9526389fa1be2813c211269d3b5632284e324c5221e76a904f110e0fbc1f59026a69f02549a7540b88fa0552a04d0d105b5501e028825aa80b172c36a540389f647faa00c787109d4fc639c93f0a7ff02d40598b9ea7fb13549d153e185320c1c149487190e24a5a9b7c21126dd460e43086ce8e471c9439193e1230609d2908c7372421377e6ef93a8a7f7040c22153f982f628e41978a04a7ef28e40bd8323146d0ffe39883fea7eb20e49d641678f2e059a998d33100c54fce87081e5063123169db832311894fc63968c18a48b13ac92253ef8af21762804d0191d9e0fb480453ed8aa6156430242f982760be29f5c6630df14fa61f08f30a7cf172c8db53e58c620bb29f1c7370e7230529f0c05527954f6e1098207041a29828bfc01f05dd098e0f2917e80af150c9ed401b8036) (ReplayFast.packedGroup 6 0x3fcc25489d88b3b0eac1d68b9c8b1717aca0943f98e9e46021f8c3c312ed0a6e7ce8eb505663d4a05cc0b90bf2231a05cc0b9137a105c46340b99152541c4d7855b0a920eac1d682110536132c3b489b907ea267405c83f1138e1cc4356919510661e44430858b07f216744e185ef11d613fc4d8865d0c8a1b3c1ef90208bdf02548ef459d918e0a6c26588a904220fc44e38731232a20cc43083ad07561da44dc83f50b3a26722c5c29b099622a4a8389af04220fc44e38731232a20cc4308831075a0eac3b489b907ea2674463851b25b6162c4e1859d8e92167436a458b875a19c4337898d05b626d21f8c3ad07561da44dc83f5133a0e0c28f829b099622a41089507135e231c05a851b071e1d0c6a586b711d61ca40bf83f113861cdc9a8893887e351ac33c898d136a05045f540b98536132c45482112a0e26bc05a80b90dfa0ff44028bce817322a4a8389af0536132c05a821101720fc41f985c30ed226e4463919510661e441d683ab07ea267426591df11d61b2c386918087e3541c4d788a9016a084414d84cb01721da44dc88c711260eac1d6809511d6456427f86cb138e26c4352870d0e6246544188833100a218466483fd0b1617bc1f8859d8b8646021f8c60707420eac1d683f10d9e0ebc22786450c8620fc423859d208d1da614d84cb11520844a8389af016a0f0c3b485c30172438c1f940b98ffe200c402883701720ff23b4d507135e0f0c14d84cb1152084446380b521d646544188833100a207c40083fd1aaa24e43b48703133a271c436837111d543ae3959180853722a44638023002a0294a8389af07560a6c4dc84cf07863b9c871c09712710a6e1d583ad07ea540c92e84c1133a23ac0f786b72382271c14d90e2937f071c23841d5899e0752463d5092a0e26bc4df85eb11520eaca8590eb118e543442d86110b96271c7e8950f0a061f3aa87c8a90046005447580a3012a3ae2a86c0b50ef6202c06c91fd012a0f0ca8788eaa1d702d4a8690eb01b2231e10484a1118d543e4dc944189f6540a875c0b507c20fb48fe90eb288154362f587750ef6201442d91fd07be1842a85c735093e270aa84d507083d38b604a8e2caa0f180c1d580cd081154161d585f70811540e0c6925caa0313b426a89f0a9ff0eac44354eb8a92155c1d594eaa9fb4aec90c8da6a11b033484654fb8046005405254f9867219ec18b81e521c953de2a1854f292953d631b843c879b19bc19792b1079a1a42a79c5cb1ecd53c610a9226a9df087c3a7833721c14e2e10a938a89731ca425c92ec8dd71bac36f8728a9db088c87252ed8c66110a888d2ed06ce4442a75c5dd110d53a63708e0ea6a305fc9a854e79f5223fa56dc4cf09d2138456d54e58b7e0d9415854e389621b12a70c4e709c22ceaa6fc4b908e1537648884e11239536e2d885b30e514e1e9ea9386a9b31c3c87054d79dba15842db908ea6c34d8454654d58b6216dc8f74c5b8a8a316a802d275073a1ca25d5cbab151a0c845e24f7d8c5e110a7b8d0051edf3df47b885651edd534e32786550ac1534692d908aa99f1bd4a2554cb8b6e532aa66c0c3017a0f5aa65d327055602041694d478aee351aa64c0c105a54996932943aa98f16dc4ba54c5864e2e92a45c7432301183636788550c194626310948a822f462408b53678d0a4d9aa5acfff1d8e0adc7d5454195ca12bc22e941f296a11f42aa94c4884f01342c383a9005a1594117806d0b5a15043cf87f50ec2109c97b54b787da3eca231c463296d531654481fca98716f425a83d8a9831f648df83d4a97f020c20183d4a97b12d49b954bb896e06d42844dd59baa1ea2a5cc7570c4552de31794b5895e110aa59c25d05a541fe101809520fd06be26f81aea96315142aa8664a6270e2c1c493129a9b12bc6a6467d8a4219f2a57c4e7236d2096223812d27e120262bc85dc895b173c7f541d587861ac40c28d55095a20940ea880907f952b62bd8298a82b09741a9518da12204bc098816b231903762e7941481af035c0ea80dca9570e1409d879ca95302d496c5237899e0f0c256d195246e12b23e7c3df0f9d529e05980d8a80b1cbca0254a185520aac00f94a0a94b15a470e53cd855202049e654a38bda359e39d8d67287546b639d91ad28752b361018acc9ccb12c421e4e5f9cbe3992a50c54d0aaa0bbc0a753fba7f60b6aa4fd499292550fe2da83d8993b082ca1f425384a63272a4ec5590a96178282fc56f0ad215cc82f4c338b9e174c619549b8ab2152c2ec54998aae15242ec542f846e50baa4bc67b062d52568aa861aa92714c444354918116483aa47c38b03d207c41c48ce506ee0dd49878066a91b082c1078a0aa917162417a82810b42211c83e87c304b6001c16f4051845a014269ec5751a7a3daa368c7330b9a1b4408e54898c3e10caa43c74f0c354366a1d90d9283534ae2668d2b246e2222a42c4d71111476e0f290e09033208440c46518cb219442b04601871e18043944195840e476a0c8c1950321520e191887d10d64e72a40ce2b08a237ba928d25125a106460c880288d7f1adc26443f5832e0fd235dc6bb0d7e15828dcc573237151fe04383d8a8fb004c012812aa783003c9e0547b8a9a1772a3cc0f7025d477602091dca8ef1eac99d54758336029a039c46500e546e622783b3237251ce28b85190c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x103445b89d11aaa20a43f28398884f276c05c895d09aa489420689d08583108c9b141d583aa05ec08483ad10e6182ca8382c113ba27d44f6895f1172425c28a8185016608444f2936f05b620f44cb94ab09262352160c8730c16541c454838302f6042416085170d62109c47589db12ba2e7445b870b1106135405985e310ae208430886a911120f9c4f180d9092608244694427830a1ac428b950711520e0c0bd81090756133c293883d1072109c42285e50bda10244ab889b015a425c108895312b252ac24988c0884f19bc33889530ece2282160c38302f604241d583ad13b227ac4ad88b11166138428a85270166528c2f68211188620c441b8f6721e621042f183e707da0b0435780db203a109c811487387ee107a0eac8a90212103c305889311e602e4060887303aa27644f588f709c2084c0bf8f07151e524446848f3915223cc2f581d513d623dc9a8894291e727d44f686bf12bd224e207860b112623cc2f585f112bd23ce454810903aa27644f584e1119f0dcc8ad896c91630eb433786711e45224e05c840f0c1622a443981d513d627b410993db128507560ea838302f6042447593fd13b521ce38185eb13ea27b41098185246d182e454838302f604244e489d113a6273428a9097099a1ac44c785270ce220e442285ed12aa02e4215c323235d0ed61d583ad09921e4c260437fa10a0dfa086c3b50856466a084c17b093a121c24b88cf021221cc2ad85490aae1544466889313ca083408689e125ca20c441b883d100a215c3f284cf0c161414479893d2a0e103c4ac89fd116124f64f289cb1aae25645ed80b88c17133c4f28737075624f42e18bad1396107c1e1860b01a23a4c81e90250b364e525d6d50725ba256249ec4cf13ca0eac443808b127a541c2078bcf12b124f61d589cb07863f9a449c497119e155c2a881090a92156c466820d10e604344f087371126132c282919511e620c40c088050836103445889cb016a0f0c91b870307f9224e08689e1088e0eac20689cb099e0f0c81e90251d26224c82648cfa1d6042624e8108911f1414238452b87562eb2084c1091185058639b88ce821304f42958873021a271c471810912ee227c24b897b0e6e24f48ec410d89fa1672084c52b002a009c09488e30cde04f4100849712f60a9439b888f138e21cc36384470742103c4b791df02c23684a069211021a042427e861f0ace25dc325929523b1477e18e93dd22bf1d1c8a3452b90e6230c29588730a0a457c6d0c13d075a1cdc106940d258618fc9ad452b86e64f720b0c3ad0e6e08346d081610c7e1e2423888350a5521ce43989868c3b0eb4337861ca35b3e7c7aa82b51f953dee10891ac9127224c44249c3875a19bc33889c2927310444bf4873893a24e44b693dd02f6230c10588730fc620e47bd915f892e25ea7bdcf9309a23dec4bb915f11c524e64988549002a24e483d80230aae0e4405c82ad0a9200542f080a91f5106a64bd81a911c54726198817a937f3e7c7aa82b31d6d24e62a4801520f6008c2ab839101720ab42ad865f137e519449c49bf875a07344df51bb818252ca33bc7310cee0e628c1c70f076d457e27f9502a1d7121c4f148eb875a19bc33888eaa1c7146428b89e0a1470eaca4f5047a736524a4c7c3ad131e0b6c4e548a1875a228230ec6710c39254e1d6895305b62562791c9e105b6264a664d18310652fae1b9896c97cb0f7c7e54bcf988622c25d6c0c308112e762f585ed13a2541c4ae460b8bd6182a4fec095188527de1e1915e938f0e041c380b912a107ce0f987289387258416d8972933315dc9744907863a0b5c12682f5120e259633d8314886b146428b8434927b02d4494896f2a0e2542494c0b30176227c207896e878b009c00a83c491274b8c3f4486d8aee08f23aec591280d18764cc82db13cd06a64c382010a5220cc3c88391017215240118557002a0eac1d681a907ea25dc83d82ad126218746e486d581160d662e18f228353259439882010a5220cc430879110621f441c880b907420e0c0bf8be50daa1ab45d68359035200d4369822f056e01b4310875d214602b4a82893d017624a23b4c5ed27b51afe26792248abf0eac1d686be8173157c05c896d2736432a321c4f90b39157e05c896d042e03042ad85490046155c1d6837310da540c95a87690abe0db495582af0cbe190a3b4c86d2a060dcc2ad85490046155c1d694ed0cbe0db41578643a3ca1da4238945d0c8521b60e690ca8173541c05c886d113e224c4e188e312de25fc4e3885b12fe25bc2f5893117ea261c281841e938f02d426588391016458c8fe897b09f60fc24e1c8e30e9e15242ab8373239126f6104923493730c24139498d84324aaa449c0b9131a224a4dac21f066e051ca6c831693630cdc0a39268912724c4449889f0336008c00a80a1136106be4c389770e5e17340d749b18a92155c2ed809312fe3b142e68986935f066c286498d817221b40cd8023002a02844c6499da37618724c6c5490046155c00a836f0dee0abc83d89399f5224c2475c99505b6278a463c3c31391228645082db116122a645489f70e7627f2454c7350e6e27d23b4c5490aae0eac3b448938a92155c3a791c890db0eaca7d8cb08ef31de495d48039fd63fdc1ee8fd88fff0844a094769838e176c443464387560eb49f88fed1ff2) (ReplayFast.packedGroup 6 0x4242ad854907560eb40f1865d0562141c28883f513561914098904b20523bac22881c91e79078e0d588230212156c2a483ab075a198c15881e3204640a422983c51e51078e41181ab0a92156c084866305620eac1d682f12096116c79b81e31dca0fb437b904885e30eac22784511e7a078c37b83b085630eac1d69025208a113c82841e383924e6a0d5c1ab0257105c09541ab904604240d5816789960bc42ce81668357028c1d583ad03c60fd44d382b1075a0eac1fa80a31a96239c103855f02f205ec39b852710661e441d683ab07ea239c49a809b03550ac60bd80a3075a0eac0f183f5134e1cdc293883310c204ac4118109076a26ac352870d0e32191436785c30c35078e095840d07e225ba095c12b12fd059e34884ed02ce23f2095c82301460ac40f1812b0b3a268c26a83c70de612aa0f1c2b11046028c0bd81090ab6152432e9499075e26aa095c4cb0562208c051817b075a1bd47b981e302560dcc281841d12da269c21583a08257042401380150255078e083817b0e6a028c1d686431a96157c4d388e702f2078c0f790930116025407188a4856316bc2d383ad07560fd408482b106e214222d7c5a7075a0eac1fa88230212156c2a4865d0a0e143c7b981c92145169e1d683ab07ea208c084855b0a92169c32e95010955169e41181090ab6152433183ad07560fd425582b105e112ae1d68ff91fde113c7ea412b8a121284095441d90460eac1d681c912ee108c7e98fe507c23afa1e3c3ab07733fdc3e78fe6875f19142e58ffe87430eb44d082db13110bc627084d513d50ac62a4855707560dc42ee904683ab0dbc4b640a38146208a098c3ab28ca4152051c7590ab6152408481d50cba0d540bd8027003a008c2ab83a10aa20eac1d6864509da04c417880a3078e02e4158827507720eba1e3c41d11d61cb420e9389290626521dcc10901460754288875902f619142ad85490cba0eac0e69465076338e4775902907ce3b7a051c17b03aa028c3ac813111c651041aa80270ab60bc427686450a92042432e801d0046155c1d0855107560eb41dc83c701720ac413a8531075f414482b9035208240047d78f9b0c5203c41d783b10b2216bc72e43b989da1914337866b0cda19c445888910a620ee21e3c4ed0c8a1cb41c8938910fa21ac9ce8323118a264c24784ab132104c63ac84ed02f619142ad85490212075432e8027002a0eb42d383c72a0604c48a543c78a62169c1d682db0eb213b40bd86450e5a04240ea8027076a12940a389b112da10749c489e310fa21ac94b831d24d10ee61d083ab20a240d482083c3078e0ebc69c83b88b4f1d64276817b0c8a156c2a4810903aa19742ab83ab0b4e414481a83df0bc241722d3c3ad05b61d640bd855b0a9204240ea865d0a1e141c2d381cd2145169e208897709da191439684ab1396355440f8877271112ae27686ad07560eb42119485205e412c40f83df10ee1b3a213c2090f35107635682131da90e0e16088192909059e26595032a0105861c18735084d028e0b086ad03aa066c084870b0a1e1a442ad85490cba05ec011801502ce2764255860b0c3a028c2d3841d0f2e277443f94048c3b0eac8518ee70822231a305c08b012a428c20e88ae895705840bd872d02fe04244ed8207248a368c2e1808b0955059e39683ab075a19148289057206a1b4c1f0845102ce21fa0b0c1d503360424385850f0d220e0c0bd861d13e21ac43a889fb0e6e058489888310bca207c6aa89d70a56182a3a8c10913be27c40cd8027002a0eb4250812b11ae043c62a848b13cd1a4627984ef13bd169e0bd872d03aa04242d3896d0ea2517418e86d310fa21ac4e186908eb307544c3470b8e1607543ac8023002a066c051841721451d6620c870b833607540848023002a0eac28883b50d4a182c38580a9110d1c2e2a4855708361762305c023002a066c05184ab0b8605fc0ea817b0212182c4ed89fb116e13bc396864524a1182e0bf8737040e409c92288bc895704240ea819b0a2253fa0eac1d5075a352c9cd84ab03aa3b642af44ab83aa0eb46a584ab11c512b63ac806289570754321817b09561cdc4bd44ab83aa157c0bc864312f6409c44f41d592ee075408484ab095a10642058023002a066c05184dd075a272445680950a6220842118eec895b25dc25584dd03aa04241e184190336009c01180150756028c29884a11dce04ac04a860b115d12ae4bb81d502f6042425584cb09aa23c41b9893f0ece25b44e48739078612b420e88af016a2d82256c93f0a92155c1d589dd0bba12b2255c97703aa208c25580b912da0dcc46f92250e15208e08489708ecf008c00a841308220294a7544ab92ee061435881d50ece208c3f284aa904707544bb88291aaa2224410c40b0916272a255c50302f604242ad85490aae1544250840b082e122c2558423225a2334197820b283512ae1d583ad0956411441183c31036272c95888c88ecf25dc0ea81090942009c00a812b0a62182c1e1870b881623ba305c3ab075a409482284511e71109e2f593a283ab05ec08481d513b227ac4a1873726a2138446788f683ab07540bd84270e6e182c4b6837312624d4447146a984224dbc04b88370bc6529a305c4cf1f2620c440f8d55081a05ec08489c9212e10ac4c7442783aa0424213841b02f61ce408489db09aa)) (q (ReplayFast.packedGroup 6 0x25c5b083c30dfb036437e920b0ee921762f5885c8197032c01448c184223b5245fd29101c522f61918cce9173027404f879a916f08448d848b39a720ef2458c0ed086522be3898711049a090c0fe8e99028e1e6c6938274915b439c1fa48a98e5e172c93648a58d56134442088311771169638e87110d45168e23291348a77139ca7944238b4a14ec2d143cd88460f321c1c3830355005600a94d691430054a69489f802a53da44dc01524bd194600a86508d77005435d4897802a52520c8c0150321224e00a94468f8b00543e24891802a48aa33ac0150ce9222600a9430910300544404883802a51b200dc015003521fe00a8c4a902f005440b487d802a343243bc015257d21ce00a898290df005486b486d802a3b72422c01522e520a600a9154904700548824821802a431a40cc01521d11ef600a90728f3700548384151802a0542014c0150051158600a85608f17422ca60905928a51df609e934283e707c40f94767841e0e5a3acc4db13ed1d4613f8bc68e471adc931459da69616720b3c18f02cd1c2e01f886c8da718dc73246cf90de3442348c21329191976107941a8c8701f493a461d802a0afc0b0916c8c1708349c945af841a32922d3c03f218516762dd90ac8b2318bc623455f89de3d222adc2891ca1155e2c987228aa31ce47b6454982c2258c295c29d125906160c2925689bf025c2e7877c89574a1c87a82c2885717b439d910d0f7a184220ec42b09d61072215c8f509a223e220ec4df13d11056996933a87e31a9435586ad277d0f1e11c8235067a25921e2c18d09fe473a1dac7e3101647420b0c94d046a08dc85b8160875708cc11a829282c325341d58161083e08d411b90ee875f51241ba43ad816a47c21d5c0cd0c0650ba1c1c81911110bc6339838282c3152c4a6823524b608dc87792d70e320b340f7855d1ef208e41b581610a6215740128233046a131c24b84a10916110ca3e8e6b052624644888915117e23640878c5482c31c6411982352806125c245849f1cd60a4c48c8911122a2494487890912421354337816085c70f5c65842b189d2456a113c31506261c3c8ed4027832e009a0d7d4d1216d059e171836a822b1a5434d87288213185c30c862c817315dc2b48f60814700f408a40518b220142013c239046e1b0c1b540238992130c35b8510803b3af47e883ed1fd5005649880b90146126c0d7801d044e1cec0b381570046156c0138549002a0eb44b98971025e04f48c98e5f11c619941588bea8173028c24d8109044e059c0ab82f122d6009c00a83ad0d3e0ac405c9169120a25c40978e6882130bc41d580b922d225b40b38227035e04221d5c2b1044d0e86105878b18f90bc6178889f074202e400e82271ef625421d0c0a3093e128c1d082b111a50e86051849f05e2082c00e8023113e43644bd42f181464adc4b680d104ee0bc40118fc11f7e028c3448e75006601340308773109e4bd47e443818ae60eca178c01d0046028c1d6869f068e0cf44618961041604eca0d87df0f1231f40838f73093625c2160c04d2949042600e802301461cec8608165026a04f44c8833902550076051849f12f60ac405182c1021200742a880b912da09d41a182968583241400e81090aa209cc2a48015015639aa0f1c4e1235d04260f180a305e21a7c19e8109093625fc20d83810582232a1c0c015004e04bc1d68f7285e3028c0f181090d3e126c0138015075a04bc72d89708583244c02e88ae83c70b040f18923004645ac95442c183c6028c33d838d0ab615243a482c1025609348b485f909361a8c8c090df05e21ca2160c1f901461d2433d838d0ab61524160872909361a8c30d82f18db21992160c0231f7e0eac7e1861717c90ac6011919683c7152400a939e835719cc16040238046059e46181098946028a011c0a3093e008c084831d0146156c013855105de059c33d81ab017225b495b814e8357082c8f0897a82cf008c05181ab256e059a0eac7490d4506be24880a282cf059c4b641ab920a0c944b041a9816a49f20b3c32112c104c6049829d1d65008e18e8549002a4e7c051849f0936124409881090046155c15783ad1216225c48089171226247c0b380b922ce34ac33b88db1236352c49341679216028c2ad802722d2240c14e8f81120e0bbc7ce413184ee0cac8b580b922d239aa084c1090642258409881090656082c1c083ad07560fd418e82db0352227c4bb8973120a04f40b384150a5606ac209897f0bca25ec26791d929e64eca0b3c549002a059c4b783ad07560fd44bb820b12a207544bd873f0a5e20c44028d56835304c408480a3035e1cfc0d441af875a0eac1fa82db21c625cc09e8977035e06040f188e2844f07544bd41e386e2261c0ea867712f5075624f80a2835f082c1c080a30ec620c49d681a883571cfc39e893912f506a624f897a82630424190896102120cac098831d0a920054482816784ba4ed2098c92912a104ae33d8318821325b41b688e3075a0eac1fa896d063a07541b68109075a0eac1fa82db014625b40ea874d0172261c4bb895112e604f487089c7044e088c4bd889f0e6202cc8ec410991c62584084898712ee24c4113822309be25ec0d4889f23d225fa084c201063a028c192890512624adc6a8889f12fe024c0d740a3904604240958167025606ac41180a302f6) (q (ReplayFast.packedGroup 6 0x319c622885311ba366422d83811c3a1fa43f887ed0fd641f440687870ee621443ad82590b1a018c2d0859f0bda02cc338815702b60564344868b01ce44f43aa811b08ba05f46c0916f1ed61aaca4448dd8a92361c68384690d3e360489e80ed08a235d246cce230a8a447246acd73223e235246bc0ed0fe21e1c4d7811a91ab480446a8c9107da314a46ad2011b2642f446a83ed1a5123566c690bd11aa2364290851f11ae039421f8d8091af22143f88787007a15246c3851d0a3e235a46dc05d1475236601e85491b0e147428f80ed08a222143f8878711af369408d48d59b1a42f401e85491b0e111c234845d11aa314c6578cd7198622143f887870236066c46b48d5888e48046c688d90fe21e1c46a48d9910a236a46ad0bd1b1a480446a88d911b70fb464848d9888e00f4076811b033615246c384691b32235e44287ed10a215a42a48d870a3a147c7028f6a91ab15246c3845d1b01234e2a48cc51b0d23462b98c689197153c331487590ea232a45ac5791169233e3449249076523362a484691b0d232e018804b04f6018a464c00d24b1231e0e58c4c9187003413848bb917600f40198c58917733b40178c72822f00f408b48b58b6e1bcc2ed48ab8aea46ca453c61f0c4234c46d68d1691470cb4601489d906e178c20e4899827a4b1244ac51f0a4643ec6bd47d38aaa151c2ee46a78de6177a2a4c6a70a921f4a429c04d1aed1f4e291851f07a635ea3dfd477109d15262a485b50d4e35ea37dc00d1c5d1b5620d80a68d4f0f746b946738c3e18846f18dad1b3d15266af851f0a4643ec2a48df107de32da2a4c3e907d6334a295c4e7235d12d625a94de878f19cc9b1437f87121d3c319409381ee4372038d2f705160dfa013c577007e113c038402189ce136c5f34013913a009c0108237002624b44c283c712d20dbc1b9854911c202840498eb2878f0f1c39c873f02f6127c4bc43c7925a05840598b60804f1b1c013840d0816227429583c713e514ae0b087310422139c8ca883710ae14ac4be4613a5120c6a2f7c3ef1fb114ae39785cb25b906a66a780310f461ea43d2907d0ee21d6c2c682f3035113e69b3834c883b084406c43f18e76184a1e3c1610bda27e42e5922d285a0f1c4dd43598b963a12098c20309e617ba013c131004e0fc493287f307e204c41ac841d23c6009c0b0873b06aa216c96e83e307ce310a269c4e913f910760b089d5135a0dcc1b7893b11da2b344cf43f186b204c40138161115622ec1f888a706e60dbc44a88991146081c14e8da70f8220e49aa43f19156009c0b081310bda456c94382131dfe1f8c40583e323a10d6644e8131004e05842f682110a750d5641c943a804f009c1aa8131113a05842f6898512d2172ca16402786aa009c0988359078f05844fc88f906da214c4a3435986aa00842ac83d728ce231a1aac161113a04c401382bf0c0e4fb42ae802506aa0e241b9836f0e8e23e447688dd11ca14740c2829d11ea4cfc35b84f907821ca4260847b092e44ca1aac161113a02cc09885ed046608dc1aa89ad285a4b6436a893a86ab058444e80b30262009c2f6835906aa23a21acc6c702c202cc09885ed078e0d5639e942d25b20e643f1880b07ce478a013c89d0262009c10181610166025406c877521e6152488641a98b423124031402782c204c40d483550166009c4a4836f126e025496c4027826206a41aa820302c202cc0138093294e4b643ba880506b227546ab89ee86b30dbc4b44355833605841198021046e004c45d836f0142226445383591ad906a644e8161245a04c60b0889d016604c40d488c907e210741aa88dd11d21cfc5b04355842205841aa852b0126529c2f188370fc249bc94389c513361ae49df435589a60d548ad8936883b273c4a389a51376009c46189e887e3227409881a9119205841f88947134a23e4049802706de080ca5389e913f21ddc0c0841d0f22513a1f8c0210352004c050889d026208cc11b821107e22374472802706de23d447d83591b910fc6108816107e214ac04994a70bc620dc93786a7133e1524a7e46a7804e0dbc4f7452b9266009c4a043f1925a0d56108816101262674a534131826206a44648161112a22ac45a8899040e05fc14e8da70f821efc41c87d30d4e1bec2974131835223240b08131139e251c47c829d0406024c6d39219294d04c601081a9002602841aa8161026223842a4892d012653f2098c161046e23b4098893a83a3017472b41a9919205840d4836d06e6074445d8949135227544fc829d012e53f20e8c1a906da23240e8897906da258c10886ad07e2482449d43f182c20fc43e0852b1b4d0fc639893f483a3058445588b51132228c39886ad053a369c3e087bf10721f4c35381d10a5d06a646481a9116a1fcc45341a982c206a41e387f313f2273c1b889a5128e0a7499f8da707821efc8ac87d3163627a21e3c161135a27141b8899b126e0a7499f8da707821efc8ac87d3163626da0d4c161119625e428a82110e620f444d683f1131617c41e3890d035208cc11a8f4a9197058446589bb139e1ccc1cc87db21e651141d5891c91971fcc4b443c782c20e1c11c823526ce0f1c4d989c10cde46949b748c9882e25f2463d49d2925214e42989a480cb07c40f48064918b15e491945c19122073a044c0890b820ab2461c0b5041e) (ReplayFast.packedGroup 6 0x1582487c07f07ae02a42a690f912112436243847d1217008c2844909849a090c0ce87bd0a4523ee2bd88fa920f09cc44887bd0339241638b870d0d45147628e90cf0a0d240e8df841e920305540ce463d8af218f247ac5d70e86042436c88f491fb19d411548fba9aa17723dfc56b0f7e38a247cc22d04e923de31380a491eb08b42b048f38af21782478c891033923be07b802891db28ec502810f142523ae40c86f891d33d948358ffe91cf2d3c5a9832302f517c62f8926691cb03ec0aa48e395a63f8215acf5f1f4a0ad47fb48e18aea358246fd2a11f9523762db937091af0e941d48fdc91ab144c17644bd897a07ca469c6bb098d233e35b8198919b43443c68cfe91775074937410582960412073c2170182039c07148a783ce484a44ac38d028e0672446c74923011fb610b84328c770874060819c8aef187416a405580aa014c0ce4103820618ec17b42df88b600ec1c087ed10a21fa43e180eb0c4215dc455888d05bd22261448d4690f71194681487585160682437c56720f115de2bb8f0890a715cc8c547e788b61f9c88983809047007c09747b3836206723d7c7af0f663d0c22a8f2a8f6711242258f328f5f3cfc7a34783810a06723b7c67b26b91d867b28ffd05123a023aac3d707aa16f4262472981c210c21bfcb0b02f60c8c587400980120dfa084c0090211045600481148e3f0024a2f471380124e1a375c00929b512e600484b88d93002497646ab801253c2345c0090dd519ce00490048c9b00248c6464b80121eba323c0092799150600485408c03002430046358012507a319c009194518b600488888c4f00249ea458d801218ca2a4c0090c59148e0048e548a430024a35451f801232ca28ec0091925144e004863488df002494544338012489a218c00910dd10560048ae485f7002485842e1801221ea116c009227108ae004882283fb002486941f9801242420cfc0090e51067600481fc82b3337494c40e78012027c04e879b042a0e3c06081fd29e2224412f878e80df002431990be809f03a40ce811a806f16dc15580890f19009e31886c88013319c037804f006e00241428031063a039c4cc87a90ee2009c0ac8157190a38420acc7130e3e067a013c03700120a146a3851f0a3a15246c3806f0a0e1b1c027831d0e261c7c013845b02b2055c0cfc6a3227905664cc87a90ee200c42a48d87190a37fc9908cf281cf147c28e85491b0e01bc28386c7009e00dc0048285006237d43398575047e1e9c42886470d1a3632037c04f006e002414285491b0e111c2358d4719da37d40ae80370012214c96540278c3e009a027c5491b0e11bc2a48d87006e0024142851d0a3e013c6a3844724ed013e004803719da05740ac40099b1a002462f8037009e336c0ae822c809f002408387b30862328201bc009006e34840738009006e328462f804f00de1a2434f87b31a8a229c22d8e9680df039c00480371942317c0278d8d03f2336c016822d02ae0b8201bcc67033e319c018804f0a92361c01b8d8d19c60bec14481730a2645da01bcc67006208ac07380090a92361c28f8523006e332c65b8ddd074e01bc219845d1bc603b46c68853082910ce073800911a600de2a48d870a3a147c219844708d2117465b8df11bea440c6f190af0ce603b43d3803710a2189a219c5491b0e147428f85070a120dcc2198cb7057237c2219c5490a3a09665a991af16b9039e07385491b0e096422e8c8308d2325430f8c730012317c01385491b0e147428f86c7039a143212cc549227e361a073c009009e22546c6885305f614742908259086222ec67182e1045615ac144933b01ce1e8c3d487ab101a10cc25285138d124672219c3a70a92361c223846908ba37d46f1867301da10cc3d083cf0ec10b862a48d870a3a147c69085690a26111c234845d110a351469887f10fda229c076878710a2192c170811a8a2715246c3851d0a42147c25285070d121a7c363864d1a8910c62a4909b1b0d09666c68853009e00240ab81731176338c116828926664cea116c5491b0e34842b48e611a62341c6d68d4511a2345a0fcc5492636361a0cfcd8d01cf15dc429828903a603442bb851d0a460bec144933b0f4a1d6c218406380624672027c04f18da002468d8db9020e363414480e71a8e111c0cf404f8012346c63685491b0e14742908ce708d6013c25281571b72018c6e981599b1a437c43a933a80c715246c393211b86113c6a382891b19013e34480311b1a0bec144919c80130024031854908ba361a004c04f02b2370c2a48d870a3e1474004804f02b2374c03184470c3e36e42b9846b11760e043f688510c961b1c46b8ce683d7188417a8d432106373a0acc063093615246c3806308ba111c004817b1b1a42f43468c951bea38c40768cf680c7326c004804f033d00266c685491b0e11a402790bd1936039c6dc804f193642f407381590a92361c6838de3217a03b40ae80090506214c01785491b0e147428f80630ede1e0c089819b1c7d056602790bd193631cc073c1eb03f205dc00482fb0a92361c683851d0a4200f42b488cd01ce31b4641828108a2233c25240e7807a07ac0fc817705f614742908853050612943448ee9109a1dc43f78063110a05742288dc2809f235413b90bd051a013c6b98d8d0ad200f41d1822d05f60c742a48d870a26)))) (q (q (ReplayFast.packedGroup 6 0x151c2a2917f055d34862eb85d50836004c2b0422d849a08b268dc735253d19ce1c486728c171cdc3054d178e7618423d6c2830f59343677c8f0b05663a6a525c3311495341e067819c9a073d5c7ec82b91d712ff677c8f1d05723a6a451c8a317fa0c9c6084cff8e9e466267dcbc319ef2a2c1958b1693e330642768c0c91a70c5c9d287bc8b47234c2d1431393e208d4189498f889a263c8174aab865e2aaa679c01704e1305e59c8b27065e29c2552c32d06562a7a469caa506560cc460b45a3965a2d041978a72899313242d188d291034e944404ced977647445c84ce79786338e5458321175133166628ae909da2b7258fcb39163e2c9a66ec3df201d336e07f819c99af090c13f8c6299a7363c1f68ca6831f063c4d74193803e064c7064995932a2c5a664ce8307da3a1a1b3c36703e5331627784f318611d665e487591781330e6618e4f07be394a661c3ed07c23a524c5d14b131640ac3d74cb7882a1b22659c73119924652422c4e709c2304a40cd37702f519f62eb8743108a206433e489f8522227c6598296913f0a443a18725259e227c48c82e1114132ce12682430e86175c2ea88f512452b4e3a1824d048608d456946818d02067a657c749113d329624e8af88e17167c8c8870a994717e47c7436186c20baa650c08707a9327602a82709937027404f8028992b2d740bd910114e9324e1b0863293ab06344ea47ed86fa1fb41bb4c918962141a127cb6b049e2d2a641c32d02f531f635b819e93ab07c40f9818b13a90ebe1d7837c94d72bd45808a6b065e31f255cc195157131f657a8b0114d62bec64e8af898e73b4c1f7901698db4b0422089d698d30934137822d848608b2633cb5d232e2d4a4cdd0f91335317e7c682831d0506460c884c29563133c2748ab084a7094c03444c78d86131a62cc01f107531561768d48964329cc596832116412ace2778ab298a713a42708aac967b2cf426e8ab29897056495446bf961a2c4458b8b050d7e2c52624cc4902f5131e26384c908ba44ca624c331065a2a12623cfbf1f860f747e34c459d8e3d941598faa98070dac1bd41d383a63d5a5f5c38b03392f9675c8f5705663e825edcdf322ad2f3e1818154895702ec25548c3848e09142a188c295ab0cc41958ad4978f1e6418d4bb98b7e0aaa028c3a500a12a965528a96975b2d0c3f98b30973b329c6c782b91a212d8612382450a8a003c1eb4b1b82f62c3c58b917d14d90dfe1bf817b065a5312572cfa31fb12b4e1328ad2957f4c5455f4ad38baa175c40c89a2959b1b84a284abf9aba4a346534a8f849a090c13a94e911f127f67d08eb9056e3f624fdc5690aca3f624fccf9f1f960adc75b49f78aea068a13ec57104f927d675a94b71f7527ce1048a168b03189c2c049f18d060c5a4f7c683241927b68108f2708a6407a004c3890012152423849eb810a48a24f4c35d05d615544ba49e786da029a4bfc54912fd279610c8d5083d307a40fb817693c7071c4cb46938e6a1a4a360cb93157e2a0235ec36b0d7a1b024f0c16b13a1277e37585dc93bb4cd44d7428f858e0a3a4c3c869045507f60fe8986927324e432349db8af21bac2ed49d9a2ea1a8c33d82748f8b02743e249cd8b7e27324ebc6c31eed275637586c493a71d0c30d41098af2042433249578382255a4e8c627015124ee00b893a939f06dc3138713001a02924e6c365055516362c6913282eb05d40b981ce939707a40fd80e293931cdc9a849c785520aac007854520f51dbe3a6876e920324040bd49c5803e033a4e1c05504d927064d78627033126ee10b81ce93731b8c35b9373110d26de116852293671d5444349b1893612741a649618dc625824d5cdfb03ce26aa4d7c0e101be06724d6d359087926ae9c1854d0a4526a61528a3e934f17e415f8161071e26962ea87430bae1b844d1c683033d26861c782cf211e014c4c8499f80a609ca483c09f120d2676288850d08ba0fd24cdc1b9110d26663a08520922f0914123800d122d265e12b93a8932b465c58749938d5a0834a574991845a09ca4a4c949150d263e22b87ae93171ebc22d914a931316cc4c3c6bd0ac11a0633e86810ac126162aa82ae929325240bd4983841a281a4bfc58d08e125f602180a492f747bc388914692f322842d240718d1a01c2360c6c10ac10b9e173836b0d8610f24bbc54d12a125ce2c3924e88771aec21d497188be33ba4a6c94d223925be228845b1ddd25b62c68969882a44ca4b1ce9d1d4e113c75149618dde067a4afc09b284125769f48f3a92b73a7475283df1d4114ce0e2853304511a0e341867f0ac125663a082bf02c21a5c30088a092af427405281550c4d25562de819e92a713849bf49518aaa1a1a4a6c54512e925265d3935717ad1a7634b869d033d251e23884a492873b8c2278ee092831a1c0cf493fa9960b3a49ec5b70ac124ee00f815492032a345f182a517dd144e0cf836b0a261a1a237c46f037a06cc480436386c60dd249cc363033924de23f8154926b1b84376819e9267192c1a689318d321a840cf49298102033a392c7150e4a186a08dcdab0235249e0198569268924962f086b30ac1248e33a86a2924305ac0b8819c923f1a342b39188923b1bac34585e09237021c41d49198b4a4b4a48bc54304e5245667d8884922716544dc4911849a090c289830f0dd6) (ReplayFast.packedGroup 6 0x2ef41918ba695fb2dcc5c6832316d50886110941095f71a0c1db4af1944a4b54473478381021e0a512caef02f60c9c5a74a07a70624e2500c627240d1b9607b86328cef275c04483f48cb30e2c9608e4e89733efc75b83eb1f8d04ae20b812a864b281c50042f188f612e20f3caf116062bcc57c8afd05e22bea095c1e7144a25943a4867b0d4618c409581f5212a07948368d4f052e106c00983251b4a15e441485610dca383a192c7490cf61a8c318838d0b22106c009861b112e17cc2fb87671d2e490432c8c4b15de366471188ad235a141c19286770569289614b81e70d1228949008b07063e3f2473a8f8300c63d52583c297144a480462581e70e92438410c8aef0d12106c0538a111d8639247568ea900c716240314a25852e079c3a48607259e186c35187672482312c512831f175a3f2c2e9870a944b079c3a492cf0d46106c0098caf0c3617cc328876721c2086428880a70bdd255e3f98ce291bb1b7408a47678836004c2f985f512f11d4605380a5002e255a113c48912fe49820f3c2970ece36e414b87671d322c1c512874f21c2079c84a8219052e1d9c20d8b0920da089c25288dd088e480414b8c4b17ca35d405c8a1107663b0c72487511d592c2614b8b0a944b1d3c5124b07852e1d9c6dc874f0ece0a5c96793f31615289620d913a856f3c7478582b71d351efe0ae8f108ecf1d9c3d6c40d1e4a0a5c20d86071f7e39d47c18fc91d6e3f042b4802d268a1eb415f83e1012e3aba385cfbf1f063f247aa80b90b121c2a3b3c2970ece451479286071cea3f247e087bf1ea91d9e3b382971e4a2c6a50fc3c11d611d9e3a790e10432106c05391a68be3020c1ec43b59d9a17c45128b4116122ccc59691d5076a1d9a2f8c52b0e62287c58385f116493b760bd8b17143a1aa45824ed184ee451413c4a238106067233bcbad09a2288c33b8b2a9d9b2d0c8cb8b3095472a8c76683eb07da4052766ced107d23b32757cb0115da2bfc50d8eaf15ed3b5635c83749da7121c23d940e9d9f151c83d4cdd82f62f0c1978a8a982f3b3c60b83e919b93b3e805901507ba4042764cb3b164e2cd433b8a209d7b2bd43f98afe9d672bd48cb8afe9417080c50549ff8422081c4ff4eb182f62c445828b17143a3abe39b85f09cb3010c991459fa012167c764465b8ca6196c2b04e4b955a2c9c59a84e9235d305e80383e320052a8e805900707de3b222cfce591c960ecc3f5875b0b3e16247588eae9497259418f4a0f982e2a8c54383311821281e503832b1495281e503832d141d2a565528a9498df100c067431f863e31ba758c3ed1f213a9e04d80971429391e1ee8fea9c3308b464e4481890225a2664c4170bbd317e6418b5284ff402413f8c5f19920fb41418f90897b12f40ce4cf78d060c62508c09b012e2842514c0971c310b5630180cd05a928065008a29065e287a13fccf71c8e0a2c13f8eb09d4b351c731498b93163efa72cc5690ade4062725c033007a396267bcecf1c960a0c757432599ee2cb218fc325150a0c7c541432586560c945d24ea394ea01745164ea18366015274ec5ed28253a6657791c914e93a5e66d82ee9d2b11a42884c3ba8360e5c8e98c3a86f34b041bc4d818aaa3602749cefd1df5300609d8c008abf157c56e4e8796e246bc5c0435f86060d7c0ce4e8396762c9c1e88b348dcb1b9436c89a29cd307140dc819c9ccb35bc66f8d950fce35a272ec1c1036e067272acb27232e2cd26d3c543230d2c2e0bd8da702f62c2c1948a6c9ca74fec2524cdb81f6336a4c7c41b0bbd262e6a38f5483f307e409747af93161ebc22c898e92bb06344ae4da78662369a728cb5d225e29d24aec4ff1375256e4ad895d07ce0fb479445db8af21bac36c85da9c9f16e41e94e399c722a1a71fcf1108923c5a71ccbd7174e4d045ec44bd897a32da718cb5314ea0cac5774beba7ca18c407fc0ff01f62fac1754e2f9a8a2c62708c5b907b117be7088eb90bde3f52708ce1107d20fac7624e119fee38361f68ec09c0b422c00e4d9986ba3ea21bccd1506f100766cc801c9bff1d043514dfb961e1fcc58b4df58c6219926f8cbbd150e0cac5894c7d8e8e31f24aad3ab0a9116e62dc89549bbb37749f84827a7ae209a6f1cbd7235e2ef22dec5b90b7a24c26eec4af1ee535de6bb803d00723a6a6e9c2a91f51373ea5893ee9b93180495982fa9b8722ac7d84db9989229b45878dad865e05ea6d5c74d0cf6353a290c5210691369e1938a829b4b0e3433d86ea92471d0449149a3871a268a6cccd9923f23b12413c827033d36661ef8d989b471a042524da18e6a41fa6cfd3d72986067a6ccc3e71d7135d601f8d749b27067ca6494e49b1f02247d449db83de423a34dc6950d36276a6c6ca47235e293a6c3cabf126936062a385da9af721b41694d779d7200d47884d7580723aa24efc5790dca277a6b9c22d0ac135b63f38f529ac3150ca3d4d5f8e3a0c6a6aecfdb1fda0f847634d558ad24b841d94d519f863adc1f08fbe9a9f0ce49f948fb883623ea394c0df0e51018e1448062879b1ce41e640a388a2028a00acd2b002918b610a862c9a8b173c8fb49ab858a26aa3f3c03d0fcd013e01a804e9153136c454489ba5ae226a66bc45b286918e666b8d6a86c318e41b0463b871e18ea69cc737229934c601f92ac9a574e440094d2986ba)) (q (ReplayFast.packedGroup 6 0x3eda6d8cb49232e2d2a2bbc25d0aed30460078db08053049c0908028903b05ec40e89a91e7608245454a33812a28ca5d4cb65232e2daa5c2cc11232e30ba5b4c12b1d260a2472d447588ea1ffa4a9ca7516ae2d745a7935f12a527fe10689fe96132e045b4935717092a56a68808885930b249c147258e4a288ca1f48a7914e2a545eb43838706229c5838ea087073cfc7918b09232e2ed45f38be107062ea2584c7f316113cfe5838de29e7b0ceca084c3b950e2c4c5eb8a3b0e6e41da40ec17b08e210842438f3b17862a2c5f08c3b103a4ac279dd197150a0a945df4667a536199c0a386aa9e6f29d45ae917d16a53cce12e906c90df1a344374a81950205ea6efd4b90fd129a65348b911bbe2f0a340c70f0d013cbe1088a389c5b2c5c8ad8b0e9b4313a47164a8197220cbc5404a0595860cbc52f48cf99b60ba223ac17b1b421cdc502936f106a233c40d890117c62a34966847500ba059261cc4f318713cae1c683050dd53c9e3cc81ce9e472ec45e08ba507062efa78bc0110b1f0bdc2a7858e897b11f423d84bc9e170e2c4c489309d070d34741940909493c1e1c582e89e033f5c78d8ffd11a23ee20c7c38b031d394e1ce87529873137461c477d977a28ec5eb8bd316262a1c02e877c94830d3472984f8947b0e2419a85230525281650e8a41119e28124d4c9a91479284e7838b16940b284c7808a3e935326a45024f098c3a0b32783cb13163a4df42718ff89e03081c2974efd9db2148a77dc2711cd53bbe0408e389ddb22742934eeba1a211c2774c33527bd36860bd8b9515922fbc6d08a3e9dcb28dc5029357147d3b861c6834888973f4c7ed844b1fa93b7e8df87d921193b469cc844d27c5377e74e8bc498f73d5c7eb82891ced2b6e1808c7a81eb26c424d941481e74ea46ef80f301ea26ba4f7c9550cc5157e56d89ef0abd3ac63d78ea09d5f0c241a64ea1977a465c5eb4d0780aa0c1c6834e8386760cf427c4e6f83f638e227cc4f90949397e12e82929c73102420f4d8d9cae39dc73987e71d01353e126826d04863a848624d1b8c3a423a671cf5f1fea0a2473d4b3d90ee483a36fc0831075032e36f819e818f031c0654ab195622cf2534d19717de29a45ca46138c260d2a62fce6f1995316621e913318b24d62604c5ed023906fe0b4819c836b06fc0da819c9047003c41146df845a181231bc6df0c6e538a5f2ca87177a45f45eb4b2b82f62b1451d8b931b422f62594c6b729e92c7e9c084c295f72ef45ec943317952bc600c858e954b20749664aa3a1523452268cbdd09a22f5254ac4cf17a9133626684e317d9157e56d855e94d317b474249ef89aa13bc571496f80422fca47bc20d0b15236e0c684c2919f166c68d48a789c213545f347ff96322c5c50e8b050bda1ffa451ce39150e236c58947ad85d64eac38f475da1121d72340c7170e3a1c8434047258b6a51fa07fc0ff05d90cb61968a688e17317c577459f82a61a1424384bd05b50ede85584871ca50a56439913684ff2a946048331152907a60dd88f6829309bc11686b9029106c62a1854d0a9e4a6c4f74149849a090c137826d138608b400b8019119d050e0bd8b5d169e1f3453a412b9e0240b47a0844f1e5d019e09584a302563ac410a841b0026050c1b981490bae175457d81b106fe0a549878ce52286019a0d8c14302921754758812b042a106c30381b1023e048c0928ce504f205ac6b588f70c9a18749c189bf0e1506c60a4814302563ac410a914300ce04ac2508eb102860524768930f052a0dcc4ca41499d62050c1b9812b03623ac40a481c7234d052620d81431d620dcc09582152286229c0f4941102920edc0e791170996140c28285010c6a09fc57893f7160e025c4b1427f8836181c72f8d8d04fe167a1dbc12b1d620854a08814306e63b9475881430e8607346718c1683630a5c757414383623ac4095814319ca0a5413c81250cc2047c45184a109260edc84c913319fe0dfc58b915329c20bbc741915b25822cc45948b2b28b250aa1dbc12b0942050c7588125023e380c3d64143836204ac7589137042a228c8a181cf21323b440a181e9114e052424e913322324c3c3d78295162506c65518eb1025625bc092811f11460854249840d0362353c0d9837707163b941db81470e1e1c745f28886836325bc758812b0246106c0d8872501492a8e758812b12de048c451841b15464c8c60b496f92de04ac75882152822353c772496f8256229c2508d4f052e2c7a451ceb1039625bc6a78edf02563ac40f482152286229c0a49411093a426463a8969052e3dcc4514edf825607a475882152286229c0a4896f0336055c84c8fc91f7e3c3c24e8569014625a47e24ed7852e45124b7c2971dc1258e4b1896f1dae3b7a6c6ce87012e3632770cd4f02563abc6a7812b1d6214c40e588a7163f106c79290951f963efc20683df0769228e4518b1e9d9b11ec0cf4eb19a9e3b34758812b0836004c77085d70baa2bec7724ee7802e4f5a772c29706fd3b8e00b93269dc30a5c6a78ecd1d5e04aa766c2971a9e1b540958f250942106c75b8a111d653ac60958cff06f93abe96783b706fd1c9603c87249a9f33fc09547258e4a2482671ce150c352f960ce858d01061d525d6cbc317922b0c5dd88bb17212c260bd8bc306462ea2347c73721761cdc3474b0782f6) (q (ReplayFast.packedGroup 6 0x1b142108471297a11d2362c9a91e762fcc9ff9223178511d622384cb08ba147404b90f7139a01dc75c422fa132383c2bd85e1075216cc7958d48820b04147ab8f1119563eca082cd47020a3d92093cd471ebd01de46b8d471cc63d8477c8f591eb63d747a88033110a0134076822f00ed045e01b840d0682045c09392531046071c41d8191a3e632c2093c117006e1d3c84c927b06820cd41c48cc90c2e12940938293049a06449f88948832312941c4850712923dcc2588ecc824f33242bd911d0bc216cc2da86eb19623b4c9834117806e10342438497022e1184235874f0712383c84c8037066a1a1c20680130dd615842bd82930c2e067c1cd847506da06cc09386c500aa28f4a2a8190822f1d3c1c48e0f21320cd43438617033e004c37585610af60a4c126927b068205ec772811708e210841cd847513aa073c51e808b0c86470405687ff113a4dba3ffc17b230a2a2a23ad099014e0dec23a8cb0822f4264a5e877d09fe045a3bec99d06f51b3e3aa84c285c705ec53a8b5d26ae2d3a01bc0370d3e00dc25182e28d172c5c58790a1235d18de22a84491fe5147651c91af147d0b8e01b851d24020b8c18e84910936127c34c86372166265418e8c7b19c61d8422a877c8c6f0ce41da831d06e618dc41288a28c6f48042e1868b083e180c3ff86cf1cd61a2c3018f8e8a3b177c171c0370026185c1da8a1f076a103420b80370922126c17143b587123b82171c6990c2e1d2417186eb033e42641bb851d0d8610f41e983b519d232c2171c7490d32185c0cf8e0f0672267c19c86990e92185c0cf86eb1c1e48042e1826f1cd618dc67491f310460b8a31bca93099614743698f730c6d287e2ea85d70cea24d24cfd45b24ea47044cf82ce942743347b949c98af64e8205dc0b3017628c24d3c079019d268e5239197149d05d60ba8fda93273a4c7fc4637950e2c8c59a8b3b254e1ab48db42d585aa107a23ac5b521160f4c41d86c30325045e1b686c4806f0c7401b9145014e427437d81170bbe35843e983732236128424e849302e6107c8998d4b1dbe09c47358e551ee615e43314117806e1bec84e80a7228a022c20b840d0c32185c08b90f7036e071c0e0806906a61274249816d0b1a1c4c1a589a7213244641dac31d1d6106b65b891971701045e01b840d18fe185c30c8417014e066c37d909d228a022c1c4837306da086470790f7036e071ca638633022e05b419b871304e643ba08bd0992232170c1da93f11b1a05ec08b8bff1875045e9f88e8b090e11c42108445135206b43528117163a2c5c53692a72411045e6718c7b00ba045c1ee8f14876b2d8c5a88b5d132629d201bc3b508ea00dc18e8637094212740b9920121661bcc9f892fb170a39546718c7b0b360fac761463786a611d601b83b521660e246b087d308ea12842498337083e1a1c31b4475876a1f4c01b86e1216611d424b840b09163164449cc5f196111d61da803706de42cc1b98389083e49c423a8637926a10046584475869e0c742e1868508e90ed601b80130e86185c2ea85d7076a1b844d1834a876b00dc2eb85d50c2e105c3a1801306e61bcc1b786f70dc2268c1a7849d02e64fc40bd8bd717662b144e48b5686cf39241418eac806f00dc2ef41759e223ecca0b8f56820b351c6b68ef8806f480420b840d0c32185c082803702ea515465841759c1e0c7465883c110760ed400b8efa806f0414707909900260e241cd9119006e51541b3836d02ea24fc18492b313aa073c0ce889314262ffc671436786f61e346494037a13204141cd83891c1e00dc1b38e6b143e32c20bac34f092605d434389d486cf09bc64e830913a900de84c911907360e24707837b06ce39ac31b8c93006e2ba2649cccb19612ba64eb8305219d18de574834e86cf09bc64e830906cd041618e810506ee0d4c1a5849d0a3a0c247358994820b0e2470790990736324ca2a810506da2672082c37b127e06e40e592b300aa4c140238e6904e6244c30e819f0c6e0412649c39b0712383c649836d133a144428685b5011252f4544848713ae433c182838a9927383c1bd81b9193a39ac76e8aee92df1bac0654405833e10140ce4021804225ba612c5150a32146c6124bed90460f5a574c49d0a22284a450c5f91f11180645086750c0104be020812e95c708b413a44cf894619821dbc3b70949008601084cf17d92afe7978bc294ff126c1a944db957e29fc57484db15c5130626284c1010e31f620683d6940b28140bd4a13942605ea61ccfef089e3fe25ffcbff17ae13b45f94bff89c22e762738bdc95274fc45894929858a24a234dca9317fd06a62b581a889af15ac0d144d18d363712266c4d1099a2fcc26b8be691eb175447a486f850221ba55fc4e9187127066958d7a898f1c3426341018882040231bc5b30c6d26ae1c48c7c927b2afc5ce490f83de26aa483c553195d0b262dd82c891df08e447743a9846e24f20d4c283035104361d4810c8a27085c483438b8716144a457c235121d1aee11a88ae89931aec26449b981c22702486c1ed12191e561018794914b145c45248b3874a22ca4cdc1b71335244637089b880131d3c00448f5846a23d2484c23512111d4e11c8910898f1c6464942e7832e131a080c10105cd17a66c093690ea625022f3c5e70bd220fa268c4d117ad3a4e7ea8f190fce) (ReplayFast.packedGroup 6 0xfbc76d8ef507d23bc21f7c3ef206e0fac82d43ef87de0fb4818403785fa1f4c01b45db8e2e1c342ed427d84fa3dba43ecbc5235e2fba3f3cb3328662cfa3ecc3891db2432c4e1469196ea2af41588b8c8bd3224c9d38dd10bd1045e348811704122922260cd771a062ff447483b30fd21fc43e187ab1a863ad47dd90af1ea510ce7ec8fff1f761f9c78e40f59fb2351c7b140cf8402282a010c0cf001211ac01080938e864d4c37c402181ea033c230846b093a002401080f71c7a024c26384c113620ddc1be8379060606f42198677a97e0072260c0f70e9e0cd4a43839b23020ba49e885f506da449c51e4021819e11842358497093a0024674802106ee4b049a98d490fb20072010cce90012521c9a985f3098200840f4cff71c1a3f5207ac49d0936033c230846b069e0ed41a980090026521c6f9857f10fa0c0c0f485ee819f19dc4d8849b093a121c206800926a6033c4ce80a7213a03d444d874325cd226e87d80a7071a0d4c87b81c108e223344e78d4911b24f8207ac49b093a0d4c4d885f901ea397c021889a933b033c00492cf0cee26c41c6840d133a1d0c4cf499d819e00249a98677136210342f7837706fa0e3400e908b297e35041818e68819f00249a9867713620e3424d849d06a610344f8899d014e1bec27f91ff00fe02940218e5f27c2033c72e49f18e861c8a4cec0090cee0df427f85ee8cef19dc8d080090e9e19dc3918389081a4b3c4cf46778012105c9a994870cee029c70a819b06da43dc23891ff21a200844c946778e9e0024a4392cf093612742438389081a105c33b8335133a0db44ef84db0a1a393c82749df8712065c1cd89df0efa1e324efd3d71276288a4cec009081a26743a792cf0712277c23846778cee267622e85ee8cef0d3ca4385f30e9e46041c4847113e20db44ce850d27ae2a2433b808306060e6c0ce49f18e9e4b3c1c489df86f613fc4cfce4f0039260e49e8646849f093c57f41178d22045c54b429f93062dcc14f8aba930746bc55c48459c0a3ea23c0c7f50f0120761f483df1e710f9e7478e8907ce393205cc0b91eae15ac7eb47ff9f4e3d82302cf611a8e3f5a237cfdb1a8e3d92202cc5918bd0b5612e925a806f358434389de8013002437987fe80131ffc16a8741006e0d1c1a1833d00120c7424d84910d3218142028ce5025a0a4c12682430dc224d40d981bd136e0154165846e880b127c24d85c327e21014149824d048624d497d85e5023a30348e58a86880b15ec20246058dee1ffa202cd61093e004c2ee93a1045616d473742d58ffe1bdc16a84a1006e0d04302831d143d0b5601b80090c0a1ffc37b82d50816122c29c840519ca208c096829306e606cc126834d0486397c68344058fa61b8462c8c5f0b860c743d78afb06e6029c65842d58ffe00dc37086ed0c0a129416a8293049a090c40e8823025a0dcc0d981bd069a397c3428153080a341a40ec03705aa0a4c30287ff0dee0c749f88ea1049a0cd44a444758f5e11d216ac0370012523c672828d0af6181425287ff0dc21bb437b85c30fa64e845cd82d5126a1b1423d83730f5e2caa302c497093a21141a6838d0ffe00dc00486ed0dee0c744c18e5f27c20a4c1848265126a1bac3028401103a07a46584983890e0024422834d0ffe1bdc2bd8ce520f611c400886ed0fa64e842ee8b9b088a16d48ac8ae906e9211601b80090ffe1b841b980a70e8e1bdc24b83350712121c4c18293045a32c43e9841f080221124c1c4870ffe00dc0048335071215ec44948f59f0e3872449cd610fa64e84422c6871269207623884870842127440e42d5802621b41c78da30b6e0b523ffc0090bbd064642289f0822f08444c14009806e002408b86990c2e0644149824d048624d232cd09d025d064630b948f1269045e84c8e0f00121a6434f8491002600dc24d8749081a127c1a38343067a09dc18e8617022e15ec149824d0cb2090c0cf8191014e42740979133133e3dcc46d87fe832315ec149824d04860c740c8819f133e32c208bce0f06863c2c1bb40098c2e00dc08b840d0bae224c0048293223a41ec007889d907632c2004c893006e045c20b8009063a093412188f5113a0d0450fc17311ab4fc4750489d849a090c2eb85d500262272449c6f7022d099e78388d4801300dc08b840d143e0a4c30b8ad313620dcc05386f700121184449400985261d0c30b8ad3001234841338261151d287e08b840d0bae41ec007883b223a275637b8cb093532d545a38b5b244a2d4244ec4a50d0224d23ffc021024d045e30c8116824f049c7ea422f9d4a39da08bc037081a045c84c8cc90c2e08bc3ff817319ca1294149824d0486494c411834d0d0a397c4ea81bd1a0d1ffe1178617199200dc20681172132383c18e927b0ffe0a4c1268243113a0cec24986590d0e067c4cf8cb1014e42740cd82f717fe264a4cfc4cb1922235e7b98de2913b0a4c1268243063a12941a682db0d0a067c64893f117ca2e123ffd099045e185c66481171c1e00dc2bd828d0bc20ea483d85b300221b1419d8c548d8b3a0c1a68ae914811966a2a85b5264a0f5a23acb0914f108be6648037081a045c24e8487045e11842358ce505260934121834d27c20c240f48cb10cb20dda0f4c0a7008207a2117c617213209dc18e927b069a0e3411782931cbe0c240cf817b1e6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c5fb412b8a0e03445ab8b630256516425783b086d33b640fb89bb1bce085c131853106d20ddc264833d0d321a84283836307ea12c486790cd0b3a0daa264c5310046106c1a68535094a1a141b1801c86d33b644dd8de70a0219da1b1c5b9299907de20c831d083607dc95b837506fa1ae449889c9083621a42848363035a4bec1b485cf1d890d8e6ee801c83ef103c20c828d0046106c0fb90b30bbe1bb43e98d610af60ea49d086c5044607ca0fbc41904ee0c7426483350bde008c265851106de07dc4a98ac517ae257c5d941f78a12008c25280d108e607dc095c9631cb604ac0168dc106c627b2264c41900461294146834d14820b6c2f781f7895e007202bd1650b41008e01181f700ae071c4e541f780ae008c264808b013e19cc02b81f703f60e2401185bf0e2919ce12580688b7f022c98780688993272c02b41bf836606fa10ecbd90b962f72080c5cf2865039e146911e80af128c0118057038e132402bc419043a04040738023093a106c0bb9217013e027445c81cd0fae08dc2ac823300ae312c2ee94dd056904060b981008993103c011821d039607ca080c10101be008c0b68e5c82031a2c249840f0832039c20d80231db226ec2648de7018208748598101066e1f6431d8e6b0f6d04060118ed91376106c85984c91bce19cc06080bd063a12742df81011cd60c246cf801c8d17008c0738de72402091c2a28145a99a0072073c0e700460a4414c8817008a047c35d868b028a326a35dc023023e048c4ee868b94162332073c419081e124c0b681730756039a339ced906ae26ea073c02301ce0cec1a085bf013e4a8c4d745bf8046127410e841b1bce3b644dd84c90b7e0ddc28386c30ce626dc31d46738d8602f4011849d13ae110436594cd27ae15341c5463b817a0ab4164854d0aaa1a1c6c945bf86e214041c143e799860f9a264c6ef1ca512fe8a7869286c7250c1f6903f089e410a168ce911a463a3214fc645163907ce07185ef03e31b7c65841958802021c25f81f280af08d4119827911fd00de59a87f3164d008e25180370046447c02b8195006e008c24e8c4b04ae0e7c8af85111c8a19845494195893a008c02b80371896087425082571c8a50441bf899482031a2c72a4057806e008c88f84a1004605b40808389135e08743138337083600dc06f8173093a4a44249840f00ae244c1688f4d0ce5015e0bc8389011639ac0ca81f10a121e4c25981970e8e3dcc3c7805683e30e240f8829e832b2cd459c8aad18a61cdc0ca429fa7e216449cc4101804605b40b9808b00d226bc10e84930942037c24e8101053e1422080c31d0202164475093990abe0a7e0cb837483e313845594101863a235205cc04113c100de10e8037052e093412180230532010c06f89d103da02e48a38e090d7502e601180370532010c10e8297049a090c4e8816b01be010c054807d043a44742a38aba806f008c0b6833b068200dc021911d0a8e087406f80ff13a207c498b83ae806f12840b6821d00460a4c126824306820cec0b9831d04ee022c24981010c76274401583630182127420d803702f20dd414f81970abd00de24e821d0836034405c80370fa625a47b98ea0817302e473888e328464d141ba81970b9e14242af8ff68203124c149821d081e05b4011824d04860d0419d8173063a09dc24e841b01be4a4413a93cb0a9a153c2ca88cb1ac2388c873896900ee1fb40d689610f5d01de5728f7300ed008e25184a1092616fc0808263043a038c5ed8c4b02ee030476c849d00461edc11b9383011215342a2855509922502011c263043a05dc07180c3017a3b6424e841b0fa620ec89a80230a1232c23dbcfa915dd16fe10e80e30182227408080bd0f6e030c91f88450b7d2276080821d01c63b6424e889d2402091412380110a8a151c2499133299a008c4a0c509110d2276080821d01c6030c05e841b0b7e3ea4859889c8b7f123c10e83370fb239ac577448f863a319a080c21d01c603044e5810127060b242a685450aaa16fc4da833b12aa123c29b8940936b087413193ae92ab0874071810101824e0c2a28555017a1edc04482a901863b6424e833b121e0a4c83d801109260b9c899850913650406250810091df255467745e9a8b22d8a080c493043a038c06080bf017a098c76c89cb020205dc14c8297008a46ac47785430a4626d41d74101893a08740718ed9139605cc19d83410bd204024bbc2e905d61a460088ece8bd3030c05e841b06fa0dd41d784410d2217a44d94691818602f428486ef07ea53344bb8d9e82030d0419d831d043a038c06080bf1db2272c24e841b008e0a4c4f882750aae16544658d611f520df41ba81ad12c204043d744ab8bda12aa14fc69123a60a7a547c57d151d2b4e04383d695a3093412194112286148a55eced50df112fe25f83d89197150c4654abba822450c07f83ae95730c8c5b74a9797021fcc5b8436981362b443f98adc80af44544aa86630db6150c02b8940810b02141b489851d2d2a3e37489ee8e2b073472e87ed0e2a1c6c37c4a4f9e9a067a524d05f149240e42b69036949315942b3903a948f387472b45e98af617a2518c8e718cd14d629a8e5294471c8c0374a1fa936539a25bc4b71941282e1198b3c93e33b6459e823704720eba4cecddf1109233614982351679226e2b990fe87df) (ReplayFast.packedGroup 6 0xd86014804905f3008c0e9c49b0259040e17c8a8b04162f0a03bce8b03a500a62558049083600a46b08ce500ee088c19a836080ef008c1a680490052339420d85df0dc21bb472f8077052500a62558049004600a40968103008a41ec6f38545299a008c8f98886820701240118029025a06cc8f984ab042e40346f38103147a15341d3d4cd110d040e2bf8293049a08d40248023005204b410b81b30956098c6448419201a208c20d834d20c60c24132810306e20aa47d4841b074d040e1bb8e5308761af2014c4ab00923b641318103046600a40248103008a41ec2a2828d0956098c0118c111a5a12c415690cb2992357c1a644b1804601240818d2d008a41ec2a284ab04c63b641d78223033a533499e8886820712ac1318ed900920a4c11a81030053147c0148de682070a4c25580490046304408184b1279e130472f83090112258444344c180460d3448790c88963012425582930206008c4648ed909620cd418083ae89630a4c1318ed900460d34111839d21963ba464489110961040e149824d0956098c76c837d04460cd4081819c897b3b1c1f68fda805302f401444b1833e0c2447c42e3a01a0b8a255c049091f008c4f1422f8f9e0fa47e841d3845e3e1c47a81d288eb4fc4082443b939a16740cf43698b9e30721b2d3f11d1607fa1b0d0cb05c50be61068213150901de184840f12dd0126024807704ee106c74590b301a24fc40ff42e39dfa0a4a112cb5d16a614ac5b14197a6ce054c042819c83273cdc0bd40ff8046106c553407780ee0cd411192ab00920a4c12680ff01c6040e4878fa90046106417140ff81be01dc07f841900923a2c1ce8223255609dc01180d103fe111c9f88f73094a073425e92911dd103fe03b833504464aac024829304ee097c1308419073a037c111824d046a008c11289e927a2040c4678cdb01fe099c8df89af03260dbc2aa8e1502aa22b4011890d09b60ad40cb42259d1615fc06f802301a207fc22393f11ee612940e684bd08f6142421d886c83ff18141178f7f1a8e156c7e7419788e211d20c9c023039a1f144a34077883201da0bac7190c8647ba03bc40f0326038406f8049052608d413b831d004615fc0ba833d0d321a84248849b00ee097c13081970336073472e8c9b130e239420a87af06d1065e011837506fa095c4c381550a12065c4d74077804607fc04f809d036e073472e88af00aa26dc0aa80fd29ca01dc3d781ac83ff0dd4948837d0d7223e20bac0490526093413b831d0046106c068834d20c60bcc9f08e5f1cba274449c820500560e9c5348175284639c447185cf124d064e13180490526093418e802303260b5c831830106c20d94060900d1bce1fb40ff822506ea50e46cc84cb09622ea417c87cb0f8e20e43ed852907262dca1b2c19300920a4c18083610046418c76c8365044a1d2c4db4365832601241498adb1b32123a0c9ced900920a4c0c984ab0182379c1ba83af06ca0b1c49844ab83260cf476c8049052612ac11280e3121e0ebc29889ba8957093420d840f074e3ea44e68f4d12610e9e5a98b4716be2d742558b548327012420c8023069a0c7413e817b1e6e064c22382f30981064e5fe88e91d4204ae22d8d0281532b240878a8a809304ac98780a9032604ac88e85470a8a158c021828d046609dc01180df01c214342238471082a143c19a80ff0a6a066c04e92b51936388c02480d1081e439c6c684330b7e23d47d6802f1fae3ecc7ed8fd11f9e01842c382310c420e9c9b24535a522502c4e8450f86fa1fb41bb809d02a21ef422280ff0f1a275c0d780888a1b04ac07080a9032644742a38545008608cc28692ab0832038406f8023094a103c95190e7135e07dc0a8847f163e027426d83b88a1b038406f831d06fa1fb40cd809d02a21ef44b480ff0f5e10641b4c41b035a30cc21940a9832604ac88e85470086073499c837b04460cd401180df01fe4a4412b89d10152055403e89d70a1e12142864193825644742a3854500860a3411981931f3221a4a648e2306d214d423845bf948e3c4229ac0df01c210542df853506e60e741b789ab137211f403745bf89121a84511453580460d3429a81ed178d14d64d783030f7a02741d7436982560a340c9911d0a8e15142b180430832038406f88691f3209dc18e80d10a6a0dcc1ce89ab196e1ebc2af8fd506d239ea29ac0e101be106c95189af03ee1ebc09981ad25f6436c2e7880283ef11f44b441938256073437786e30256010c054807d051a4734951911d0a8e008c20d89af03260cd449d847f2692067a0c9c375075e0c0c0c9412b82563b6420d81f70af642cc83d84c988e200449d085df0fa6177456689350b6a11ec53241f7825607dc4ae86771bcd12c653b91af14f50e2e2b685651ff907de146812b03ee088c9558335073a12c407180bd1db2098c64490cb090e125c1c58471219a13241bd863b13ad13261ea88868717088c644839d066a4aac14680230a1a1df41bd863b096a53342a689df071512c611180e31db2098c6448723017a0f5400e41f786fa04ac0fb85ee86d33874026804b1f2d07de24d86ef09fa103c7028023069a3b641d78305133d04ae76c841b03ee26ec8598ed903ee26ec1318217191240340cd827708360da41b9836d131a0cd41ce87ad0046106c29884a508e604ac21985cf0763)) (q (ReplayFast.packedGroup 6 0x40450643e3841633640bd42ab8832125c245849f008e0dcc281801b028614e41c780b71a9603b4443808b09420aac5e2817b0e6a2a141048373092e050c0368bbb0bd6137a161c49f253a44a460b42aba40a1ce40bd40b78036050c29c87450a062ca437c85911c4a07bc05b4251828614e428180ca831315342a2924311d5032e4ba845280a33cc440e8f2d07c63ca2023c047049a090c2508745092e0dc424f848b0832006c1b980cb00a2490c4f782ab0afa312c14c8db9235a29aa028c24d048614e428183710036050c3a2819b0df201443599373165209440c48e9705de014c4e24189a7e2363460b815d150d032e1b9804709421d1424b850306e2127c00d814303360d4c56d834d04ee0a341848f7108ea093412186dd2486032a023c49f092e128400d8503008e1c847cc8373151e0a4c9868188808f128429c8745092e140c1b8849f0832006c0a1837303120d341a9838d052623bc43486f900a24dcc5dc838d0336266c2f78047060608be219822f1325062614b8db9020b3f2c7e383e91f7d019612e8d06808f0c6c16784c700321c4a00dc50300364c3c1618cb08037105c37986e106e2102c0a185030336106424b848b00121f4c62c87af003642741778e8b1896041200dc5030916105c3e98d610832004c004849f0942050c03283730a72073c02381ef03121e642e08413126a1a1c00d84739b7212e2209c71d11a6104a229c9eb039d104e89484b8882346fc1facb57030b28ec5c98bd517b206145d942c3828614e428185b520ce073c20590e68287050c24b83f50b6a0b0c011841317d90b0e1b9814307ea16d424b85390a06104436f8c7f07ae003c67286f30c9a0b0c1c692df127a239c6b5441187ea10443e98143080610441fa85030052114c1218db51ad236246ca891f058635aa229c14307ea16d483384970a7224840ce81f71a96208c1ec444b83ee06721fac503079f071c2f743cb889618dc61c43c993960122161c7450e364c0c00486f8828712842818419092e1964658410d920a1be2077d2750592067a076d0fb1942073a036cb570a72140c20b840b0832122c24f8b5f16aa0dc45ac817b0bd62d44337873500da2d6c6a5818d00a2389405bd09d039d01b626a942480a314040c686b722b21d1429c86f9039e102c63f402194ea083439b85250d1224bc49584730cde04f40108b5f00a24b9464a923b281a37e490892c51062161c2b384530c3e01342cd802f01da201440f806d0ed61dfc42f8061214e3dac27580b70c4622cc3fd87f70016204c0be88b1079e47ea05bc4210a2a24ac2f5926725b60f045a883f516b60f2c1e4810c80db03b401785870eae20342f3883f0c4622c41e480b707f901460108b5f0d123a6440c8a7506522d3c9268b470bda0e1c18e813d0cde11cc10687370a4a14549728c95247620c441b842121e621042f1885700a228b48af8b6325b622945a88b5b06da0fd455b83c11176103c5aa40518c4a17b41c3820d25ba02cca51910d01b6107416185a91bb61594036805b01de0142010c7370d12008418e8e9902862062010c41b145a29d439b91971bf22d4c02e8aef0e6e29d4344841b145a08349d6883510d6050c18e940d0c1618fc0108b568287106c5168a75027a10345aa93ad106220142928473192a108405a89e502862adc9268b47070e47446ed91d9078205fc5ad83f516a110ae27784e9170110a62668de2853b0a74215437b86f627941bb42f78a8e150c57882f687cb4334960926a8787106c01043598302471a17cc3c323c50a960ee927e846704f41198731041a14bc41a881b259a21ac152866f1bf2484444c8429192e016c2b38e2901da5002119c05d06624de208dc62101d6046a0f3c32b072d074e105866f065e3362094c1750fb104862f5835880ef3a143f1877b10164abc06c40298b6a2022012c0290046074c03b80f9004a0b6c248834e80ef008c11180e3083604a443b8373046e08cc50f40258446074c07180bd01863b643428121020e0c7407c81e70eaa00941f2868a804b079c01280770ced079e07c80250446074c07180c3017a432c76c812108360ce436782f900ee0dcc1b681e71be6177c6e941d380461a14083831d0116071c86e812d01f212240e9868b8a4a008c20d863b14da083444c92c50a5e2abc0ec90ec8913122416d834e8d0b106458b467780461064252463b8c761cec5a2463b967e1cd45a0412180464cf2079c46125e501de011802904460e24090887701e6038a014c63b00520e240208ed90446098c6448041004604b476c8c4d0082003c23089b280530e2420d8077256e0f6c0144077883618ec2ef8023025a010486583891db2088c02287470de61b8470c8e6b088e011406880768ce70e2495b86610051051607190cb071232742a681448c7701041b9802308364cf42ef85ee8b7f0ba4175801f13090c569d283150c6215822adca4b1b7114d620d8a1c8a3f067c182871e8a1f00c499842ad846e1e6c15782ad0c3a1aaa286cfb91ce60a247a944db861209ba260cea91c920a2476143698ba60da2258c055122512ae24d93f11c95120e24184a486c339b47ec42e38612293a05fc0bf117d012620d8049005212ac19e802319ca03cc1b08d61042e0b8a079c1c701e512ae1b080490396085c25580290d421a640718363110d) (q (ReplayFast.packedGroup 6 0x25c1ac40699ade1a14034438d98c6094c6c48243050635bc126838d0712015c344834b05261a140048cd28d0b022c98980a71b6607840cd8e6484a7362412182831ade0e341c480d100464be402b4069a91e334a003c2430b1235bc0f082531a2201a401f882f26261e8c66a8cad20fa0bd400341eb88b607aa02bc04b006615a42c4805684a70d64129411381d6044a33bc5791052045229ac535144d19a60218b8e8ccf11740364665805e046a32cc621220d194e09e8c0087cf226c1c04189895e4d3c0c441d9860e270a0d3c1d910661e440d3425b96fa31845a642559d960f9c0ae895a800f0954003825a8c7b14c40e686248c7318c437a8664848315c440a880d0f56217c12085d31ed504660758621023118de7f483df1fad189637a8e9481ff03fc011841b14f907ee2e98c0a81df07ec07740b9a62602e20b7d31302dd079e10581e689631c84258436383f60d8a240c1e5090118569898728819f081c067460b80a624a20cbc41b032d028602080a103764c4c3d94513846a144a300c38d1a0d0bc6178858c8bcf361c7d44581a62616020d8c553036112060fa84808ad71d74917443ba6a6106c00987430df2194c44b427ba5aa53bc13d9487194610ec735911f0ad510ee21d92d5223e09eca43856b8bee091400793d7003910ee10f92d504f633fc0b694870bee4b3c3a791810712106c21d8aef1f52273c05344ab893a2d5a218c1cb0a2109ee13d8cfe884f284455b809514350e3e8888c6885cf008c0248348832f10640cb42c798962bba0cbc56b032e23ec2b5838f116a0b7a0cbc5b70bbe065c173856b058e103ca2b89d485cf48042b594c90e3a177c0cb90cb116a008c7358a9505ce36e41a98d5085cf37fc18e8994832f177c2b580c1071e109c45a8023298e038498787d3017e358412b82df0862179c54a94c91cd61c740ff81971bfe124418e82e70a120dbc2554197894a065c585836f1329179e987838f05be03041638273298e1ae44cc80e1004607fc25286ed0b3d15ae2ef86f701121eec65844278bbe109c1b88b96884f177c2138371298d109e10b900c81d31d043008922809f03a45bf804e8387084490e80d680db4c742578555297e110c0e1841480c30a0c2c4804b00624cac3d1907d04b61e943ad87a90ee215ac97f8061234601b439a84268b83013499792f68b671d0c2ea841b0026175c00485b32356019c30b824d04861bdc370897f1ae516ce20d8009053116a666f84511af915de31781f68a1f0fa4723450388d64f02275caab15690b767af8ec105723fda0c1c6af05ba060a26dcbef083628fa26ccf8b1d5a0fb47c244c99106107a077c08101dd1186011804906a50d961b281ff0dee106c4e582df0af617742da8cb086cb0d9424d84970dee103c8af85c308360f2423086390af63394264910a88c3170c62583c98046106c1da87f30b461f9a1dac0230836118453743658936008c37b81ff07920d3c1c692010dda125c370840f06a60e6c1b790cb01c6386436f8e6b23ae1afa16fc049053107fe0ff808b261e0b7c0248359a62601a216fc49b090e07fc01183b5261e125c37b841b01a20d4c1cd836f01be1f4c4f18e9708e2108416f8e6b06c90b7e011841b01a209340bd83651202166c2868c7b0ec23d8416f8f1a83ff4c3c625930f0532126c0ff836f092e008c58d41ff8936111c0ff802301a2457c14b8db909b107fe243824d0486126c37684470836037c8af81ff0bba224c37583111cba0dd20ffc0d10ac615ec62581fe86a3008c184891306b20d4494890ca89b33c947e08fc91cea0b047df44d582f62d740108b58898f13848094489a7722aa2230cb2f165a23dc592445392761e0a1acc7170e1e08b426d4201827a080426c8359021e1852209c6f108d218f484c8e0f0b6231d41f1c579022a16cc49243cd88b6214a1b5c62f299d0bf62309134858715e49b493a70d3a0bf205cc17101710aae33d8dfe82df33a40e3816f02d2280213dc41b001109464c483a90ea60daa0c4ce11003e1b220a1cffb1cfe26747f04117833e045492188208203107c17083d681db2a1c0bd832f17790366318866728f1035e06c841d022d02de5e18bb1157e2f043ea8bbe80db012c13d850e8037105c00d40658026004400c909d0b81011e793909d05dd006e205850300361d140a185390832125c2458047071e02dc6a580ed110e004c24f84a106e20dcc84e818904a20b0c03288690df218cc359910f0ac215fc0218577223d01961b9841900ca28e415580b5177501960328419092e122c24f80470a06006c0a18539071e02dc6a580ed110e36cc7b48f710c7e022c02884a102020aac10780b501622f348fa87e30fc21dec42b80d700da323454f8871153901b6281801b09421d140a185390832125c245838f016e352c076837305860dc424f801303120944028815d182e0d4c94785e501ba01b2080c0650e8a106424b848b093e011c1b985030036050c29c838f016e352c076863f09420b0c1b88013031209449fc8c1706a64a3c2f2810104160e4c3f0885707c603745288a5914b60f3452a43e3892e050c03640658832125c245849f008e0dcc281801b028614e41c780b71a9603b44438371213a38d431f84a10586266c05681f5018a0aac9fc8c1706a6019418d866914720f8c080ca031412) (ReplayFast.packedGroup 6 0x33821ddc45508b633f21d8c3790bbe029c00d81d722b214049918d851ae201040218c651b1642841d84379882e0de46cb43b19112344a1bcc41b014e146c28b851521ee071c6c28ce108b2103463f8c25184e308421b88da83bf146c28a8417081a2de20ebc7090a2e075c0ef86ff0a2a2e2452b84df186d0d4628d851907750b368f782df04dd09ae18f94971b71079e6a283b116bd078610a8023023e01920d7cad100cd06b609291348353083ca14407d835201f401181af083206b40f0840f06a107863f9807c835f106c5ec41ad8426082c55041a980fa06a457c841908362e0c39e802314f2079c3f1883914862e020d4c07d172606b40d781a9051a0e44011869f269906be14980c1059a065c92d84190afa27046d9907b0c5e379c76c800f035e242c4d941a9835239d413b80d11f923efca52804d1f8106a60d481e1201906a618e826b04ba36cc0d4426b804609aa0f0c31d0046219c13541ad972601f40b081e1035909ae1358a86835b0e44011841b0832103c0248205035a48844ab41ad872206b48cb8c2d06a3217461041e18182008c10b81e10832103c6f38049013a027c3c7825d04be326c4488415039a1b3c4ab88a71f8d07860f0825f04ba085c060839106e2379c0e68175193610541bc84190722008c4ab8428851f25e438f426b86422e9a0d4c0c129920a3c166407d97262ef41118023150e0304073807d0352088c06092b701c61d340ba90e5268e4a8c0fcc0550e4d06a611180c1256e038c3a6911f02ea4394073841b001a027c39382cd0f1e065c1b783511cae3c748788e2e81cf008c0fc804101c501f65de8023150e06a407380c10446008c071807d0ce60d3c13591cd256a0d461b3848884d7088c06080e30ce6106c2ef8023060e09a413586270a264d84562821d17ba442427986bd17ad01f611180c101c6008c4bd914700fa1c44a64824d06a24934940826b223e144c625848886a30e7c4a440e781ce18fc0118373271e106c9b0836f0e8e457c060822301c601240ba878f06a2067c2f28ac5284e056e20c8bd681cf008c1b9938f08364d841b7915f0182088c071878f01ce163c20c815a8b1f01243b0848882b7490c37989751ce2423c0ad85e527b62f5a0d4c0c10446038c20781a90d8e457c1b783730f1e163c78f9243180a1bcc87380508b1f03040718257017e008c31f8049069e163c1798f0d1e22188443141a988362f642ef81a916ad1fde2e68f668fcf188c0268c40847f39d47aa8fcd006215d469e823f1f8a1e9c86688511b851f5e99d80311ba91f563c192748f97046c28647c79e3e1a3478d418994762f645de94a91795001e003818880db001c03642e7800e0b9a0ecc00703b119de00386768ccf001c3334577800e15da0fcc00703f1114e003845285bf001c16f4461800e11823c1c0070f05045e00381168827001c2094101800e0402024c0070091147e003851e86bf001c1af42e3800e0b8a0dfc007037d0216003808483ef001c0fb47c5800e261a3ddc00719391ede00389a48ea3001c3a84725800e1c922cfc0070b3d06d600381b485e3001c17846e5800e1b923d9c00711b9089e00382268903001c24047ad800e38622c6c0070b191ea60038e968f4b001c73445bd800e16f22edc0070bb51e7e00389688f37001c72e4793800e209a2dcc0070b711dfe0038e4e8cfb001c33e477d800e24d2084c00702111dc600389608ed7001c4e84513800e144a3aec007135d1d2e00389208e53001c4994727800e264234ec0070d391c8600389c28e3f001c47e4055800e015238dc007123901be003806e822b001c08a4713800e1c4a375c0070dd51936003864c8c97001c3254647800e191a2a0c0070a8118d600386348c67001c3194627800e189a2a4c0070a91148e00385228e2b001c6444591800e164220ac00708291b2e003888a85c3001c17046c9800e4292115c0070455067e003819e833b001c0ce46c5800e25b2225c00708951afe6258eb28d7b14c47fb46bb95ea46bc57f4077841e17ac05a80770cb91ace43691ee8d5f39fc0ae8f1c83fb1c5c0fe43e3800e0f8c0ea468b800e24c2342c007042a23c232fc49f02f516a6116829689a3001c2dd88dc877f1e7c3fc83be8587001c161438d892611021c4c34b04f60d3a1b3ce6b04ee0e241b3911f1d850d9e1c4836704ee39ac891920107da3fea1c4c36704ee39ac1418389223e3ab21c4c36704ee39ac891828307da48047c5436b8c5e25c21b3c36b06ce39fa1b5ce6b04ee48021b3ce7d1cd60dac021836707da39da1b5c277048a39aa1acc17301e50bde318865f05eb20a49694281851a0bdc0554253800e281a121cea714662ada0f5cc130b96303a0f0c00700920a5a0d4c5cf1e3901a62fc914080c3085410c83488097001c37884d0800f090c6b78d8900d235ac140804b03c2329c0038d692626337c0f58db31b29012e02580611b2a4c2c02580611b2a35bc1f58d8308d206a41b585a8835301846ca8de91ad201a46b58d6f07d6360c234824305ea1c9a030cd6f007201a46b58d890ad2090c48f886f1ad2213498c8e3d0fde16a41d9404b9ade00e40458d89048601a46b582811a2224f499587a50eb601a46b58d6f1b1215a41218c6310de012c646806080d3090c6c485890712318c0258253071a01a468881a9127a)))) (q (q (ReplayFast.packedGroup 6 0x35fc21780e521b9000e0018d7f1ae20364038803908be18bc01f86630d3e372c0eb8c8b0ff600cc3b980f7190a06840ab8d0100824bca07bc03f04ee43f414240d980e200e422f862f0ad2161c98f8757108e198c06c86890d3e16841428d1925fe31aa078c0391b6600fa06cc03f0072198c87e868904ee1682038c03908be01c401c8579007e38ec31b83e900da38ca038c0390afa15e42a2845f0c5e00fc98f87570fd2036469f8d3101e2386c03f90db21ce01c425d840308ae112c68280e10376481a078c03f00720f7431e8e3681b300e401f83df07d201c431e8e1680e34c7c3fd87ab007215f42bc845f007e01b469a933b00e1012e00984128007000c01c80d919d611b402540d981e251bc40787f500060362078c003007e00e4223804b19d6113431e8de48097000c210803f0482012c078880f0fea03661a88c708097041c01c85170a3214546ce906901ee4b2416d804b2582128461a404b807e04bc67540038006112422884470842144c670803f0072146c28b8519008209046d4823920d203dc96480d905b64b040638c228007000c3f4875703ad000e28b851909f610bc21680030a7a0eca01fc04b0a6232a46b883eb021233f40ef8d711c6600fc70041df9ae200e422381df08ae1144710862f1c0238cc233931f0af21fec3b98c8710ea34746e341df821235c465483eb19f9012e0ef804b0c4a00e20efc04b1952077c20d840d0a36145456b80951499077e01c83bb0052119a025c1df08ce00e437984f50095077e025803903be1bc427a41df809604246b88ca90072145c28c8515081a077c61a83ed050e341420083790a0a1b6c3738c2b033e11eca4043798a2a145c28c8c35090e141a0efc04b081a0a1c28084ff009610342658515095e2e2c0848d71007218fc38487050dfe14546828e0b290200fc616860d1861012e0848d711952146c28b8515184e012c1f681df095e13fc2808c2106f252046824379995215cc01c41df8a36145428b8c27031a042465489bb06f1012e28b85150a36309c6b88ca900720f841f683bb1c3613fc0ef804a821335c4654803902120ec423283e107da0eec70d86f1086113d620685de877735c465483e107d6385a1d8c109082e0a1e6b88ca900720f841f683eb1c360ec470b4109850e119c01c846d00720eec01c82870212103401441098b6a15e462f81090bb10a1e65482870072353427a8d710a7e32a22b9c5b503be4fba29fc3ed1c1638ac6d7851381e213ee40787f503ad13d665480390a2e146428a906908ca13d46a68e41001e530c27d84010816103c16d8c3514a602545708501022a198227dc3d70a8a18e227acca9050e119e6b88ca907da0fac71b446588da00e221ad2c90b3251e41b884ce81b303642cc43bb88ce18bc46243b18de2177a1bcc1df083d0a8627d818d0436073a143c0390af216d40ef85dc83af4c7c1a88c8a81e318a4078843481e714c431786f11b9e31d46488617022900fe1438d5a807300e46cb803f01e6075c1508cb51bca116495e8cea8543075c079803f0072365c22a83bb257a331a0ebc0f3007e0ec415092bd007e0ec46328d9706f2075c67e83e91a090ec6079803f0072075c6cb85170a2a32d46f78de50d9a0ec4415947509e90ec63ab8c6506a2375a079cc650762008c01f803903ae119465a8def1bca33ac02085130a7e03cc6f0453f9b2e1b3428b851528e6204441684f50336265a079c02301e5144e01f83b108ca00e465a8ceb01be038422380e688cb008c01c8d9708ca144c22a844f0776331c7108041038e4f1a289c0331b2e0fa47008351216a0e02232c1d71b210ec6632803f1ae2365c1bcc37907620fa470043b183ae382a1bcc351216a0f32150c03903ae33441f48cc680e3321c1f48c8e807f35c401f8071048301040e4846b054101c601f8d97048246e42328d97048246e429883b100e2199c67c407188b60f3403883790fd10ec66cb824103ae144c22d83b086f31d5c1bc45139a0a0f7c67a43b183ae365c1d886371c75119629881d71b2e33c46fe8e0b08b601c41ef8df6848300cc01e8c56807f00e465a803f193200e401e8d9708b632ec1d88ccc80e3145c28a845d095e30aa01fc03903ae33440388c9f007e3304298824107be32fa120c465095e366a01fc03f0072075c6688d97089e0902038c0391b2e14fc232807084830904a39407181f234ca01ccd710a26365c2b9803903ae14641f68e0b191e0ec4038845b08aa373468288c71c6d144e0eb83ed1c750de698f8e2683af365c1bc851303ae14fc01c83e103be46e470985b50bba389c2bd8d2f1bfa320498f82890eae169a29fccc1237200cc62841d786f232a46cb85130ae6146c28b85150a7e16d40ef87d307d6075c20c840f299a309c612891b086e2de4257809b1842112c56b81bd0775075e3e985190012163c20581d7095e38cc7008c8700e2371a2c7c41f0dbe125c24585390f3d077e28d85150836077c2068417012e293229fc51307c235e2289cd970a36146428a8deb1bae31c42b380711b6e00240248419081e480459982891a3d10a62b9838122c21fac29f884887630e04143d0b5263d0a161428c5d051634ea142c287050a322a1bcc37918fe103c1d843799ae20ec46cb83790bbe008c28d85170a2a106420781ff184e30848ac845b2786) (ReplayFast.packedGroup 6 0x4a04073802b0f96060a01dd11f048a091c00780110a8a151c15782ef225652d469189f906a6184c10a88c313b6073a002c005007648041228247001e1514030850107b20072030c03b048a00441b882470a8e0bbc0078545055e150c0069201000a018406c801b1a1621a47cc861b0636240c364403b800a01841b880d906e6068408d81a31a1600ec0dd871d17f6002418c41bba64e005c370877d1332532c48984728077068c0028e4300760184179810711d2060c5fe41a380760dcc00d84cb1c59046e0d0806106e2036400d8215028e1f5432387830b3a046c993925b0c36107a0d0c03b000a01840838fa90dee343462282f31c86060e1b8837300361b1c0cd8b0f162e2c3494387db0fa206840c1865908b238b201dc00500c20bcc083837103360d9c01d8bfb1f52311468686f71c86338c22c865918960c04286403b80c20d9c01d83091895046e1b88783058a4c9c3d286f880770dc40838061000a0d9c01d86c703361dc43be827d05ba23a45fe84591c861f2a01dc30f0c66067c2f3801f24710016030810706e203641b9801b0382447c0e681b70236001401d80550e3a1c647c48dc9189500ee00d837301b20dc408380610382073408d81b7002600ec37094c70f6e240c3d6403b81b207341b9837127e2001404586f90c361adc321803b0822062201dd11f093612741a98c4a800b041c030911f00360dcc1b881cd01160bcc363819b161e2c5c58682130e7e4a1c3ed87d10342060c9f8800501d600ec7af89f71ff1001678f8ef91e3622ac42f88650f861eac002882e807703ac01d8ffd09ae3d9201dc0eb0c420b6432c87c30076217c81991ec83073ef47868f531f6e15d422c88e103461e9c0c1875e83430dc458682d721a243546a58b1482370d9c08d88690df2186c3528643059e2c3c5868b1906b62c1208dc3670116004c2e18b0f162e2874586811b042624fc3db8b0524362c62030c0d906e6006c0d087190376170c030808b038206dc0fc8367023717945878b17143a4a1c3f187e10ef6215c95d8d17162217dc58c40618376480437b81a10e32041c1b883730d8e066c0eb80610e4e2fec7218019188a1ffc68682e90ace116408d829a80c3041c1b8837300361b1c1b38061039e063494181f280c30854030831f047e3f3422c8f0e83af342c0cd8f191ebe3fe476082ff05663fbc7d290d10b3a2fec10a80610ab63f1a0ddc1a10e320dcc00d8869099607140dc81f903ad0686083837101b2004c1b9801b034206ec0ec86e30d6e1ad40ef836701de0b3c0f9cb0f162e2c3458a91eb160903be38b89cd01de0b4a0efc10706e20dcc48b81df1f52032c10a8061063e237a0efc37101b2006c0e081b712ea240c39041d9803603641b8810706e6004c0d081bb0df2067c26581c50372075c2ca805504e5075e1b38e2c8377170c370877d03760d9c49f8b17143a2c64586829d160906ee634859504e63b8c4d041a18c3648043be85d50bae19d41bf834b18962652083c37300362d4c5ae92870fc620e40834141803604be0f18b5c820f006c5ae8a4316a503e671884a30e1503de18e837f28223122073c1470d0903967688e3f2731036606c80df0f360dcc07280e70cae008c07b834d01b2027404f841b0f7a0c2c37486dd0aa615646958ef7033d03de06c80e501ce195c6d9802306e6006c6258b1b01e336cc14c40e781ce039407880d901be027404f821706e621a40e38371036e1e6c07c80f7129a447488f91ef0a86242414b40f990d20b9c230814b13321d0435b822681ef036406f80e701e21e6c7cc809d013e008c1b9801b01ee153c2a3855d0f8a1ef48948c4b0532265207bc0e701e20dc406c81c71f32039422380df013a027c10b802306e61b1c0cd87a911a60b7c18f8fcd1f623d5478785750076046a073c0e501b21bcc0ff40e581e2036406f808b042e0dcc073837101ca1bcc07b40e586e6039406c80df01e2085c0738371011603de20d93f116ae01f45ec8bbd05762eca072c0d900460dcc6d980e5046e152c2ae8663075603dc18f8349235a24b207bc239046a1a7c4b240e581b2037c04e809f01ca03ce3de879a81cb0364078837301e606dc327865501b2037c10b80f10046027c6d9809d06e61d740a886dd0f3e352c0728023081e0f5414c831f188d03ce0119243069a44a49848c1681e3073406c40e586921a74149886d0aad036606c81cb1bce085c06181f281b3036476c89ba81b314046f38ed9297e50dc00e407186860a62036c73b0eda3c82020c00302820e1441a883110361d8c9c283c68073106c00980390082193c36c8676808300e42bc87490d2a1bac2f0403f83b20154389403988361bec3a480090d46241433d930f05321c9c03340038006375c0018e0701ca00fc078803919e2010412081731c020d6403884491bf900e607880031c0e039401c80d91bfa117c0368e011a1e1bcc1f48e0a80db000c01c845f0c5e03c434f803f18ea01b2078c0031c0e039401f803901e23804234824119e203646fe80f300db01b407b40f1800636f470380e501e2349407c8cf108ae160a07cc039020e117c07c8e03007d041e0018e0701ca03c40838d248213008c0b581710b01041e6bf8449111103de6fb83df1c1503960018c7681b31144a38888480e315a401983b30fd2203401f85170a32)) (q (ReplayFast.packedGroup 6 0x6dc2a18060821b3efc7e68f0f19ae3ec2062c03b012600ac00286ed0dc248f400685a904ea0a5a049c371007e4fc4049857b007600ac06c801306e64c3c91e81851a16003400886ed021a223c08d82ef0aaa33dc4ec80ed0189046e9f8949701da12e2086d0d121560c5c189867f0b6a0432062c02b0971024e01f802b01b20dcc7cc80ef06e24fc4049911d0086151c0628fbf1f8e4c8c1ee8fc2818b010c06290ab241a0c5c46980ed029601fc238810da2b21112062d0d105de223c0a5913701d9024e9f881851a16469c0768eeb062d01862918296807f0f3c672803e807700ac01d80610126060c0c2409381260014015811b261e0a62049c37100c200ec015800501b2004c0b4886901260314167409380760dc403082151de645640c180cb0aaa024c24e81e10885024e015806100760dc40b480ef1de6060c0498373111e1ebc08641838366047c091861d0e9505a60158005028200ec0b491bf00c200ac002827701b20dcc0cd81850116060c9f890d1111e06220c2c2152286073a0c1d30f1d1611d2062d08f04be07d4062829482d3018410a803b005600142db94c713d6073c0a0cce5053104365838c468127018410a803b005600140a3924b189e1e0c7cc8371264d018603080d9003601a2030c03b00c2024c015806106e2001444f80d90026006c2d9893f04c219f425240ef8e82043200ac57b002900fe0158299000900ee37b948b00c100ae015816900c100ae01f8371028203bc01d802b000a0dcc00d818306760614280850509260e0a0c2c2151a16191c7d48a30830700ec1b980d902d200fc1b8814101de006c0c98fa91b1e4eec77782a882d30dc40a0803b0056001406c8373003605a42d986f70bae17540c186170ef9060e00986830d020d349c5838282d30dc40a080ef13a621a42fb85f9099614049dd8fa9135105061b88183030a05a4077800501b2006c20f80cd0281060e077802b039a00fc00282770336060a0c2c03f039a03bc01d802b000a0dcc0cd879b02da09dc1a68303030709f423a4169807e046e3a1816881df03bc3a1811b261e05a6963861a823703bc3a1803f0c3621a42fb850120b20072083c1a9181903be0158005007e292400d80d9051a107c1b980ef020e00ec1b885ef0a021bbc37181b9003a1004a5f851f0c9613e2083c0d90d8e066c0219323223a42741b891590a8e110c1778f731b1a0734083850f132503be002828d005603641b9850508e226c47cc886906e2434418d81f51a163964204403b807e0dc4077948b007503be0778371000a046c0a0cadb0525046e0778a49000a00ac18e827706e6006c0cd84750866132c12c85cf10fa10340e6884481df0dc4002833d00561b1c0cd80ef12ee4fc452489931b1a10cc1f481079e223f6c3328fb281df141428080ef0922039a077c505099600ac18e83730036235a073c43f0d2210f2040c08100aa0a4a040d34d27c206740418c6e80c30dc401dc0d9003649ca015c03f03960f3a002c06100560dcc07c8373005600ec002402b805600146f9837300c2039c1b881c7037a06cc37686e10efa1b94040819d08fe1d2c077932729960c4422940ef937e423c3d6855a81030dc4073800500561bb437281c700c237cc1b981f5010226fc135811f01dd0206040932681df07d41b880e7000a00ac37686e50dc206cc0e581bd00c20dcc1358123024a18743d691530c920dfc24a858d0795039e015871d00c200146f9837300360dc40e381bd0366039c0ce80ef028e041c4df8dff1b71041e38e94a1264e2fec15f8823093636e47e48eb71f0639d45148fbe81df1c643888df303f203bc13c899481df1d2c18f40e7800a06cc0de81c70e321c4438e80611be60dcc0fa82c9019226fc18c8dff06fd032617d87ac80c300ac01fc0d9001100ae0028df306e6071c0158371037a072c434803f1f5201840df811f024605a430e898280c30d241a989990e821f5418380ee807f00140158373007e049453f403f80560c741b98b5302822d5a015c02b06e603e41b98005005600ee00d8df30d7d00ae00281cb1f3206cc0de8371038e37cc06c801306e63ea446f8dff1b720dfc0a38895294203243164005820e0dc406c8373000a1c3c38887430e821bb4377803b0056022c0e081b700c2039c042834b06a6225424e803f019a4fc40c4403f81b200ac002874106e60dc4083870f0e221bb4377803b00c2039c04283530382127430981b7007e1eec249854f02360194899411b86e600143a081070e1e1bb41b887110dde00ec03080e7010a0d4c3a180d91a961ebc24e8410810b02148d640e786e60dc408380050e1e1c443a086ed0dde00ec030802b01161d0c06c90d11a961ebc08d80e7235a36e424e818481cf0dcc06c8107000a1c443a187410dda0dc438786ef007600ac045806121a21ebc08d801b063a2b6c1b387af01cd046e16791bf0b0a46b40c4849d1b71018601581b703820dcc1b880050e1e1d04377801b1de64bf44ba8d590a9a155403090d105d61ea43d781f5058a0d9c18c831d01cf11c472a406180c20c74042cdb9241a0dfa030c061058a09cc3cd8307188d01861b3899480570014376810706e60dc438787110e821bbc01d827d01b2004c363819b1a16179c4748bfd1b7e0b74691845911be0d2c1a982f3042a073c4c181ef010a) (q (ReplayFast.packedGroup 6 0x1c5c33d82990af648f41d4801118a902863a4861b23020c7448c815501420a642be907b01720a5a050c907063a246420d80130e92186c2f992cf02aa27940028161062a0bdc14c907b001e4f3c0504161863a05549b5891882ab0c744f2841b002600140aa874902c24b3c9a989071232460430d8039063e17cc0a786510c62512c033803f00320bbc6cc80f882c30c740aa874913ca001418f867b1b4a23cc0ea4155863a27946dc412f8d362c8208dc5b313a64f6421d411797ea21546dd410d9fb21f3c7e840fb888241b486640f186da06c2070c0e1043e43843a38345073e0db40788aff16062c0457986ad11823292078c21f21c21d1c58e839f162e0384077c4e7231d03860118a1c817300349e540398946106c01c80b9111a03bc20689a70922427405392cf01c20cf40aa879a81df106c37d40e9891229b205cc039223e03a420d8f710d3e029c0cd909d0df6103424884a3257a02e42fa85f904e2269c1b390f70f362f3c23a40e988361bec03388a10171038607881d481b31ce40d440b980724b4a050c41b00260ddc0fe8d4880a705ac0b88627002602e4050805310e5032639b805d06620a9494940c5962e03240028b1d09ce0312064cb1716322c142f68aa9284e2bba062cb190e76149c41b8857160a420457740278192031431887990dea1bcc06c80e91b661d7407080df02a60c3407d8303052e09e48da8591004e04cc20c8ebd15620ad2074c6f50de617ba064c6f3010a052a062c63105da4c4470f80c5031e0212062c63105da0044988824b06ba1bcc7d480c50cae18c41769311003e0dbc86687990dea1bcc47380c900460d348d340c58c620bb400893110496007c1b886f507ca387c83487990dd21bcc36e823901d21d746cc8023271e031402840e98c620bb400f86f5219a1e643798085019326cc064931106de021437a800501d22fac29c849d045103a62018886819318c4176801f0dea0f9404282390dea1ba436e8887018b0f649a78545022d021600280a6807f08b41384037857e0584436400580360dcc01f80e901de00dc002930d06e203640428013018a13243d940c5a61a312c75e8db9235a469c93992fc810b312ca4589d327761d9c6dc91ad1d7900de24e80c5000a036401b8371213a38d201bc0c5000a03640098371021a00dc4ba854d0a8a16ec1159242806f043401b80c5042a03bc074803f000a0dcc00d86e90dba06dc064831d01f2128c04240c9823646b4251816d0191043609780c5039a00143158037021a0854072848102ed04be06281b7039a001401b810d042a00fc1b984a309620d2c9b380e503c2389201bc371018a085401f800506e6006c0978189030e128c1a581470dd21b740db80c906120d9c01b40c98192184a0c4c0050c5e03640098ef312ea45642a685450b76490c21e86790455061e07780e9007e0dcc0c38649235a2d5a0c3c10d042a5042097c37306e20314086821501de03a401f8d4b025e061ca088648830f3f140e68b5717aa3f1c8d684a91de63f0a097c0050d3e0dcc062808b042a03bc01f800501b2006c1a581470f3602b40f7812f09621c3c38e861b06ce2884593863b240904be0f788cb0c261eec1658182823704bc5a940c5800a1bd4086811b042a061c35580ef01d203147d480cb09a2490a062c0050dea085408680c4830f07bc37a81ce821b05ac091811f042a00140e38435021a03bc074803f000a0364009837300361ba436e8183036603242f2859d033a3c2418d8fa9018e03e45778b53030e28d41278cbd1695061e83087db21e628b45a38b55288a2d3a086c123038e0dc401f816b023e085407780e906e6006c38787170366067430e87ad0c8e0d9c7d48af915fe2bd407c81e281df1bcc00240e9807e4904002403f800a1bcc01f400380061e7201fc00506e6043401f80e90dba060c07780051b6617ba0c1c6e90dba067a0b4c1c71f5103be14c82930d3a3aba074c0e901dd052e37a85ee82371bd468540e981d2052c2a38169038e046a0b4c10d0382036400980051b6617fc2fd865b11060dcc0b4879b0f3e054c1a6829882d3001406c80130bfe17ec32d840722b242747be411b9a96036400980050c060dc42ff85fb0cb617dc0e6811a8297036400980050c060dc42ff85fb0cb617dc43f862f1a9607340e3811b81ca0fd2074c00501d236cc08d829881d3046c14c811b007e00142be930b0e321c4438e810d01b2004c1b983711a16092c2d48297001a004471a83170d9217f40749129234d046e01f85ef0e32043400283731b66046c2fe89592699046e0e081b7000a36cc06c82930aae0a4c9f086270c01043608d871d000a043407781b70dba1ba46d9821502960a4c0b682fa82970cec2ab8292823703bc0028db3021a124c00286e90a921b740cf833b068e1a1c2ca8292821b03bc078800481df00fc2f740c5a716073c0c38f7d06e6006c0728a96812705cc14c4061842a1e0c156403f8dea001201dc45f248500ae7888f1507be3c72002c03f039600fc37b803f038a07341b880d900760014282850107ea00747b994bf0a8100160158005113e1d0c01f85050a0200ec00d80610c3606e40e285f50126148c03340939e7a0eda030c6f7007f00ac0028299007e00ec015800506e61b1c0cd8093018a03bc1b88977021a44a40c2911d0382) (ReplayFast.packedGroup 6 0x20d441988370f121e442f180d3137a2c4a069c1db03ba034c0af417d950e05f45c9924d0ca650ec41a8833106e1e243c885e302be05fc0ed80d381a606920bfc095083905f613b873b150e1a241c385ed01660d543e0885b10f2443430883f10b5a15942c48bd31bb63dec0be817f054e16843ad87b482ab08640dc8345150e127c0cb8bd902aa0db41b98b9d00ba1cec8b1883310c241d45c3940516d9055610c837325562f6457c8b3b02aa463a0cbc49f068a263459a874d233e0ce40cb41b9931a439406b8a20836713a477641af80a644da0d6d3b1072506860298598832f035c1a44189a2e20f5a0b4c5cd0d5d033e06789ff13e5059e08690e70bdd04be2be8df4825329841968a5c821b0ee4287810c824b082c5528cce801b003400b82691101048e5b38ab916f5047e2f5873b24cd0026035800881f712741c6406b88361a9c20d85df024603ec20d811f120a1f4c2ef86f70e8251a409285b526b2151420782ab083235840cb85c3000a457c12c855f025232c40358ed68253008c14c8c4b076a3f1c3f9812e824b106c2ef80050836177c08f874101f651a437b89050fa6103c202935918b210642af841b1ac2177c07d81b9051e15ec2b182ab0b4a1bdc0cb8124823f106c2ef80fb0dee008c0cb811f22be04a40d08299104a4c3c07681d6823f103c20d85df01f610649008c4b0b861bb48a383c881f7047c111898f0dee03ec071840f03e103ee4c786f7083204a407d80492402008c0ff882517ae2b1458984e919c5049606882cd19c63f5473d83cb11e9047e4c780fb023e048e0ff8ed90495047e0948023025a263c37b86e101f601240cb835306920dd40b3849118da10fc07d841902520c742af87af1bc503ee379841b058503c62f68efe81c30a040068f16818f2b7c66240b1818e00140588b1d09da2c4a058cb1d09ce125c58b40af815e02c425640c7818e2c5c55484ef092e2c4a03bc32f00ed031e2748aa880c33a6c763845b1d71014e029811f024a048c2508023002637cc0b5806102e6001407084a30d561984063836d01e205a4305827902f63b2414f81c711d103c633081bf01f23f32070c06100a605ac6f9811f024608540d9819d0c3a191c0b48173000a071c0e58061024a03840788661037e31cc80d40f1800a0d141bb40e1823e048c029816b042a06cc0ce861d02e600141bb80f1068a467c8c18a2480c305cc029811f024605ac10a81b3033a187400280230396049425080611b0237446e787bb06ce124c0d683cb166e0384764406180a6047c091816b042a06cc0ce861d000a018470787ba80c304940308053023e05ac10a800506f6128c4f281c7039612840c480fb15461c94658418993ae454c266837f1f8d03c60d98053024a08546a780f10f7501860b5811f024616dc030405382e6014a0a0d45909c6325c3808cb280a7050414b8053024a048c10a80230026072c0d9864d00aa21cc0418886814b21d43fe8e2880f3106c053804308360624002907b048a4c3c2a39353290e427484f80a51a3601e40e681c11a9206bc3cd4189a61e06220d7c0471c3e0b9418182968313106c2fb85f90df6269c021932321ee1b540e0909d033636cc95e81af20f6151c117818905d906be2fc85f5035e028462342618836021211fc4b1047d097e19e82aa80a7008c02940578506015a12ccd2b0d65063e39e818e846f117c11b41f783ea07da035c1292789013e035804e84a33ba414c424f874a1702125c6f306c908fe6e487ac84730c742ad41958b72065211bc1f50aed07de0f281f684574edc75b422789ce4f9a10fc7312779069e2728f21034e14a2023d29b008d07f61bb800506e907ee6d68a908253106c09441f9897a3ffa0f9c6231fad00b66ba82a31cce00b475541ed8bf217d42fb8cf327ad078649d819c83bf4fc43698f7283b3176c1ed86f3274e04520ebc4b913f21bdc4df857b0bc216d46a841d5a23e36cc02441c587d239fa0dfc5e916ad06f63c59328837705cc236812d000a343a0dcc5590a9617720d8c12d18f23c3a0d1d38f025a3c3a0d0c12d271e20647874193841e02d437e9204831f1ce43998c3e807f00fc1b3418b9b720aac18f40f3813a03ca0c4c35f0f51061e31393e1127505863508e5282ab53845a184ed166905262ee841f0b6a4232094c0050bbd036e05980db23864742087c0850bbd01b608784e500d9035e1b3849f04ee1d340c3839b01ae0584002814881af124424d80d703de07b40c3869f07360c7413b8917068a1d3409487270d161904651818902aa1f620c4c1ef04ee228c5b493f1096618d2094c1ef03da1c643ea908e81af09dc3a68187073607e43908129031249c424f841f0012035a0c4c49f030e0e6c13b874d03f21b0c1b7836d122e126c266850b19c5061e13b891718950586137838f0e4105563cd929081af09dc483918104de0d9a05cc20f041229da050c005063a27941bb815501420c7414b40a181420c7414c815481430934050831d13ca02e40b0881908364fe40aa92cf13022a0405980050476025c20b840d19ba035c3ba87770bc643cc3dc87e1237a0af494381fa82c3062c05c8155000a186430b841b063a0a5c1328013213252b412840b9863a279489480a1800a028484c80b90142001470740b98142106c009831d0c2e05544f2800507c6))))) (q (q (q (ReplayFast.packedGroup 6 0x8c0548d630fc2215c05e85cf01ba50cc604860f0bca30a45cf859b166646ec1a68fca817b10645ae40a9813e103c0248023235e13a401d8213156e2174531917d15b1027e024800d00021064011800519ba0ac4502407b825a3c3c02bc0a917ad0126000841900922f0a02ac02303ae0032024c00100762b0c5a9841b178a509c2f5840f177500ee002800c804b106420d8bee801b01ac20d802503ce3f2c20d81e7000210640118103004a00ec0068bc917e62fdc54881fb06560c8458e8baf0cf6342402487691731012603580c12496219c02b86ae801b00ec20d81e700020094035841900460124060805507a233ec6738cdd15162fbc33d924b001a219c0b480578c2a038a02ac0010836079c01d804900d610640118bc3178a2a1402a84e7042e40340b481c91fed012600084190046040c20d80d100922f0c5e28b9109ce17b43fb404987a206e201dc0010832008c081841b16be2d4c5ae8a7516c603e429d90650bca17b48dd8b46804b0004035809f004a1a7c207908b083600ec5af831d00021064011804905ce01ec1b3830100ad027e0869339003901ee090820a80af00041bb8d4913ae103c9b9403b80f6106c20c803b17160094344806b01a23b1404d809f00ae0a3484380e1248210ca04fc263000201ac42280c30fd901ee20d841900762e2c01281d500d6106434f80491e0a2c5a01dc03b083600041b4805500f6126c012407b800201ec99c802500d6379c00e85bd299901ee0008419032201ac7fb405580020df201dc31d232d009618e80010832106c01d802506d2465c5c540258002118431f8023069a0d4c18e841908360154012807b031e0e543ee88610da22fba03dc31d00d60004230863f00460d4c1a68055004a316c20c841b182a103c60385eb022e132c0b340258002008c20d852b00f62f140128a8480f7139c000802308362a6460d820d022e1c0c1134055800201ec02a9197183d01ee0008419083630f460c8c09023a2e8c2f291ba80ab0004011841b00f645f402a8c1c80f7465c54d4055800208348be822e8077000420c8224804b139c2d7870720250006012841b00d600040f38e7e804b106c0358145000200948af80490dea39ec0e28e76804b2c6473f85cf15dd00060a2806b0046106c068800113c600ec02a802501fa38bc7ec8ffb05823f82012c14500aa106c20c80c50002001412b836f0e8e0154011803b004a0d3c207822313c6037c0a2806b083605d43c782e3047e423c03d81991c2a043401584fd01d1015601d840f00020754111806b00920cd414980550e8e001437a86dd017e2b8c0b3810d0a8a1554845825880ab00ec024806b081e009462d911502cd00ee01182230002278c06f8145004a01ac20d914722be1c3404f80bd223e010c14b8055254602fc01d876a813f457c011800113c60514012806b083625ec04f80bd853202c47178f1d1fee3f647fd8f631f9644547368582813f000488f80550cd100ee88e8543008608d413a88d901e60c346014001800201ac011933d0bdd0006035801d013e088c0f880e3017a098c76c871507aa12bc01d915f01fe000201dc03b028a008c0aa815100922574538400180d6106401d8a4901a2051404f80010ee61fc413180250046451c3878483088e02748d3903b1a4640da0f8c06b0bdd00ee11180e3017a098c76c8715004a01ac88b88870eaa00ec1eb409f8446038c76c8145004a01ac011841b013e05540cd8005039e0e7488a8049069e38bc00e8433060a0d8a0aac22301c602f41318ed90e2a05140358155009200741eb8aef0a8a091c42241558446038c012806b0832055462d8e95074d0556035814a82a3088c071802500d6111c07e81510dea490c1d34151a196051420c841b0092031207ec447028a0094035841b0ce619847178360813f088c07180bd04c63b6438a8145004a01ac068915f04aa0f5c1ea8c5b1492377404f87bf234d027e70e804d013e05748d3409f9e6a0fb474f409d80660eca02ac1cd013a037c3cd809f036e123c01282230832008c14882970532054402a8db3094a326c07e8470828b05141b381f1004609dc012834f060e103c03584190836447c7828c7b07be07fc1f4815519c507fe0ff8636828b0d9c13b822300d63b640a241f186ce09dc625911f2196230a012c22321ca035ca1e92b7004a1d34207822321ca1a6424881f1093601ac011824b04ca03a40154265a87a088c3a6840f21ca1a6424881f100d60734086424ba87a1d34207822321ca1a6424881f100d60072117c41b081e302c1b4858a80af3fec73f8f8b00ae3f6210cd37b1515082e5988a6f165a2c9457a80b1041a17ac3fb4121960602c48d78a7302422cca0ffcf5b051239e20f8c0230efe16e41eb893b0d95077631b90528243082c09041a1834251e20ebc0050259072e05988b683732f0c26d80f1172906160298184834b3a8c577419784fe2c920bfc20f042628d20bec0b50385057e2578463003e0f520aac41f096e1d72069c8830305033e0aa8ac5068a127c0aa8a87019e28ec2488bd717b2034c5e9943b106a20c43e490f302be0d0c0be8ac102fe057492392b882ff127c51d8bd71b422f620bed24d1b5649545c9415f868a127c0aa8a87019e28ec2488bd717b2034ca1d88370bc612246ec938e81a72f640be8a872876) (ReplayFast.packedGroup 6 0x1be75c822b22923b1a02bc49b0029009602886f324020054004849b088e015c012817a80af00246254015802a0142014c7472331005607e8005014e1bdc014801500ae139404d8ec080af029c0e19418802b00a437b8005014e00646b087d301fa00242e1805717b2070c07a873b1ef62e4c0238149019a005475c8ec31c923aec2b1802d1896245202bc0190012170c2708fc71d82518404c80f3098e47142f58e7b1fbe0a2c3f340298dee0014053801900ae2b7406594611d823ae4658845500523b1a02bc6f7000a029c00c87d301fa002404d8ec10abe1adc02b84a309264d64014822b00dd015e37b8005014e1bcc412812d00ae070c74d40fd800a006400485c316be2adc0b0810b040e3a7407e81490af652b41634161800a00640548ab7216610aca308ec082b7424c0a6c1db1dd9052e00c83f8825f015c3f98c78820f00dc08a40b3829604ba001c3870166000a039c4af00e621ec2aa847d151234dc2f881b50e96140a040c59b0d2501be5738c2e80cb2d746218b468087029c0e680090086103403294870be6059a032c0650086103401c80a7036e070403783c3090e36cc9869301030e4d340ba829280df0194021840d0012105c9678039014e00140db81cd038e0704045831d0cc24fc40ea810d02ce01fc3aa85550b72112c39580ad0342041a032c04300124b3c249827b081a105c01c80a7000a06dc0e681c70382066c045831d093a05b432586610c4e02b49f881d5021a059c3aa85b908821cac4c981a90321010e0538005039a071c0048043093e126c34f93f117ae033c3f981eb03223fda021c0a7036e07340e381c10012010c086807f1c2a01bc205848b0a6e1d54032858c80df002405381cd0086071c002866127e2043470a81b70382066c0b0804708061e6c32584a50b3e053413381d68087029c00281cd0012125c24e8161008e010c08680a7038e0734238849d090e070470a84030f36105403784b5033e0c2c0ad89368087011c0538005036e07340e080091b66316c08690db00864c04040835283af08742194127a7e2049a069c79312a2439a009c01305e901ae00980d280030004035417f800205fa0bec00102f9069600081a483ab00044d140cf8002033a0e4c00126d907160009462829300040a44081800202020e1c001048506e6000842680d3000403441b1800214d20d0c0010385066600092bc82df00040b740658002019205bc001016d06560008e3882030004080418f8002147205dc001017506160008abe82eb000430041698026196a0adc0010df50556000832482a30004299414f8002481a0a5c0130ca1051e00093d2828b000487b4129800208a2090c001148904760008a38822f000451b4111800228fa087c0011459042e0008a348207000451740ff8026158207ec001145503d60008a1481e7000450c40cb8002285a023c001083d010e00089e707360024223818d000a071c021869f08be36cc6d38c5b1a2a032c9a991bf147a000437d8005001209c41b38e2f01e9010e0098001073645ec1ce89e7008e071c002819b001211c421b80430afe225c0f384328087000488f804306820cd43a840138002004a03dc1b1235e01ea078c01925a5038e02281a081bf006406f8261029503861e184a481bf0064002827b26a642e48bc80df000a098420d84170786518c6bb801907f209ec20d86071d863ae40308e9b1d762e4c9c788ed00ae161c3548d5481bf09ec00c8743073e43840f2891913a617dc9a990b9259e098400e9059095e13f4241403f80324d4c01f40dd828e06ba068c019259d022604483ae818b13c49ba40a78002029a061c001014e4c3c0e680c1818201fc08640c1800225f2042c001010902fe7b98b06815f2eac97840a980320004087409f8032274a03ec019123101ae5b98a35075a2de202ac12915aa13aa028c0190bbd012e04a92308077044408580ae804b1814237868d13150066206800900ce00ec30b8619295a014438d8595053201e413b841b0c0e105c02586f7213217842da8d51243e35742b3868d0846213442587ef10a20064223848708d6126c9758d770d0e0e043a98fb280331c5c20d80130f0a144401281f7003e006414a80a080a300ec004829900f252b430c8617196216d448d8ccb10761784099801f0b660bc2024c185014100ee90080091896106c5778a1d1622105c58b80b1012e08443bc8528804b1c3c23d858c8047015c8d78c78801b0c7c38e814f0b2608e2000c03b004a0124006800100d610640118005013e1d0455e84cb22b6339c12f8cfa80770094006806b0832008c01d805100aa02a403e40bd832a2b4a054c005104a015c284802b9bba00aa03ec0510076056a02ac05500a3014401d806b0832106c7e58bef0b9e2d72028c0250002126c230403ba32e0122012c049001a000420c8023083600ec32b8005040a009402891af03c613a45ec807d156e173c0784051804a008c006803b000a195c096800100d6106402b807b004e1a5c37a837503060144054934e804b00040118419001a00ec0028205009202f46738b5d004a19ec2e781830bca3bfa05ec023001a00ec0028657025a0124035841b05622b2c55b8a5f0b9e1aba054cf7513ad00ee04f80490046106c0548025235e00ec2748aeb22fa299a054c09f081e0124000806b0832)) (q (ReplayFast.packedGroup 6 0xec0ad403780c6127c0bd8037178a1cd408e80411586080c0278037178a17ac05a806a8083013c1fb803700e22ef40208499008d01060bd806f008201c424b8bbc80df01c45de804f07ee00dc27f806e8083047401b8bc5009e01045428bc325ca20d440d811f078201c45de83f700de063404d84c280e304740208a850412013c01b8bc50bd602d4038801b17921cbc035407180e22f040208a85023a082401b8bc5009e17ac5e1811f078245645e484e30fee2d4a038c04f07ee00dc253806e809f013c24f806280d7137c5a9406380d62b0c031811d16a600dc5e280ef178501ae01b8bc517861cec08e84e9012a0534813404f977601c40bd804f177601ac5428329225231246dc831d25ca20d4418881b21e602245df92cd0ad60b5401b8bc500f60472044c037178a04748368f33049a01ea035c041158601ac048807080d7047401b8bc509422f0ca1d8833100201045618037178a047484683c1012a13a41f985cf16a5013e5dd840b177605ec5e1808900822b0c048925b009e12745de404f849a01045618bc31a7220d43e4804f04ba01ac5d2404f830a2f0c01b8bc5023a2c3c2cd804e812300dc5e2811d09a62e42044cbbb02f600dc5e2811d150a03245878089174a0b545c88f7b16a50226179834d0f9901eea218b90809f359c9aa8707097d0106250804e806f00dc20b80891786047403d8a8504120fdc05a80910e9202ac5e4821f1062201405080ed01ee2e446768d5707822f0405780cf174a010405b40cf8072006419e8eca816f12445df40af823a01ec5428209082e2f0c0558bc9043e20dc2f180b5246a2c3a055c005011102460448063023a01ec5428417178605ec044819b0c0e02440508233090e2efa048c11d00f62a140488059082e2f0c0bd80890336181c4b3896b177a028427380b5041208cc64b81410e0e19b433585c90ba20efc1ff4091882e2f0c03d8a8502f64b9441b85e3106a1e2439b811d016a02240cd820912ce25ac06a808d012200140508bc902ca058c09c813720de111c0a094590cc20fb47484089882e2f0c044817b158601ec542811d081a2eec9728837012a178c95d409b884210dc9588bbe8113105c0068ac3082e2f0c08e8bc901e217e42fb8bbb24de2fc45d6883117620f0440f849b0a221e343ac407b89422f0c0448bc90e6201ea044c4a1178601ec39b804480f70474292804f158613a42068bbb016a0254776407188162f0a037c11d178a2f045dd82f9100e218403788a9179101be08e8bc1178a2eec17c88051062210c5e188070f22006c5618203012a13748f3406ba572124c5df404f978606142518493093a05ec5df8bbd0e6e19bc297883510d6013c18e939d00c700145e4404f9786128c0bd8737030a14bc4198861106a21ac40d8493177e19bc24e8bbd00a608544b3896b09c205dca088135174a11dc23c81ab084210945e08d4b17924e74a2c86d7009e45442e585d10b9225ca02ec07905310116006817a806f10345dd403385c205a2011c02708da008a013c033004e11a408d40278c4a490c013874301ee098400c888715a60222019c74304c2019c00c8db9093a450c9218625110e0f5c1e981ed003e1adc17884c480474c2c0338299218a1984465816104e1004e0e29420801b004c06f849b019e0dcc00680230946126c096876f014e035c0dc80608047004c1b98343001a128c24d812d0d8e029c0e2806e8027004c006825f0946126c002812d0022008c13080f1113e21a418e812f0a123a846ee895a804709dc251849b025a004434480af149204bc78f8e571e363c7478880230066284c21440239e3e3c4c78683a50b0e08c431085c5266d004e0028011001a00dc35c94390026132c71684a3093604b42d2831d004608640e8818e806f128c0028129093604b4248800d0e8237ec1b3804501363dcc9f890a1002600dc2d284b3047d01166f88ea0806f37ec01b80b722b62f9c5da8ac902222f8454586b100ba080201bcdf11bc5004e251849b00220034a1c868b0996062c03d400d8f66195432780370e821c640068013000a195c022869f0946009c344807129f2312c0748e5718d23be478d80631e050036009869f0532312c022864f0caa195c00286dd022a009c01b84a301d2003478740458cae0014251812c8027195402280ab0c9e195c0028741004e1b74009812d218a0d1c14b833f020e2b8a009c655008a1b7405580130dea05b432786570d2a060c03580370d3e4f24124804701ca12344d640458d2a01ac0c186dd001e1bd4327865727ae011424889ac808b1bd402280e502db195c0b68bbd000a2b1424f82b117ad004e3278655002505b606f80ce80270064009404b8406012a05ec5b901790496197812482c30064a454149803242e207fc019290d03f600c861a81ef00648c040f583ca08da079c019111903b600c93528197127c008409b888e077a04cc207034d013e13b80f6806b00d4027405785121f5a012c6c50392163200ac015004a004400c8009093e14c4664848b09421b8400d87d3080a26b4053812d09721ebc1cf80ec804b125c00840158af200640ec40118022009400482988023015c00c83db00a2006437b857b004a005400486ed0dc2339423884870b5241ec00880990fa6111204cc051002a006421c80ff0b6216d48eb81ef0329) (q (ReplayFast.packedGroup 6 0x56008840b0029010602089f8804b102c24b800500a2127c027848b0942086c00285310a6e04342f781671c2a422c87c90fb00fe15342a2855517421d5406982fd004a010c6ee924b141e0412021c0430541013e002839f0012012601f8006800300045ec404780022d7a01fc00103cd00e60008aca806700045db403180022a32016c00117c5008e0008bf6803b00045f440198002065200bc001008d003e007801903f206ec003823b189635943d18757000e0fb42f780171ced006600c82a3000e15c411d8e4909823b0c11e8eb90c123aea00cc0010476001c15c84c1001e23a40dd82990b9e2c62007c00f021a003c8ee85ee801f003c73b800703323ae485787a30eae005e0008531008e3f3c1fb81f2801f066400780170032113c00383ed003a01cc75f40198002001c5ec85cf1bd9005e235800f833217ba003ce7f001e00047b180311e0a3fec0038ec50bde14c40238fe107ee188c3f387fb012e49e2003cf05000e05bc120829901623fda003cffb003239fc00b8043000d006600c800f1cfd006678e8e7f1f9605747b18ffb00ae3f82003c0010f461d5c2f78531000e011a00bc00f1ec64cec7fd400f9ff600040078fd9088e005c00e85ef0a623f84023804d07ee100c42c87fb0ee60064a5d874b23e5006678e8e6d08a221d47f8836b1f95005e0cc8db31cd9003e0008fd902860fdc0238531018217ba003c3f70c463f82000c001000e00ca000c40d002e00640078c4b00022bba00bc00f0782000400b827b0045005e00b800521f2422c003831d001e0004076802d0942085402984a31a92073c1c4830109960d9c35d402d81da000418e800f0782181c01685e50bf207b41b381b115da2bdc57a80b9017606b41fe40178002422c00783c10c0e00e4024835306921d2433d85b907ae005c04191c1007e06c457b81b903262bd2024c0390002003c1e0802381fe17e4011402d80020d4c3a4802c8073128c13d8001063a003c30380390bf207b41b381b115da06e457a817b0176036201cc09f06f900b62908352804f30149218188804729d45a38b55021e069410480da803300045b0400f8046001c00c8fa90002091c1228545001e31f2011c40d2115001e0218039000e127420b8067000e111c00c8607081a008c73a8fbf1f963f247e0856f013a1fac3ad8e2900f2312a011c08b00020284948802301fa03fc39585a300aa05540be82b1032d008e00088a0800f029c003801901423efc7e581cd07d23f1a003c001000e042403391430046098400c929104da09c4110854d0a2210340b340238002037410a872100cd001e2fc8d27000e09843308001223e09ec99c84a117fe312c093400780a6053a000c007053201e4000400780860006000800700321034019908b21de0a348d38007081a00cc84590ef04ba000414691c103ea03cc0b0814b082e006401181af0141008e2f78511093a44a2000c293049a0a6418e80071cbe00b407b872b01e605840a58417009e00642068845003a17bc1e081bd2116132c8e080ad00022dd45b9810316ca2ddc108928525de2adc27f8e86800305fc8d78397021625145c68b6b00022de43ef87e3035202343e4880b254a4ae403583fa800f103400380330032013c4fd8023063a105c13b86072116009c146804900ba003c043808320f6192c2a2857d07a60f0c4118d771bba13648d185ef109a132c3f78e87076627f202ec0490066001c0138417004603b400c93d707ae03c42a28c5b20f60f0c0a3808921f217bc325872900ba0b6c07040498066001c013908b004603443a7833525aa03fc3bf93d7003e003c00380330046006483d85470afa0bb41e180891046066c6ee843316ae12f44fa89fd056e174c66b40278782008c18e841700320a4c6c7824d04b6009c07f8ee704a1009e6d88c6116de14ac5bc40078066008c20b809f0bee4f5c04180d10e8602f400280df0c9604a40ce85f5269e009c07680490292001c03884a505b60d32024c69f260203d47a7403380320072011c019003a0a5c20b80d101da103403d8049000a1d0c44f8101045a1dfc05e801701062b8c0118129033a054c25280278e860064019872280470a5c024874301da034420b840d0202005c57182f3017a1dfc44f800500f60a6402782770032181c0ab920d0926127422080e3026627ec03784cb0046009c0484023913e001402782770c0e108c42787650666008c6ee915b185d012603e809b0e9201ec2068297014a06f403780a100920f1402984af0cc202fa052c01901ba02848d3409b881a0a5c07680fd27ae005c571806f00fa0374050407d86fa01ee2068299052e034407683910e9e037c96a919f21c203fc11685b903ca4f5c00b801f15c61b2489382f300f60224223807d009e09dc00c860713f601bc6bb80910846213442787ef0eca0ecc19987bf05a102463e3868d1d0202947f14089882e006428880c703d101ee059912080e30cf41a3849102a20782037c019234d01ae09f824e80bb1034257815f0786141a027c04f00863b0c02e83ed1fad017600c8ffa809f103400c8067049a01ac4f2805d07de40240ee806f082e132c1e0908b01ba06bc251804f02462bf40fa8c612382456c5a4406f80d60064050900880d70714031c0a71d85013e00c912a80830d742df89c71a52091c92681fc8077) (ReplayFast.packedGroup 5 0x192013c00f0026007c0cd8007004e0714577859b0336018a013c7470336111c0039215004e0cd40d14027803e00545418117012a01b2007c4470336144400a868909ca007c008802f0b96003a009c0150d1213940cd84470026009c330851100561a347fc402b888e066c0138511003e005410384e50a5a20d4435802b107a1f949778b1d0242025432e8099006e2a441a08fc6804f0054103801f09ca14b441e87e5004e22f401b4027802a081c00f84e50a5a20d4435803d0e8e4574013403d802a081c00f852d106a21ac1948323006e1d1c013c007272e009a009c01f002a081c272852d106a21ac338819b000e1a3c2a88645006e00bc1b7801316a100be0038b62805719c41938080804f19c41798689003e001c512808115dd007e0038046803702540d94015800e2d72005c531002a00241cf80cb094202a400584b8802b006c24b8745014e102c24f848b27d6005444383d307ae009c00f8e24802b244437c400f8cc2516482e400b9032001e00a849d000e003c005802b00ce00bc02b88e8805f128c33080670016001c0078bfd00561bd416e84571a0500ae033804e800f00ac0338007093a010a015c00f088e029c0a28005099e4fc2007c19900ce002c0078ea902e6237c029809302b206e2005c00b033200ac02a801502e605ac0b889f9235637cc2a2829713d601843a5402b99ca002e0058015802a0144024400b801601540338db3234e0d5c2f7400b8082019c003838b02ae015425084a3092612740358f010056002c7b9805f007a3ecc73b802f00b9017e7ed8e611fe5002e0338493093a01ac0ab8f010056001c1c580e700163f6c7de80eb1f2a37741ef8fec8017124c020849d01ce019c03581571e0200ac25184a1000e0e2c02a803d1f6639dc7e782310c4203ac01783a5009a161c02e90a127e237742598fd10c9616ac05687a10f0e1dcc005811300be023c03a879480bb00042e68118807b055c01e83cd08b623443f880011ce63ed43b98c8506ce166c02e8337170900ae003838b1cae3c4478f8f0d1e2608c4310858700de3dcc01580e680df0e8c000809d0b8e46a2035c49d00ce001c07d8f7300850106033800702ae01547878fcd1f7e15b44688fb101f63f14051819b014e0102033c4a100210156033801109420152033c0c300d601bc003806707da3b0c6918ec680df019c7eb8d231fb501ae03391170bdd019e02484a300290186162825280bb0a3448b405782562ff202ac01500a1013e0218006802b013c04280150bdd013e37a8005014e005400386c722f235dc0278ec71d720184021845d07ce187c75f404f800a0712021c5cf0001)))) (q (q (ReplayFast.packedGroup 4 0x32457784d5001a458c41890f3003600dc926833520da49545a34017800e007c00a810f002229d4007817b01922bbc006801b006e072c728924d168d003e003800e8023001400384aa801b003400d8037000e00541b98010801b001c00680148023139c5b1400f800a126c5ab400d89d22ada002c01f000e0054007810f22c620f43f28011000a00dc07c865c800b001c00a800f003e043c8b1883310c2003455b800506da2d8ca028b508023001c087800d156e003c223801f002a354c01b8373131a0db45b181bf224a2d42007c4e10029003600f8007002a066c272800d057e043c0e28064801b003c0bd800d068a0054272819b088e007c008812d0032144400b86c11732172c7a24019801e011200bc013002a081c00f84e50a5a20cc400800716c602542e583f3002e01a41e080cd0031004e003810e801b003c0bd800d006e0054103801f09ca14b441e87e51aa600dc5fc8120801f0054103801f09ca14b441e87e5001e00dc667800f006e005434484e5190638b400786890025006e3f98014802700dc6418dad002a081c00f84e50a5a20dc2f18007021e239c025801305aa2d52009c01509ca007c39d84d3012a368400d894b129e00ea007c00f0026005434484e50336009c18e8747003e001c01490e1021e07145a78e9910ce) (ReplayFast.packedGroup 3 0xcc000801d0d8613dc24284c5005a1084958865e8033000c00580230e660e64009401789162b1a00ac40b17a100460018011094200c2008c003001600442508a908023000c250800d002632e452f400f841e0e5c3ef886b10361e2409e9203271a074c09292b10742013402d8597077a1e04853400d804a000a002c49f0007007c0038015021e00348b18831100a004453a800f02f600840648019169e4d5c1268003057e1ec492d8bdf16a9000e00f8007002229d40068015001e05ec00c8b4f06524dfc09d810f002e01648b1883d042224ac4978005168e019401a80028033001c00f8015021e004453a800f02f6)) (q (ReplayFast.packedGroup 2 0x6002800100260044001865d093e36b2002c0010022004c002817b001a01dc007400d8fc61dec006801319720002006c003001600340098acf00960052007c0111b5a05ec000873d00260034001800f002d0006008800d0026000c0058023007200643ef87e310361e5c04a84f325a204c406281790302) (q (ReplayFast.packedGroup 1 0x102c5e585eb002602d424f817b000a1cb426f820928990016001800b0002125c5ee40018006000401b849f0016111c3308007073e00240df803f1ffd) (ReplayFast.packedGroup 0 0xf8003092e00045ab80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32728 : (runProg 6 (evenMask 217) (s32728,get4 s32728 0) p32728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h38 h86 h88 h90 h94 h100 h102 h104 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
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
  have good : Claims4 f s32728 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3672,Z7629,(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z4734,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2006 104),Z5632,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2850 127),(R Z6587 u99 99),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z979,(R (R Z4952 u26 26) u90 90),Z979,Z979⟩,⟨Z2231,(R Z6007 u68 68),Z2231,Z2231⟩,⟨(R u127 Z3061 127),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4192 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R Z5206 u86 86),Z1369,Z1369⟩,⟨Z2384,(R Z6159 u116 116),Z2384,Z2384⟩,⟨(R u63 Z3237 63),Z7052,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4413 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5399 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R (R Z6380 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3413,(R (R Z7293 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R (R Z7740 u98 98) u99 99),(R u65 Z29 65)⟩,⟨(R u79 Z791 79),Z4777,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2083,Z5819,Z2083,Z2083⟩,⟨(R u49 Z2921 49),Z6659,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4000,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1032,Z5038,Z1032,Z1032⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6036,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u108 Z3116 108),Z6893,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z492,Z4242,Z492,Z492⟩,⟨Z1400,Z5243,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6196 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7108 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z684,Z4492,Z684,Z684⟩,⟨Z1659,Z5489,Z1659,Z1659⟩,⟨(R Z2671 u36 36),(R Z6414 u99 99),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3467,(R (R (R Z7401 u24 24) u88 88) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R Z7793 u99 99),(R u65 Z66 65)⟩,⟨(R Z889 u26 26),(R (R Z4823 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2133,Z5883,Z2133,Z2133⟩,⟨Z2968,Z6712,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z334 79),Z4064,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1153 u24 24),(R (R Z5102 u26 26) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2342,Z6079,Z2342,Z2342⟩,⟨(R u127 Z3165 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4294 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1437,Z5308,Z1437,Z1437⟩,⟨(R u49 Z2524 49),Z6228,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R Z7160 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4546,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1871,(R (R Z5537 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2745 113),Z6464,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,(R (R (R Z7503 u24 24) u88 88) u99 99),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3847,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z950,Z4910,Z950,Z950⟩,⟨(R u108 Z2166 108),(R Z5970 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3014 u90 90),(R Z6748 u68 68),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4134 u26 26) u90 90),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1260 u26 26),Z5179,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u38 Z2359 38),(R (R Z6115 u24 24) u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u94 Z3212 94),(R Z7003 u99 99),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4372 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1480 94),(R (R (R Z5338 u26 26) u86 86) u90 90),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2540 113),Z6298,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R (R (R Z7212 u24 24) u88 88) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),Z4676,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1931 38),(R (R Z5573 u26 26) u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6547 u98 98),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3617,(R (R (R Z7537 u24 24) u88 88) u99 99),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3684,(R (R Z7649 u98 98) u116 116),(R u1 Z10 1)⟩,⟨(R u15 Z763 15),Z4743,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2029 u99 99),Z5730,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2860,(R Z6594 u99 99),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z986,(R (R Z4974 u26 26) u90 90),Z986,Z986⟩,⟨(R u108 Z2271 108),(R Z6016 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3071,(R (R Z6840 u68 68) u98 98),Z3071,Z3071⟩⟩,⟨⟨Z460,Z4206,Z460,Z460⟩,⟨Z1376,Z5218,Z1376,Z1376⟩,⟨(R Z2396 u102 102),Z6166,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3244 63),Z7067,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4424,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5408 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),(R (R (R Z6390 u24 24) u88 88) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,(R (R (R Z7317 u24 24) u88 88) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R Z7747 u98 98),(R u65 Z34 65)⟩,⟨Z810,Z4782,Z810,Z810⟩,⟨Z2089,Z5833,Z2089,Z2089⟩,⟨(R u49 Z2932 49),Z6666,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4008,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1070 u86 86),(R (R Z5059 u26 26) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2300,(R (R Z6047 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R (R Z6903 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4256 u86 86),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1404,Z5262,Z1404,Z1404⟩,⟨(R (R Z2476 u40 40) u44 44),Z6202,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3263 127),(R Z7129 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4510,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5517 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),Z6435,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3495,(R (R Z7409 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z7806,Z88⟩,⟨(R Z913 u86 86),Z4855,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2141,(R Z5915 u98 98),Z2141,Z2141⟩,⟨(R Z2989 u26 26),(R (R (R Z6717 u24 24) u68 68) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4092,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1171,(R (R Z5111 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2347,Z6088,Z2347,Z2347⟩,⟨Z3182,(R Z6972 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z545 79),(R Z4310 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1441 u90 90),(R Z5316 u86 86),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2528 113),Z6244,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),(R Z7171 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z715,Z4624,Z715,Z715⟩,⟨Z1885,(R (R Z5541 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u38 Z2761 38),Z6480,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3575,(R (R (R Z7509 u24 24) u88 88) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3858,Z194,Z194⟩,⟨Z960,Z4919,Z960,Z960⟩,⟨(R u108 Z2174 108),(R Z5982 u68 68),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3018,(R (R Z6761 u68 68) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z411 1),Z4146,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1282 u90 90),Z5189,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2363 38),(R Z6130 u98 98),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u94 Z3216 94),Z7014,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z594,(R (R Z4378 u26 26) u90 90),Z594,Z594⟩,⟨Z1490,(R Z5345 u86 86),Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3341,(R Z7249 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z745 79),Z4694,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1941 38),(R (R Z5578 u26 26) u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2811 63),(R (R Z6558 u98 98) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3632,(R (R (R Z7543 u24 24) u88 88) u116 116),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,Z7665,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4751,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2064 104),Z5736,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6600 u99 99),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z260 38),Z3922,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z4978 u26 26) u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6024 u68 68),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3094 u44 44),(R (R Z6847 u68 68) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z477,Z4226,Z477,Z477⟩,⟨Z1387,(R (R Z5227 u26 26) u90 90),Z1387,Z1387⟩,⟨(R Z2400 u102 102),(R (R Z6178 u24 24) u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3250 127),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4448,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,(R (R Z5420 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u49 Z2610 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,Z7341,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R (R Z7763 u98 98) u116 116),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4791 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2107,Z5849,Z2107,Z2107⟩,⟨(R u113 Z2947 113),Z6672,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4028,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1075,Z5068,Z1075,Z1075⟩,⟨Z2327,Z6054,Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R Z6929 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4260 u26 26) u86 86) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1414,Z5267,Z1414,Z1414⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6212,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u63 Z3267 63),(R Z7135 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z702,Z4528,Z702,Z702⟩,⟨(R u38 Z1730 38),(R (R Z5521 u26 26) u90 90),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2727 113),Z6444,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,(R (R Z7489 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,Z7814,(R u1 Z104 1)⟩,⟨Z925,Z4886,Z925,Z925⟩,⟨Z2145,(R Z5955 u68 68),Z2145,Z2145⟩,⟨Z2994,(R (R Z6728 u68 68) u116 116),Z2994,Z2994⟩⟩,⟨⟨Z353,Z4104,Z353,Z353⟩,⟨(R Z1179 u88 88),Z5141,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2351,Z6095,Z2351,Z2351⟩,⟨(R Z3199 u30 30),Z6980,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4316 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1445,(R (R (R Z5328 u26 26) u86 86) u90 90),Z1445,Z1445⟩,⟨(R u113 Z2532 113),Z6264,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3300 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4636,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,(R (R Z5565 u26 26) u90 90),Z1897,Z1897⟩,⟨(R u38 Z2770 38),Z6490,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3589,(R (R (R Z7523 u24 24) u88 88) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3864,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z966,Z4930,Z966,Z966⟩,⟨(R Z2187 u98 98),(R (R Z5991 u68 68) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3025 63),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4164,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1287,(R Z5195 u86 86),Z1287,Z1287⟩,⟨Z2367,(R Z6135 u99 99),Z2367,Z2367⟩,⟨Z3220,(R Z7031 u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4396 u26 26) u90 90),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 Z1536 94),(R Z5366 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2548 49),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,(R Z7255 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z749 79),Z4708,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u38 Z1945 38) u40 40),(R (R Z5582 u26 26) u90 90),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u63 Z2826 63),(R Z6564 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,(R (R Z7555 u24 24) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R Z7685 u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z787 79),Z4765,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5749,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u104 Z2899 104),Z6622,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u38 Z266 38),(R Z3986 u86 86),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),Z5010,(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2280 108),Z6031,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3107 108),Z6884,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z483 u26 26),Z4234,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1392,(R (R Z5232 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6187,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,Z4468,Z669,Z669⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5430 u26 26) u90 90),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2656,(R (R Z6400 u24 24) u88 88),Z2656,Z2656⟩,⟨Z3458,Z7387,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R (R Z7767 u98 98) u116 116),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4815 u26 26) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2115,Z5865,Z2115,Z2115⟩,⟨(R u113 Z2956 113),(R Z6702 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4040,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1095,(R Z5077 u86 86),Z1095,Z1095⟩,⟨Z2338,(R Z6066 u99 99),Z2338,Z2338⟩,⟨(R u127 Z3154 127),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4272 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1427,Z5296,Z1427,Z1427⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6222 u116 116),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3271 63),Z7148,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4536,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1786 u36 36),(R (R Z5530 u26 26) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6456 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3528,(R (R (R Z7498 u24 24) u88 88) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z146,Z3830,(R Z7841 u116 116),Z146⟩,⟨Z940,Z4895,Z940,Z940⟩,⟨Z2155,(R Z5960 u68 68),Z2155,Z2155⟩,⟨Z3005,(R Z6736 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4122,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1247,Z5170,Z1247,Z1247⟩,⟨Z2355,Z6102,Z2355,Z2355⟩,⟨Z3208,(R Z6997 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z567,Z4348,Z567,Z567⟩,⟨(R Z1470 u30 30),(R (R (R Z5334 u26 26) u86 86) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2536 113),Z6288,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,(R (R (R Z7206 u24 24) u88 88) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z731 15),Z4656,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1922 u102 102),(R (R Z5569 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2800 u102 102),(R (R Z6536 u98 98) u99 99),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3613,(R (R (R Z7529 u24 24) u88 88) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z972,(R Z4945 u86 86),Z972,Z972⟩,⟨(R Z2214 u44 44),(R (R Z5996 u68 68) u99 99),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3050 127),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4174,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1362,(R Z5201 u86 86),Z1362,Z1362⟩,⟨Z2377,Z6147,Z2377,Z2377⟩,⟨Z3224,(R (R Z7039 u24 24) u88 88),Z3224,Z3224⟩⟩,⟨⟨Z618,(R (R Z4406 u26 26) u90 90),Z618,Z618⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5393 u86 86),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2572 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,Z7282,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z753 79),Z4718,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1989,(R (R Z5586 u26 26) u90 90),Z1989,Z1989⟩,⟨(R u127 Z2841 127),(R Z6572 u99 99),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3649,(R (R Z7563 u24 24) u88 88),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R Z7644 u98 98),(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R Z4735 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2007 104),Z5636,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2852 127),(R Z6588 u99 99),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z980,(R (R Z4966 u26 26) u90 90),Z980,Z980⟩,⟨(R Z2241 u99 99),(R Z6008 u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u127 Z3062 127),(R (R Z6819 u68 68) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4196,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R Z5207 u86 86),Z1370,Z1370⟩,⟨Z2390,Z6162,Z2390,Z2390⟩,⟨(R u63 Z3238 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4415 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5400 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,(R (R Z7308 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R Z7742 u98 98),(R u65 Z30 65)⟩,⟨(R u79 Z792 79),Z4779,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2084,Z5823,Z2084,Z2084⟩,⟨(R u49 Z2927 49),Z6660,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4002,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1037,Z5040,Z1037,Z1037⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6040,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3119 u116 116),Z6895,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z496,Z4244,Z496,Z496⟩,⟨Z1401,Z5251,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6198 u99 99),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),Z7112,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,Z4496,Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5505,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2672 u36 36),(R Z6416 u99 99),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3488,(R (R (R Z7402 u24 24) u88 88) u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3773,(R Z7796 u99 99),(R u65 Z67 65)⟩,⟨Z906,(R (R Z4824 u26 26) u90 90),Z906,Z906⟩,⟨Z2134,Z5890,Z2134,Z2134⟩,⟨Z2971,(R Z6713 u68 68),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4068 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1154 u24 24),(R (R Z5104 u26 26) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2343,Z6080,Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R (R (R Z6956 u24 24) u88 88) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4296 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1438,Z5309,Z1438,Z1438⟩,⟨(R u113 Z2525 113),Z6230,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),Z7162,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z712,Z4548,Z712,Z712⟩,⟨(R u38 Z1873 38),(R (R Z5538 u26 26) u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2753,Z6472,Z2753,Z2753⟩,⟨Z3553,(R (R Z7504 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3848,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z951,Z4913,Z951,Z951⟩,⟨Z2168,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2168,Z2168⟩,⟨(R Z3015 u90 90),(R (R (R Z6750 u24 24) u68 68) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4136 u26 26) u90 90),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1273,Z5183,Z1273,Z1273⟩,⟨Z2360,(R (R Z6116 u24 24) u88 88),Z2360,Z2360⟩,⟨(R u94 Z3213 94),(R Z7008 u99 99),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4374 u26 26) u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1481 94),(R (R (R Z5339 u26 26) u86 86) u90 90),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2541,(R Z6310 u98 98),Z2541,Z2541⟩,⟨Z3327,(R (R Z7213 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),Z4680,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1932 38),(R (R Z5574 u26 26) u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6548 u98 98),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3618,(R (R (R Z7538 u24 24) u88 88) u99 99),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,(R Z7650 u98 98),(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z4747,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5731,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2880 u40 40),(R Z6595 u99 99),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z990,(R (R Z4975 u26 26) u90 90),Z990,Z990⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z6019 u68 68) u116 116),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3082,(R (R Z6842 u68 68) u98 98),Z3082,Z3082⟩⟩,⟨⟨Z466,Z4208,Z466,Z466⟩,⟨Z1377,(R (R Z5222 u26 26) u90 90),Z1377,Z1377⟩,⟨Z2397,Z6168,Z2397,Z2397⟩,⟨(R u63 Z3247 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4426,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5412 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2606 49),(R (R (R Z6391 u24 24) u88 88) u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3437,(R (R Z7318 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3742,(R Z7755 u98 98),Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4784 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2096,Z5843,Z2096,Z2096⟩,⟨(R u113 Z2940 113),Z6667,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4018,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),Z5062,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2318,(R (R Z6048 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z6907 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z507,(R (R (R Z4257 u26 26) u86 86) u90 90),Z507,Z507⟩,⟨Z1411,Z5263,Z1411,Z1411⟩,⟨(R Z2477 u44 44),Z6204,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3264,(R Z7131 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R Z695 u30 30),Z4512,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5518 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6438 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,(R (R Z7410 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,Z7807,(R u1 Z91 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4857,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2142,(R Z5918 u99 99),Z2142,Z2142⟩,⟨(R Z2990 u26 26),(R Z6719 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4096,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1174,(R (R Z5112 u26 26) u90 90),Z1174,Z1174⟩,⟨Z2348,(R Z6090 u116 116),Z2348,Z2348⟩,⟨Z3188,Z6974,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4313 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1442 u90 90),(R Z5323 u86 86),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2529 113),Z6248,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),(R (R Z7174 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4628,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1886,(R (R Z5559 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u38 Z2767 38),(R Z6483 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3578,(R (R Z7510 u24 24) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3860,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z961,(R Z4921 u86 86),Z961,Z961⟩,⟨(R u108 Z2175 108),(R Z5983 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3019 63),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4148,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),Z5190,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2364,(R Z6131 u98 98),Z2364,Z2364⟩,⟨Z3217,Z7015,Z3217,Z3217⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4379 u26 26) u90 90),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1499,(R Z5348 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,(R Z7251 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z746 79),Z4696,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1942 38),(R (R Z5579 u26 26) u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2814 63),(R (R Z6559 u98 98) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3633,(R (R Z7544 u24 24) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,Z7677,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),(R (R Z4754 u26 26) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2065 104),Z5737,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6607,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z261,Z3930,Z261,Z261⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z4987,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6026 u68 68),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3096 u44 44),(R Z6859 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z480 u26 26),Z4228,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1388,(R (R Z5228 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2401,(R (R Z6179 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R (R (R Z7086 u24 24) u88 88) u99 99),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4452,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5424 u26 26) u90 90),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2633 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3454,(R Z7356 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R Z7764 u98 98),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4792 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2108,Z5851,Z2108,Z2108⟩,⟨(R u113 Z2952 113),(R Z6691 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4032,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1082,Z5069,Z1082,Z1082⟩,⟨Z2328,(R Z6062 u98 98),Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z511 u90 90),(R Z4266 u86 86),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1419,Z5288,Z1419,Z1419⟩,⟨(R u108 Z2493 108),Z6218,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3268 63),(R Z7136 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4530,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1736 u36 36),(R (R Z5525 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2731 113),Z6446,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,(R (R (R Z7491 u24 24) u88 88) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R Z7815 u116 116),(R u65 Z126 65)⟩,⟨Z926,Z4890,Z926,Z926⟩,⟨Z2146,(R Z5956 u68 68),Z2146,Z2146⟩,⟨Z2997,(R Z6729 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z354,Z4108,Z354,Z354⟩,⟨(R Z1180 u88 88),Z5144,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2352,Z6096,Z2352,Z2352⟩,⟨(R Z3200 u30 30),Z6981,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4320,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1446 u90 90),(R (R (R Z5329 u26 26) u86 86) u90 90),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2533 113),Z6272,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3316,(R (R Z7202 u24 24) u88 88),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z727 15),Z4640,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1918 u102 102),(R (R Z5566 u26 26) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2773 38),Z6492,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3591,(R (R (R Z7525 u24 24) u88 88) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3866,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z967,Z4933,Z967,Z967⟩,⟨Z2189,(R (R Z5992 u68 68) u98 98),Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4168,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5196 u86 86),Z1341,Z1341⟩,⟨(R u38 Z2368 38),(R Z6136 u99 99),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u94 Z3221 94),Z7032,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4400 u26 26) u90 90),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1542 94),(R Z5369 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2549 49),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3359,(R Z7256 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z750 79),Z4710,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z5583 u26 26) u90 90),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u127 Z2834 127),(R Z6566 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3642,(R (R Z7556 u24 24) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,Z7687,(R u65 Z26 65)⟩,⟨(R u79 Z788 79),(R Z4768 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5750,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6623,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u38 Z267 38),Z3992,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1023,Z5011,Z1023,Z1023⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6032,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u108 Z3109 108),(R (R Z6887 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z484 u26 26),Z4236,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1393,(R (R Z5233 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6188,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R (R (R Z7092 u24 24) u88 88) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,Z4470,Z671,Z671⟩,⟨(R u94 Z1644 94),Z5436,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2665,(R Z6410 u98 98),Z2665,Z2665⟩,⟨Z3460,Z7394,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R Z7768 u98 98),(R u1 Z43 1)⟩,⟨Z864,(R (R Z4819 u26 26) u90 90),Z864,Z864⟩,⟨Z2121,Z5869,Z2121,Z2121⟩,⟨(R u113 Z2958 113),(R Z6703 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4046,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5084 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2339,(R Z6067 u99 99),Z2339,Z2339⟩,⟨(R u127 Z3162 127),(R (R (R Z6950 u24 24) u88 88) u99 99),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4282 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1428,Z5297,Z1428,Z1428⟩,⟨(R u49 Z2509 49),(R Z6223 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),Z7150,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z708,Z4538,Z708,Z708⟩,⟨(R Z1787 u36 36),(R (R Z5534 u26 26) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6458 u99 99),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3531,(R (R Z7499 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z152,Z3831,(R Z7849 u116 116),Z152⟩,⟨Z941,Z4901,Z941,Z941⟩,⟨Z2156,(R Z5962 u68 68),Z2156,Z2156⟩,⟨Z3008,(R (R Z6738 u68 68) u98 98),Z3008,Z3008⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4124,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1248,Z5173,Z1248,Z1248⟩,⟨(R u38 Z2356 38),Z6104,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3209,(R (R Z6998 u98 98) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z576,Z4352,Z576,Z576⟩,⟨(R Z1471 u30 30),(R (R (R Z5335 u26 26) u86 86) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2537 113),Z6292,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R (R Z7207 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z732 15),Z4660,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,(R (R Z5570 u26 26) u90 90),Z1923,Z1923⟩,⟨(R Z2801 u86 86),(R Z6538 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3614,(R (R (R Z7530 u24 24) u88 88) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3875,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z973,(R Z4948 u86 86),Z973,Z973⟩,⟨(R u108 Z2218 108),(R Z5998 u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3051 127),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4186,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,(R Z5202 u86 86),Z1363,Z1363⟩,⟨Z2378,Z6154,Z2378,Z2378⟩,⟨(R u63 Z3232 63),(R Z7043 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4408 u26 26) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5395 u86 86),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2574 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3397,Z7288,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z754 79),Z4720,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1999 u40 40),Z5591,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2846 127),(R Z6578 u99 99),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3651,(R (R (R Z7564 u24 24) u88 88) u116 116),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R Z7646 u98 98),(R u1 Z6 1)⟩,⟨(R u15 Z761 15),(R (R Z4737 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2013 104),Z5688,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2855,(R (R Z6590 u99 99) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z984,(R (R Z4968 u26 26) u90 90),Z984,Z984⟩,⟨(R u108 Z2269 108),(R Z6014 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3063 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,(R (R Z4200 u26 26) u90 90),Z455,Z455⟩,⟨Z1371,(R (R Z5208 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2393,Z6163,Z2393,Z2393⟩,⟨(R u63 Z3239 63),(R Z7058 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4418 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5401 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,(R (R (R Z7310 u24 24) u88 88) u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R Z7744 u98 98),(R u65 Z31 65)⟩,⟨(R u79 Z793 79),Z4780,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2086,Z5824,Z2086,Z2086⟩,⟨(R u49 Z2929 49),(R Z6662 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4004,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1038,Z5052,Z1038,Z1038⟩,⟨(R u108 Z2291 108),Z6042,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3124,Z6899,Z3124,Z3124⟩⟩,⟨⟨Z498,Z4246,Z498,Z498⟩,⟨Z1402,Z5260,Z1402,Z1402⟩,⟨Z2454,(R Z6199 u99 99),Z2454,Z2454⟩,⟨(R u127 Z3261 127),Z7117,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4498,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5510 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u36 36),Z6426,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3489,(R (R Z7407 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,Z7804,(R u65 Z69 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z4825 u26 26) u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2135,(R (R Z5898 u24 24) u88 88),Z2135,Z2135⟩,⟨Z2977,(R Z6714 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),Z4072,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1167,(R (R Z5108 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2344,Z6086,Z2344,Z2344⟩,⟨Z3175,(R (R Z6957 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z543 79),(R Z4297 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1439,Z5310,Z1439,Z1439⟩,⟨(R u113 Z2526 113),Z6232,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),Z7168,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4550,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u38 Z1874 38),(R (R Z5539 u26 26) u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u38 Z2756 38),Z6478,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3559,(R (R Z7506 u24 24) u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3849,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z952,Z4917,Z952,Z952⟩,⟨Z2169,(R (R (R Z5975 u24 24) u68 68) u88 88),Z2169,Z2169⟩,⟨(R Z3016 u90 90),(R Z6752 u68 68),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,⟨Z1274,Z5186,Z1274,Z1274⟩,⟨Z2361,Z6118,Z2361,Z2361⟩,⟨Z3214,Z7010,Z3214,Z3214⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4376 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1482 94),(R Z5341 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2542 49),Z6344,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R (R Z7214 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),Z4684,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1933 38),(R (R Z5575 u26 26) u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2806,(R Z6555 u98 98),Z2806,Z2806⟩,⟨Z3619,(R (R Z7540 u24 24) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R Z7651 u98 98),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),Z4748,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5734,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2881 u24 24),(R Z6596 u99 99),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u38 Z251 38),Z3885,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z998,(R (R Z4976 u26 26) u90 90),Z998,Z998⟩,⟨(R u108 Z2274 108),(R Z6022 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3086,(R (R (R Z6845 u68 68) u98 98) u116 116),Z3086,Z3086⟩⟩,⟨⟨Z470,Z4210,Z470,Z470⟩,⟨Z1381,(R (R Z5223 u26 26) u90 90),Z1381,Z1381⟩,⟨(R Z2398 u102 102),Z6172,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3248 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4428,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5413 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2607 49),(R (R (R Z6392 u24 24) u88 88) u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3439,(R Z7333 u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3745,(R (R Z7756 u98 98) u116 116),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4785 u26 26) u86 86) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2104,Z5847,Z2104,Z2104⟩,⟨(R u113 Z2943 113),Z6668,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,Z4020,Z300,Z300⟩,⟨(R Z1072 u86 86),Z5066,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2319,Z6050,Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z508 u90 90),(R (R (R Z4258 u26 26) u86 86) u90 90),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1412,Z5264,Z1412,Z1412⟩,⟨(R Z2478 u40 40),Z6210,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),(R Z7133 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4522,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5519 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z6442,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R Z7445 u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R Z7812 u116 116),(R u1 Z92 1)⟩,⟨Z917,Z4879,Z917,Z917⟩,⟨Z2143,Z5951,Z2143,Z2143⟩,⟨(R Z2991 u26 26),(R (R Z6721 u68 68) u98 98),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4098,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1176 u88 88),(R (R Z5113 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2349,(R Z6091 u116 116),Z2349,Z2349⟩,⟨Z3194,Z6978,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4314 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1443 u90 90),(R Z5326 u86 86),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2530 113),(R Z6256 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z7176,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4632,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1887,(R (R Z5563 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2768,Z6487,Z2768,Z2768⟩,⟨Z3579,(R (R Z7511 u24 24) u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z964,(R (R Z4923 u26 26) u90 90),Z964,Z964⟩,⟨(R u108 Z2178 108),(R Z5984 u68 68),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3023 63),(R Z6767 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4158,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),(R Z5193 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2365 38),(R Z6132 u98 98),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u94 Z3218 94),Z7023,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4380 u26 26) u90 90),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 Z1529 94),(R Z5356 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2546 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R Z7253 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),Z4700,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1943 38),(R (R Z5580 u26 26) u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2815 63),(R Z6562 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3637,(R (R Z7545 u24 24) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,Z7683,(R u65 Z23 65)⟩,⟨(R u79 Z785 79),Z4761,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2066 104),Z5747,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6608,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z262 38),Z3978,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1020 u68 68) u116 116),Z5004,(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨(R u108 Z2278 108),(R Z6028 u68 68),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3100 108),(R Z6861 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z481,Z4230,Z481,Z481⟩,⟨Z1389,(R (R Z5230 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6180 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4456,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5427 u26 26) u90 90),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2635 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,(R Z7361 u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R Z7765 u98 98),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4795 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2109,Z5853,Z2109,Z2109⟩,⟨(R u113 Z2953 113),Z6694,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4034,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1083,Z5071,Z1083,Z1083⟩,⟨Z2329,(R Z6063 u98 98),Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R Z4268 u86 86),Z512,Z512⟩,⟨Z1425,Z5294,Z1425,Z1425⟩,⟨(R u104 Z2494 104),Z6219,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3269 63),(R Z7143 u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z704,Z4532,Z704,Z704⟩,⟨Z1782,(R (R Z5528 u26 26) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2732 113),(R Z6454 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3519,(R (R (R Z7492 u24 24) u88 88) u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,Z7817,(R u65 Z128 65)⟩,⟨Z934,Z4891,Z934,Z934⟩,⟨Z2153,(R Z5958 u68 68),Z2153,Z2153⟩,⟨Z3002,(R Z6731 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R Z375 u40 40),Z4112,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1181,Z5146,Z1181,Z1181⟩,⟨(R u38 Z2353 38),Z6098,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3201 u30 30),(R Z6993 u98 98),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z562,Z4340,Z562,Z562⟩,⟨Z1447,(R (R (R Z5332 u26 26) u86 86) u90 90),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6280,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R (R Z7203 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z728 15),Z4646,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1919 u102 102),(R (R Z5567 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2781,(R (R Z6534 u98 98) u99 99),Z2781,Z2781⟩,⟨Z3593,(R (R (R Z7527 u24 24) u88 88) u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3868,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z969,(R (R (R Z4938 u26 26) u86 86) u90 90),Z969,Z969⟩,⟨Z2204,(R (R Z5994 u68 68) u99 99),Z2204,Z2204⟩,⟨(R u127 Z3045 127),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4170,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z5197 u86 86),Z1343,Z1343⟩,⟨Z2371,Z6139,Z2371,Z2371⟩,⟨(R u94 Z3222 94),(R Z7034 u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4401 u26 26) u90 90),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5371 u86 86),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2550 49),(R (R (R Z6366 u24 24) u88 88) u99 99),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,Z7268,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),Z4712,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z5584 u26 26) u90 90),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u127 Z2837 127),(R Z6568 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3644,(R (R (R Z7561 u24 24) u88 88) u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R (R Z7733 u98 98) u99 99),(R u65 Z27 65)⟩,⟨(R u79 Z789 79),(R (R Z4770 u26 26) u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z2076 104),Z5751,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2912,Z6626,Z2912,Z2912⟩⟩,⟨⟨Z275,(R (R Z3994 u26 26) u90 90),Z275,Z275⟩,⟨Z1025,Z5030,Z1025,Z1025⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6034,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3110,(R Z6891 u98 98),Z3110,Z3110⟩⟩,⟨⟨(R Z485 u26 26),Z4238,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1394,(R (R Z5234 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6194 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z676,Z4472,Z676,Z676⟩,⟨(R u94 Z1645 94),Z5447,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2668 u36 36),(R Z6411 u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3463,(R (R Z7398 u24 24) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R Z7772 u99 99),(R u1 Z44 1)⟩,⟨Z887,(R (R Z4820 u26 26) u90 90),Z887,Z887⟩,⟨Z2130,Z5870,Z2130,Z2130⟩,⟨Z2961,(R Z6706 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z4048,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5086 u86 86),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2340,(R Z6068 u99 99),Z2340,Z2340⟩,⟨(R u127 Z3163 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4284 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1429,Z5303,Z1429,Z1429⟩,⟨(R u49 Z2511 49),Z6226,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),Z7151,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4540,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1788 u36 36),(R (R Z5535 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6459 u99 99),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,(R (R Z7500 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3832,Z7851,Z158⟩,⟨Z948,Z4904,Z948,Z948⟩,⟨(R u108 Z2163 108),(R Z5963 u68 68),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3012,(R Z6742 u68 68),Z3012,Z3012⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4126 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1254,Z5174,Z1254,Z1254⟩,⟨(R u38 Z2357 38),Z6110,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u94 Z3210 94),(R Z6999 u98 98),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z579,Z4356,Z579,Z579⟩,⟨(R u94 Z1478 94),(R (R (R Z5336 u26 26) u86 86) u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2538 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R (R Z7209 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z735 15),Z4664,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1929 38),(R (R Z5571 u26 26) u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6540 u98 98),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3615,(R (R (R Z7533 u24 24) u88 88) u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3876,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z974,(R Z4949 u86 86),Z974,Z974⟩,⟨(R u108 Z2219 108),(R Z6000 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3056 127),(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R Z5203 u86 86),Z1364,Z1364⟩,⟨Z2380,Z6155,Z2380,Z2380⟩,⟨(R u63 Z3234 63),Z7047,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4410 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z5396 u86 86),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2576 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3399,(R Z7290 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z757 79),Z4724,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2001 u40 40),Z5601,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2847 127),(R Z6579 u99 99),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3661,(R (R (R Z7565 u24 24) u88 88) u116 116),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R Z7648 u98 98),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),Z4740,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2019,Z5728,Z2019,Z2019⟩,⟨Z2859,(R (R Z6591 u99 99) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),Z3882,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z985,(R (R Z4972 u26 26) u90 90),Z985,Z985⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6015 u68 68),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3068,(R Z6827 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z459,Z4204,Z459,Z459⟩,⟨Z1375,Z5211,Z1375,Z1375⟩,⟨(R Z2395 u102 102),Z6164,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3241 63),Z7062,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4420 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5402 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R (R (R Z7311 u24 24) u88 88) u99 99),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7746 u98 98),(R u65 Z32 65)⟩,⟨(R u79 Z794 79),Z4781,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2087,Z5828,Z2087,Z2087⟩,⟨(R u49 Z2930 49),(R Z6663 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4006,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1048,Z5055,Z1048,Z1048⟩,⟨Z2295,(R (R Z6046 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6900,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z503,Z4252,Z503,Z503⟩,⟨Z1403,Z5261,Z1403,Z1403⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6200 u99 99),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3262 127),(R (R Z7128 u98 98) u99 99),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z693,Z4500,Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5514 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,Z6434,Z2700,Z2700⟩,⟨Z3493,(R (R (R Z7408 u24 24) u88 88) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3793,(R Z7805 u116 116),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R Z912 u86 86) u90 90),Z4852,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z2136,Z5903,Z2136,Z2136⟩,⟨(R Z2987 u26 26),(R Z6715 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4080,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1168,(R (R Z5109 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2345,Z6087,Z2345,Z2345⟩,⟨Z3177,(R (R Z6958 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z544 79),(R Z4298 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1440,(R (R (R Z5313 u26 26) u86 86) u90 90),Z1440,Z1440⟩,⟨(R u113 Z2527 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),Z7169,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4552,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u38 Z1879 38),(R (R Z5540 u26 26) u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2757,Z6479,Z2757,Z2757⟩,⟨Z3572,(R (R Z7508 u24 24) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3854,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z953,Z4918,Z953,Z953⟩,⟨Z2172,(R (R (R Z5976 u24 24) u68 68) u88 88),Z2172,Z2172⟩,⟨(R Z3017 u90 90),(R (R Z6754 u68 68) u98 98),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u1 Z408 1),Z4144,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1280,Z5188,Z1280,Z1280⟩,⟨(R u38 Z2362 38),Z6124,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3215,Z7012,Z3215,Z3215⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4377 u26 26) u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 Z1483 94),(R Z5344 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2543 49),Z6346,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3335,(R Z7235 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z744 79),Z4692,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1934 38),(R (R Z5577 u26 26) u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2808 63),(R Z6556 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3620,(R (R Z7542 u24 24) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,Z7663,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4749,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5735,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6598 u99 99),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z255,(R (R Z3918 u26 26) u90 90),Z255,Z255⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z4977 u26 26) u90 90),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R u108 Z2275 108),(R Z6023 u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3092 u44 44),(R (R Z6846 u68 68) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z472,Z4222,Z472,Z472⟩,⟨Z1382,(R (R Z5224 u26 26) u90 90),Z1382,Z1382⟩,⟨(R Z2399 u102 102),Z6174,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3249 127),(R (R Z7083 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4440,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5414 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),(R (R Z6394 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3451,(R Z7340 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R Z7758 u98 98),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4788 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2105,Z5848,Z2105,Z2105⟩,⟨(R u113 Z2946 113),Z6670,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4024,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1074 u86 86),Z5067,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2326,Z6052,Z2326,Z2326⟩,⟨(R u63 Z3137 63),Z6920,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4259 u26 26) u86 86) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1413,Z5265,Z1413,Z1413⟩,⟨(R (R Z2479 u40 40) u44 44),Z6211,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3266 63),(R (R Z7134 u98 98) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4524,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z1729 38),(R (R Z5520 u26 26) u90 90),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2719 49),Z6443,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3500,Z7485,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,Z7813,(R u1 Z100 1)⟩,⟨Z922,Z4885,Z922,Z922⟩,⟨Z2144,(R Z5954 u68 68),Z2144,Z2144⟩,⟨Z2992,(R Z6723 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z349,Z4100,Z349,Z349⟩,⟨(R Z1177 u88 88),(R (R Z5114 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u38 Z2350 38),Z6094,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3198,(R Z6979 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4315 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1444 u90 90),(R (R (R Z5327 u26 26) u86 86) u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2531 113),(R Z6260 u99 99),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),(R Z7185 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z719,Z4634,Z719,Z719⟩,⟨Z1891,(R (R Z5564 u26 26) u90 90),Z1891,Z1891⟩,⟨(R u38 Z2769 38),Z6488,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3587,(R (R (R (R Z7522 u24 24) u88 88) u98 98) u99 99),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3863,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z965,Z4926,Z965,Z965⟩,⟨Z2181,(R (R Z5990 u68 68) u98 98),Z2181,Z2181⟩,⟨(R u63 Z3024 63),(R (R Z6776 u68 68) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4160,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1286 u90 90),(R (R (R Z5194 u26 26) u86 86) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2366 38),(R Z6134 u99 99),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u94 Z3219 94),Z7026,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z603,(R (R Z4392 u26 26) u90 90),Z603,Z603⟩,⟨(R u94 Z1530 94),(R Z5365 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2547 49),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3355,(R (R Z7254 u98 98) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z748 79),Z4706,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1944 38),(R (R Z5581 u26 26) u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2820 63),(R Z6563 u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3639,(R (R Z7553 u24 24) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7684,(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z4764,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5748,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u104 Z2888 104),Z6615,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u38 Z263 38),Z3984,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5008,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6030,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3101,(R Z6873 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R Z482 u26 26),Z4232,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1390,(R (R Z5231 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6184,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4460,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1629 u30 30),(R (R Z5429 u26 26) u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2652,(R (R Z6399 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3456,(R Z7366 u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R (R Z7766 u98 98) u116 116),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4813 u26 26) u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2110,Z5863,Z2110,Z2110⟩,⟨(R u113 Z2955 113),Z6695,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4036,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1086,(R (R (R Z5074 u26 26) u86 86) u90 90),Z1086,Z1086⟩,⟨Z2330,(R Z6064 u98 98),Z2330,Z2330⟩,⟨(R u127 Z3153 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4270 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1426,Z5295,Z1426,Z1426⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6220,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 Z3270 63),Z7146,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4534,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1784,(R (R Z5529 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2733 113),(R Z6455 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3527,(R (R Z7497 u24 24) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3829,Z7839,(R (R Z139 u68 68) u99 99)⟩,⟨Z935,Z4894,Z935,Z935⟩,⟨Z2154,(R Z5959 u68 68),Z2154,Z2154⟩,⟨Z3003,(R (R (R Z6734 u24 24) u68 68) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4120,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1235,Z5168,Z1235,Z1235⟩,⟨Z2354,Z6100,Z2354,Z2354⟩,⟨(R Z3203 u30 30),(R Z6995 u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z565,Z4344,Z565,Z565⟩,⟨Z1464,(R (R (R Z5333 u26 26) u86 86) u90 90),Z1464,Z1464⟩,⟨(R u113 Z2535 113),(R Z6284 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R (R (R Z7205 u24 24) u88 88) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),Z4648,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1920 u102 102),(R (R Z5568 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2790,(R (R Z6535 u98 98) u99 99),Z2790,Z2790⟩,⟨Z3596,(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3873,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z970,(R Z4941 u86 86),Z970,Z970⟩,⟨(R Z2212 u44 44),(R (R Z5995 u68 68) u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3049 127),(R (R (R (R Z6796 u24 24) u68 68) u88 88) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4172,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R Z5200 u86 86),Z1356,Z1356⟩,⟨Z2375,Z6140,Z2375,Z2375⟩,⟨(R u94 Z3223 94),Z7036,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4404 u26 26) u90 90),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5372 u86 86),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u49 Z2551 49),(R (R (R Z6368 u24 24) u88 88) u99 99),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3393,Z7270,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z752 79),Z4716,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,(R (R Z5585 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u127 Z2840 127),(R Z6571 u99 99),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3647,(R (R Z7562 u24 24) u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R (R Z7735 u98 98) u99 99),(R u65 Z28 65)⟩,⟨(R u79 Z790 79),Z4773,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5752,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u49 Z2920 49),Z6628,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z284,(R (R Z3996 u26 26) u90 90),Z284,Z284⟩,⟨Z1031,Z5034,Z1031,Z1031⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6035,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3113 108),(R Z6892 u99 99),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z486,Z4240,Z486,Z486⟩,⟨Z1399,Z5240,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6195 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z678,Z4482,Z678,Z678⟩,⟨(R Z1657 u88 88),Z5484,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2670 u36 36),(R Z6412 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3465,(R (R Z7399 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R Z7785 u99 99),(R u1 Z45 1)⟩,⟨(R Z888 u26 26),(R (R Z4822 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2131,Z5872,Z2131,Z2131⟩,⟨Z2965,Z6710,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z4054,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1129,(R (R Z5088 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2341,Z6071,Z2341,Z2341⟩,⟨(R u127 Z3164 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4288 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1430,Z5307,Z1430,Z1430⟩,⟨(R u49 Z2515 49),Z6227,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),Z7159,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z710,Z4544,Z710,Z710⟩,⟨(R Z1789 u36 36),(R (R Z5536 u26 26) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6460 u99 99),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3538,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3842,(R Z7852 u116 116),(R Z163 u36 36)⟩,⟨Z949,(R (R Z4907 u26 26) u90 90),Z949,Z949⟩,⟨(R u108 Z2165 108),(R Z5964 u68 68),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3013 u90 90),(R Z6747 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u104 Z383 104),Z4132,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1259 u26 26),Z5177,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2358,(R (R Z6114 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3211,(R Z7000 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R Z587 u44 44),Z4360,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1479 94),(R (R (R Z5337 u26 26) u86 86) u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2539 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,(R (R Z7211 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z739 15),Z4672,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u38 Z1930 38),(R (R Z5572 u26 26) u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6546 u98 98),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3616,(R (R (R Z7535 u24 24) u88 88) u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z978,(R Z4951 u86 86),Z978,Z978⟩,⟨(R u108 Z2225 108),(R Z6006 u68 68),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3057 127),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4190 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R Z5204 u86 86),Z1366,Z1366⟩,⟨Z2381,(R Z6158 u116 116),Z2381,Z2381⟩,⟨(R u63 Z3235 63),(R Z7050 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4412 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,(R Z5398 u86 86),Z1553,Z1553⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6379 u24 24) u88 88),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3412,(R Z7291 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z758,Z4733,Z758,Z758⟩,⟨(R Z2002 u40 40),Z5604,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),(R Z6580 u99 99),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3671,(R (R Z7566 u24 24) u88 88),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32728 ok32728)
