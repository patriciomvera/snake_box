import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s39217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 864791194952532022) (lf 1318945) (lf 1318945)) (node (lf 1044945627757707400) (lf 9150666008041444212760) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255266859) (lf 103363488743436) (lf 8255266859) (lf 8255266859))) (node (node (lf 9731907719) (lf 3260747) (lf 9731907719) (lf 9731907719)) (node (lf 59927477723149) (lf 1117004868713644108) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071970524325265550) (lf 8043591159733843034158) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1657395039200723048) (lf 120956211920916) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10035172900632860393480) (lf 3187075) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 7527082309176361648144) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 9150566944242804670516) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880247) (lf 127555295051826) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026202252887867526) (lf 1008913529116033048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1441222253865304096) (lf 7084360455804573614104) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 7315726437) (lf 9150593976835685220424) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345000124) (lf 8707809066472044118084) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1204363) (lf 3162411) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 981886984287633466) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 981883680853491756) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722662989) (lf 7453367388276404027404) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5033271307) (lf 3359067) (lf 5033271307) (lf 5033271307)) (node (lf 1071952929991475342) (lf 1080981569252753494) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832787653) (lf 9150593962542034059310) (lf 14832787653) (lf 14832787653)) (node (lf 16846332147) (lf 111061815083046) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 119857706909763) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 7600959357463881646096) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 7527172404258653405242) (lf 139103322218715) (lf 139103322218715)) (node (lf 140754200477928) (lf 129755526299716) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 6107127827) (lf 112161125400620) (lf 6107127827) (lf 6107127827)) (node (lf 11953832472922519257092) (lf 7527109335172172431384) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1099008067021611204) (lf 9150566962934502342742) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 140754267586798) (lf 8707854105766852788298) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 565253) (lf 3424567) (lf 565253) (lf 565253)) (node (lf 12282290311) (lf 981891934036115520) (lf 12282290311) (lf 12282290311)) (node (lf 51132458639373) (lf 1116998268757737516) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057823949) (lf 8707809035685718540300) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 24740152582149) (lf 3195235) (lf 24740152582149) (lf 24740152582149)) (node (lf 102816619602099) (lf 1135030264486920288) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761367) (lf 7600923348458071916596) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798452) (lf 103365502009386) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1243022085866012676) (lf 963877532305375248) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 138001260109995) (lf 9150566924451595370512) (lf 138001260109995) (lf 138001260109995)) (node (lf 2072797) (lf 8043699256020504772672) (lf 2072797) (lf 2072797)) (node (lf 16846119099) (lf 134155988795496) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832328845) (lf 878307492130979886) (lf 14832328845) (lf 14832328845)) (node (lf 98531217821732469624815622) (lf 7527172385566955733016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959)) (lf 17249018097))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 102816082649227) (lf 1008916280780783688) (lf 102816082649227) (lf 102816082649227)) (node (lf 1062962225558880396) (lf 1008923970718318636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 7305757411287486660628) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3408241) (lf 3154255887) (lf 3154255887)) (node (lf 64324987412501) (lf 8264825971336519286800) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120967255) (lf 8043699249423435006004) (lf 8120967255) (lf 8120967255)) (node (lf 16443547829) (lf 108863597101106) (lf 16443547829) (lf 16443547829))) (node (node (lf 1482901) (lf 878304192119652376) (lf 1482901) (lf 1482901)) (node (lf 68723570810925) (lf 1008889885857513496) (lf 68723570810925) (lf 68723570810925)) (node (lf 13060808272824844976194) (lf 8855355999663247949896) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 139105067245789) (lf 129754989428796) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990895282450497676) (lf 864790095440904244) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4899528773) (lf 8265069170114444247064) (lf 4899528773) (lf 4899528773)) (node (lf 16712016103) (lf 115457848393736) (lf 16712016103) (lf 16712016103)) (lf 3482023)))) (node (node (node (node (lf 155655) (lf 3522847) (lf 155655) (lf 155655)) (node (lf 4362346513) (lf 963877534855512118) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 864786790262095916) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 120955675049996) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004103) (lf 3490125) (lf 13490004103) (lf 13490004103)) (node (lf 1360112928808026126) (lf 963883580894396494) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12470512453668972421186) (lf 9297969756748374245422) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16175194345) (lf 8707854076080038838292) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971768328) (lf 3416479) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1396146124410372118) (lf 8264952072126085890064) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 990912328639266970) (lf 9298167918430513791028) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 9150697582724241866934) (lf 8707854092572713254962) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 18143619751945) (lf 1134996726496591896) (lf 18143619751945) (lf 18143619751945)) (node (lf 17248559293) (lf 7896017195049270280216) (lf 17248559293) (lf 17248559293)) (node (lf 7852630117) (lf 9298276015816687157320) (lf 7852630117) (lf 7852630117)) (node (lf 1056891) (lf 111063962566726) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597587) (lf 3375405) (lf 1597587) (lf 1597587)) (node (lf 160535408902148) (lf 1116994973108994106) (lf 160535408902148) (lf 160535408902148)) (node (lf 8043708269824413548682) (lf 1135006070465789996) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129722466349) (lf 8707745985290935238668) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9597722763) (lf 3244381) (lf 9597722763) (lf 9597722763)) (node (lf 12953444497) (lf 1135024766928781398) (lf 12953444497) (lf 12953444497)) (node (lf 14161584277) (lf 9150404814656219037748) (lf 14161584277) (lf 14161584277)) (node (lf 16577880243) (lf 134151559610406) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 684626312694005776) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 8855337954478412857360) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810651) (lf 9298059835337991585850) (lf 1810651) (lf 1810651)) (node (lf 8389615675) (lf 120959835799626) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269899) (lf 117660831105068) (lf 1269899) (lf 1269899)) (node (lf 13758963909) (lf 8855274908481676066840) (lf 13758963909) (lf 13758963909)) (node (lf 7047274567) (lf 9150666042126304673878) (lf 7047274567) (lf 7047274567)) (node (lf 8658067553) (lf 127558113624156) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 10000375941) (lf 10000375941)) (node (lf 1908903) (lf 1080969474624847936) (lf 1908903) (lf 1908903)) (node (lf 12249124504285601103884) (lf 963880277192015916) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1135039063399416036) (lf 93468420816916) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887797121270329483268) (lf 3342691) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 102816619585683) (lf 1135043458626453624) (lf 102816619585683) (lf 102816619585683)) (node (lf 5839052823) (lf 8855301945472603127860) (lf 5839052823) (lf 5839052823)) (node (lf 136905641320629) (lf 7748515309948968140842) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10268876947) (lf 1080953530431176720) (lf 10268876947) (lf 10268876947)) (node (lf 1126003273486385306) (lf 9150666003643397701648) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1585337444088905760) (lf 9298077853035035983936) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 68727732019261) (lf 107764756545596) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14832378005) (lf 927837191689322542) (lf 14832378005) (lf 14832378005)) (node (lf 127008023060679) (lf 8265042148516679974936) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 97865662087176) (lf 66528037642341) (lf 66528037642341)) (lf 17248952513))) (node (node (node (lf 13355901063) (lf 3260741) (lf 13355901063) (lf 13355901063)) (node (lf 837765199679471754) (lf 1135017068199903304) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 1117012562409111596) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 7305793440084505690132) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 3506545) (lf 9731956871) (lf 9731956871)) (node (lf 11363716799950764785684) (lf 783705503087034384) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120885273) (lf 9298077846437966217268) (lf 8120885273) (lf 8120885273)) (node (lf 8121147479) (lf 127555295051826) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 900827138058944536) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472891) (lf 6641611576436974796824) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876163) (lf 8265069196502723313736) (lf 1876163) (lf 1876163)) (node (lf 139105067049149) (lf 8707854098070271393852) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270351) (lf 963877534721294388) (lf 270351) (lf 270351)) (node (lf 4899528713) (lf 8043744270026546003992) (lf 4899528713) (lf 4899528713)) (node (lf 136904835899593) (lf 134149546344456) (lf 136904835899593) (lf 136904835899593)) (lf 3293449)))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 1319057) (lf 1135007172595253302) (lf 1319057) (lf 1319057)) (node (lf 99739700883462732043010058) (lf 1080959575597105196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 7231970430594467725324) (lf 16846250187) (lf 16846250187))) (node (node (lf 13490004101) (lf 3490127) (lf 13490004101) (lf 13490004101)) (node (lf 11745452199) (lf 1008919579315667022) (lf 11745452199) (lf 11745452199)) (node (lf 16309215443) (lf 8855337970971087274030) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837160) (lf 97867675353126) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731940489) (lf 3359103) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 7379535378184181071888) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 7527136373262611120182) (lf 1810525) (lf 1810525)) (node (lf 8121131113) (lf 127555966140476) (lf 8121131113) (lf 8121131113))) (node (node (lf 720660063086346376) (lf 98960543219756) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 614467) (lf 9150395792063801491480) (lf 614467) (lf 614467)) (node (lf 958565) (lf 8265105227498765598796) (lf 958565) (lf 958565)) (node (lf 974959) (lf 129755660517446) (lf 974959) (lf 974959)))) (node (node (node (lf 1409359877) (lf 3408175) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199943) (lf 900827140743299136) (lf 30239724199943) (lf 30239724199943)) (node (lf 1679437) (lf 1080966172666970156) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 111060070252556) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 3375457) (lf 11476787339) (lf 11476787339)) (node (lf 1974465) (lf 1117012565295038554) (lf 1974465) (lf 1974465)) (node (lf 16443482261) (lf 7600896326860307644468) (lf 16443482261) (lf 16443482261)) (node (lf 9224480056519836713138) (lf 103365502009386) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 819744752043212816) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446215706) (lf 8043699229632225706000) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101305037) (lf 7896107289032050409536) (lf 15101305037) (lf 15101305037)) (node (lf 16980599027) (lf 1802332) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 131952334995500) (lf 14698111123) (lf 14698111123)) (node (lf 15369609413) (lf 7527136356769936703512) (lf 15369609413) (lf 15369609413)) (node (lf 16040927463) (lf 9298240000213807661152) (lf 16040927463) (lf 16040927463)) (node (lf 8658034753) (lf 134155988795496) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1105927) (lf 3277117) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1135012670153392192) (lf 1400875) (lf 1400875)) (node (lf 130306960629963) (lf 1135017065582231596) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399366860) (lf 7748434233061047418900) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 9731940485) (lf 3342697) (lf 9731940485) (lf 9731940485)) (node (lf 8929061901273753084066) (lf 6715299469142098378768) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116164759) (lf 7600959377255090946100) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028069) (lf 120957688315946) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268876933) (lf 83567380365336) (lf 10268876933) (lf 10268876933)) (node (lf 35738222026797) (lf 819738698689380376) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589652128) (lf 9298140903429819285568) (lf 140752589652128) (lf 140752589652128)) (node (lf 68726792364093) (lf 108864268189756) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12684796045) (lf 1008901984982138926) (lf 12684796045) (lf 12684796045)) (node (lf 127007486173319) (lf 7600977376260437671960) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196226605860044900) (lf 120955406614536) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 3211591) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 963882481382768716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1504262753983447054) (lf 1135030259721961516) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16040714415) (lf 8560172037099036901396) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 3228021) (lf 13892706443) (lf 13892706443)) (node (lf 134702859460757) (lf 1008885487811002384) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120770585) (lf 9150512901047276126260) (lf 8120770585) (lf 8120770585)) (node (lf 7986798647) (lf 103366038880306) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268893319) (lf 927831143637172248) (lf 10268893319) (lf 10268893319)) (node (lf 12953559221) (lf 7600842268271616311320) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 8265105225299742343240) (lf 1892547) (lf 1892547)) (node (lf 141304224653533) (lf 111063828348996) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1288047087359016974) (lf 1080962877555081268) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 57729259970569) (lf 9298122867041077215256) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712081641) (lf 6936741460621285212172) (lf 16712081641) (lf 16712081641)) (lf 3326221)))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 15100813465) (lf 918836589504331834) (lf 15100813465) (lf 15100813465)) (node (lf 129206509478091) (lf 864790088797028396) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941613) (lf 7748479264659274694668) (lf 1941613) (lf 1941613))) (node (node (lf 13490135177) (lf 3293523) (lf 13490135177) (lf 13490135177)) (node (lf 16040452263) (lf 1135020366734786638) (lf 16040452263) (lf 16040452263)) (node (lf 16309182611) (lf 9150512897748741242926) (lf 16309182611) (lf 16309182611)) (node (lf 7986896947) (lf 103365233573926) (lf 7986896947) (lf 7986896947))) (node (node (lf 1204243) (lf 3506559) (lf 1204243) (lf 1204243)) (node (lf 135252212596902) (lf 8043645186436697161744) (lf 135252212596902) (lf 135252212596902)) (node (lf 68725987057741) (lf 8265060179407863906358) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153058410315284712) (lf 111063828348996) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 87971199107208) (lf 105564055535660) (lf 87971199107208) (lf 87971199107208)) (node (lf 1663171) (lf 8264961083723387158552) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 9150593979034708475980) (lf 15638241477) (lf 15638241477)) (node (lf 2105583) (lf 127556905664586) (lf 2105583) (lf 2105583)))) (node (node (node (lf 106501) (lf 3375413) (lf 106501) (lf 106501)) (node (lf 1324114369164140550) (lf 927848738507571264) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 59929625469003) (lf 927847081589604396) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091627) (lf 120955675049996) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 3490145) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 1080987068958376032) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184259220) (lf 9150422829054728552500) (lf 134155184259220) (lf 134155184259220)) (node (lf 68727329300533) (lf 120957688315946) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10182836929063844724740) (lf 900809545336029200) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916399583387) (lf 9150512881256066826256) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305037) (lf 9150485886046581620800) (lf 15101305037) (lf 15101305037)) (node (lf 16846315739) (lf 129756465823826) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094669) (lf 810743601377476654) (lf 10403094669) (lf 10403094669)) (node (lf 47834058006599) (lf 8265006119719660945432) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 7231754255613330292744) (lf 16040911047) (lf 16040911047)) (lf 17249050873))) (node (node (node (lf 4765048839) (lf 3440961) (lf 4765048839) (lf 4765048839)) (node (lf 58827831894059) (lf 927851485340483656) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 1117004865827602476) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 1212436) (lf 7584211023) (lf 7584211023))) (node (node (lf 918813498284261508) (lf 3309933) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 7526956208386795044880) (lf 1482805) (lf 1482805)) (node (lf 135254360342678) (lf 8855337974269622157364) (lf 135254360342678) (lf 135254360342678)) (node (lf 16712114357) (lf 8707809052178392956970) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268876933) (lf 878300893584719896) (lf 10268876933) (lf 10268876933)) (node (lf 68723570860077) (lf 918817891967926296) (lf 68723570860077) (lf 68723570860077)) (node (lf 942181) (lf 7600977402648716738632) (lf 942181) (lf 942181)) (node (lf 114852675792889672121417788) (lf 8117477222917199183932) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 846764701211852940) (lf 1116999921649516590) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8486430125394151096454) (lf 8855355973274968883224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860028488) (lf 7305793433487435923464) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3293443))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403964941) (lf 1008918477656555596) (lf 59926403964941) (lf 59926403964941)) (node (lf 130855776895174) (lf 7084360467899201519662) (lf 130855776895174) (lf 130855776895174)) (node (lf 13577380161132323242088) (lf 111060607123476) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3277175) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134152566751380) (lf 9150368766067990708240) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133398212635) (lf 9150548929844295155764) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130791) (lf 9002902918560800620594) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 981874339165716504) (lf 14429642899) (lf 14429642899)) (node (lf 1135012671898730676) (lf 8855220865286147522584) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1925283) (lf 8855419050058031251528) (lf 1925283) (lf 1925283)) (node (lf 139104664395965) (lf 120959433146436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269911) (lf 1135006073083625524) (lf 1269911) (lf 1269911)) (node (lf 128106595147913) (lf 9298140881439586730008) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 7748398199865981878284) (lf 1925227) (lf 1925227)) (lf 3522833))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 90117) (lf 90117)) (node (lf 2214797329) (lf 918841538581725238) (lf 2214797329) (lf 2214797329)) (node (lf 1044945627757707400) (lf 9298239960631389061144) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 107761535320076) (lf 7181262891) (lf 7181262891))) (node (node (lf 110510650499207) (lf 3293515) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068532865973856059404) (lf 1117004870861127756) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728595) (lf 8264952088618760306734) (lf 1728595) (lf 1728595)) (node (lf 1657395039200706664) (lf 127553281785876) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224988445433233416) (lf 3219847) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 7600869285471334072336) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 9298140896832749518900) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781975) (lf 129754318340146) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1080953530968047640) (lf 1253401) (lf 1253401)) (node (lf 1441222253865304096) (lf 7379508360984463310872) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 7852597349) (lf 9298167929425630068808) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513899808129212) (lf 8707854102468317904964) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335435) (lf 3195179) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 1008908582051905594) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 1008905279020367916) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722662957) (lf 107761535320076) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 2885804043) (lf 3391835) (lf 2885804043) (lf 2885804043)) (node (lf 1581231) (lf 1080981571400237142) (lf 1581231) (lf 1581231)) (node (lf 16443482323) (lf 9150666020136072118318) (lf 16443482323) (lf 16443482323)) (node (lf 16443662547) (lf 115459861659686) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 123156241842243) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 7896107262643771342864) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305051) (lf 8265042167208377647162) (lf 15101305051) (lf 15101305051)) (node (lf 140754200461544) (lf 134153572876356) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 3959644171) (lf 112163272884268) (lf 3959644171) (lf 3959644171)) (node (lf 97926681079912863791333380) (lf 7600896311467144855576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 8855446079352376918102) (lf 1892455) (lf 1892455)) (node (lf 2105473) (lf 120960372670546) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 1008911880586788928) (lf 15503646887) (lf 15503646887)) (node (lf 59928551661581) (lf 1135012667535654956) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 8707854071681992327180) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42334217707533) (lf 3228003) (lf 42334217707533) (lf 42334217707533)) (node (lf 100617462112403) (lf 1117024659922944112) (lf 100617462112403) (lf 100617462112403)) (node (lf 5839151175) (lf 7896071253637961613364) (lf 5839151175) (lf 5839151175)) (node (lf 13724936103172250566708) (lf 8117414162626811232298) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1243022086067363844) (lf 981874338628845584) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 846779546229620890) (lf 9298140877041540218896) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16980353229) (lf 8265060184905422045248) (lf 16980353229) (lf 16980353229)) (node (lf 9298289549712696230074) (lf 134156257230956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14832607387) (lf 900815593925050414) (lf 14832607387) (lf 14832607387)) (node (lf 118211393167559) (lf 7600959361861928157208) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266164902) (lf 91268592222216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 17249018081))) (node (node (node (lf 11208351879) (lf 3178821) (lf 11208351879) (lf 11208351879)) (node (lf 129205167055019) (lf 1080973872671359048) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970472097464460) (lf 1080981565829988396) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194347) (lf 103364025614356) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3441009) (lf 5301739535) (lf 5301739535)) (node (lf 4094074901) (lf 8855121781696298680336) (lf 4094074901) (lf 4094074901)) (node (lf 6510272537) (lf 8265060178308352278580) (lf 6510272537) (lf 6510272537)) (node (lf 9298276040563618513076) (lf 1458226) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12147925125) (lf 864780748853870616) (lf 12147925125) (lf 12147925125)) (node (lf 11658900736126696718380) (lf 1080947480969183256) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1892581) (lf 9150503904843137646664) (lf 1892581) (lf 1892581)) (node (lf 139105067245757) (lf 134153036005436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 990895282853150860) (lf 900827139937992756) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 57729259987013) (lf 8855364980474223640600) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 120955406614536) (lf 15638257865) (lf 15638257865)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 3178789) (lf 155659) (lf 155659)) (node (lf 6509830161) (lf 1008906383028650038) (lf 6509830161) (lf 6509830161)) (node (lf 50033081294923) (lf 900815587817930796) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726059) (lf 127552744914956) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731907717) (lf 3359055) (lf 9731907717) (lf 9731907717)) (node (lf 1360147563759878158) (lf 963883583041880142) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 12470512451469747699730) (lf 9150422825756193669166) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16175177961) (lf 93469628776486) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956877) (lf 3441021) (lf 9731956877) (lf 9731956877)) (node (lf 1396180759362289702) (lf 8855247882485865283600) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1126020867820241050) (lf 9150666023434607001652) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2039929) (lf 107764756545596) (lf 2039929) (lf 2039929))) (node (node (lf 1677893641) (lf 1135014318682636312) (lf 1677893641) (lf 1677893641)) (node (lf 140750441906336) (lf 8043591147639215128600) (lf 140750441906336) (lf 140750441906336)) (node (lf 7315693637) (lf 7896134317226884448332) (lf 7315693637) (lf 7315693637)) (node (lf 1056879) (lf 8707773038774536716358) (lf 1056879) (lf 1056879)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 160535408967684) (lf 1116999922454822970) (lf 160535408967684) (lf 160535408967684)) (node (lf 8634004080183119200394) (lf 1080963973643681836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 7453376395475658784780) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10403029131) (lf 3277149) (lf 10403029131) (lf 10403029131)) (node (lf 16174817455) (lf 1008926174237950042) (lf 16174817455) (lf 16174817455)) (node (lf 16443400341) (lf 7084387492795500675124) (lf 16443400341) (lf 16443400341)) (node (lf 16846315731) (lf 97867943788586) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 89619861700624) (lf 12013723795) (lf 12013723795)) (node (lf 67623924949035) (lf 9150485859658302554128) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766861) (lf 9150593969139103825978) (lf 139103053766861) (lf 139103053766861)) (node (lf 8255332443) (lf 129755928952906) (lf 8255332443) (lf 8255332443))) (node (node (lf 1532059) (lf 119857706909740) (lf 1532059) (lf 1532059)) (node (lf 112713432342661) (lf 9150422813661565763608) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 9298276023513268551766) (lf 7047274535) (lf 7047274535)) (node (lf 8658067521) (lf 129757136912476) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 13221601413) (lf 13221601413)) (node (lf 15637733513) (lf 1080971125838446656) (lf 15637733513) (lf 15637733513)) (node (lf 121509793849541) (lf 1008916274136809516) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080994218402152652) (lf 6936777493816350752788) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731940491) (lf 3178857) (lf 9731940491) (lf 9731940491)) (node (lf 133603213631667) (lf 684626311150501904) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104419007622332438) (lf 9150449850652492824628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549875) (lf 8707755008982864412714) (lf 16980549875) (lf 16980549875))) (node (node (lf 12147925139) (lf 1116982327450206224) (lf 12147925139) (lf 12147925139)) (node (lf 1126002723126591642) (lf 9298275985030361579536) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17181712604) (lf 8265105220901695832128) (lf 17181712604) (lf 17181712604)) (node (lf 68727329366109) (lf 7748515319844572790844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12684894349) (lf 963865988708352046) (lf 12684894349) (lf 12684894349)) (node (lf 118210990497927) (lf 8855337958876459368472) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129454227529) (lf 103363220307976) (lf 62129454227529) (lf 62129454227529)) (lf 17248821441))) (node (node (node (lf 13356032135) (lf 3293509) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064422562) (lf 1135017065582231619) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1504262753983479878) (lf 1135026961187029036) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16040943791) (lf 7453367392674450538516) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 3539313) (lf 11745239183) (lf 11745239183)) (node (lf 103915996995733) (lf 810727101253910544) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120967241) (lf 8043708256622689763380) (lf 8120967241) (lf 8120967241)) (node (lf 8121147447) (lf 129754318340146) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 918823944382414872) (lf 3691175955) (lf 3691175955)) (node (lf 12685107381) (lf 7084333434206809341976) (lf 12685107381) (lf 12685107381)) (node (lf 1876131) (lf 8855365006862502707272) (lf 1876131) (lf 1876131)) (node (lf 141304224719085) (lf 7453376426261984362564) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221207) (lf 981883685752750132) (lf 221207) (lf 221207)) (node (lf 57729259986953) (lf 8265105198911463276568) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016101) (lf 7231790286609372577804) (lf 16712016101) (lf 16712016101)) (lf 3326217)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 1581217) (lf 864793393975787578) (lf 1581217) (lf 1581217)) (node (lf 99740291233316286277107722) (lf 1116988373152940076) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 7305757406889440149516) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268844169) (lf 3539279) (lf 10268844169) (lf 10268844169)) (node (lf 11745452175) (lf 1080977171206242382) (lf 11745452175) (lf 11745452175)) (node (lf 14430134419) (lf 9150485876150976970798) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 1359910) (lf 1990771) (lf 1990771))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418983) (lf 9150422809263519252496) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817037) (lf 8855337975369133785142) (lf 53332555817037) (lf 53332555817037)) (node (lf 13872528070710259515496) (lf 129754989428796) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 720660063086346376) (lf 107214463729708) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 680003) (lf 9297969744653746339864) (lf 680003) (lf 680003)) (node (lf 827461) (lf 9150548943038434689100) (lf 827461) (lf 827461)) (node (lf 1720445434587955310) (lf 134153707094086) (lf 1720445434587955310) (lf 1720445434587955310)))) (node (node (node (lf 73733) (lf 3457327) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 918839888039215168) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688581) (lf 1135009369000722476) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016824881924623630434348) (lf 7748542315054057996300) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13624270987) (lf 3408225) (lf 13624270987) (lf 13624270987)) (node (lf 1974417) (lf 1117012567442522202) (lf 1974417) (lf 1974417)) (node (lf 16443285653) (lf 8043618184630142189620) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 107763548586026) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 837759150552727568) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 8265060158517142978576) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980386013) (lf 8043681241621995257920) (lf 16980386013) (lf 16980386013)) (node (lf 16980599019) (lf 1900648) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 136350381572140) (lf 12550627467) (lf 12550627467)) (node (lf 13758931077) (lf 7600923333064909127704) (lf 13758931077) (lf 13758931077)) (node (lf 16577798375) (lf 9298276029010826690656) (lf 16577798375) (lf 16577798375)) (node (lf 8657969249) (lf 134156257230956) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 32438747504683) (lf 1135014321366990912) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871693) (lf 963882476215304236) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 9002812830075578630164) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 3178861) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929043885775664726162) (lf 6862873421732043227152) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 7896107282434980642868) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980582645) (lf 127554758180906) (lf 16980582645) (lf 16980582645))) (node (node (lf 12147957909) (lf 107212584615960) (lf 12147957909) (lf 12147957909)) (node (lf 68723839311931) (lf 837753097467297816) (lf 68723839311931) (lf 68723839311931)) (node (lf 17181712544) (lf 8855446067257749012544) (lf 17181712544) (lf 17181712544)) (node (lf 114852675792889672658419804) (lf 8117459208518689669180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832279693) (lf 1008913530592428078) (lf 14832279693) (lf 14832279693)) (node (lf 127008023044231) (lf 7896125281440327368728) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282160193960349040712) (lf 129751499767816) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195139))) (node (node (node (lf 13745036271621) (lf 3227975) (lf 13745036271621) (lf 13745036271621)) (node (lf 4094009387) (lf 963882483530252364) (lf 4094009387) (lf 4094009387)) (node (lf 131405532717255) (lf 1117024657037197356) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 8707745989688981749780) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 3277173) (lf 11745222791) (lf 11745222791)) (node (lf 103366241173652) (lf 1080943082922672144) (lf 103366241173652) (lf 103366241173652)) (node (lf 1549304248285069336) (lf 9298086853637220974644) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 7986667575) (lf 8117414167024857743410) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282175639) (lf 927848735823216664) (lf 12282175639) (lf 12282175639)) (node (lf 139101174472885) (lf 7895990173451506008088) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892515) (lf 8855401035659521736776) (lf 1892515) (lf 1892515)) (node (lf 141304224653501) (lf 7748542345840383574084) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319067) (lf 1116991674574110772) (lf 1319067) (lf 1319067)) (node (lf 7047028745) (lf 8265123213309972791320) (lf 7047028745) (lf 7047028745)) (node (lf 16175145161) (lf 7231889365801174908940) (lf 16175145161) (lf 16175145161)) (lf 3375377)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 15100813457) (lf 918841538850160698) (lf 15100813457) (lf 15100813457)) (node (lf 113813212455051) (lf 900818886352863276) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930667) (lf 8117414146134136815628) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7379382255801213173892) (lf 3424599) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452239) (lf 981902379597906006) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 8265105211006091182126) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 8117414160427787976742) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (node (lf 135252212596886) (lf 8265006115321614434320) (lf 135252212596886) (lf 135252212596886)) (node (lf 1567320846287716428) (lf 8855401025763917086774) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 1153058410315284712) (lf 1605700) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 87971199090824) (lf 107215269134380) (lf 87971199090824) (lf 87971199090824)) (node (lf 1728707) (lf 8855256894083166552088) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 9150666036628746534988) (lf 16443613413) (lf 16443613413)) (node (lf 2056439) (lf 129755928952906) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (node (lf 12282355879) (lf 963875884313002048) (lf 12282355879) (lf 12282355879)) (node (lf 51132458688525) (lf 963875879145439276) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507057873101) (lf 127552744914956) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30240126951443) (lf 1117015863829921888) (lf 30240126951443) (lf 30240126951443)) (node (lf 134154513055892) (lf 9297996781644673400884) (lf 134154513055892) (lf 134154513055892)) (node (lf 13724936103172250681444) (lf 127554758180906) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1243006692703223812) (lf 918823943845543952) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 138001394393259) (lf 8265105194513416765456) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980386013) (lf 9298059838636526469184) (lf 16980386013) (lf 16980386013)) (node (lf 16846315707) (lf 129757136912476) (lf 16846315707) (lf 16846315707))) (node (node (lf 12684845205) (lf 819750800632234030) (lf 12684845205) (lf 12684845205)) (node (lf 56630687948871) (lf 8855301930079440338968) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 76974940848136) (lf 16040911015) (lf 16040911015)) (lf 17249050865))) (node (node (node (lf 9597689991) (lf 3473729) (lf 9597689991) (lf 9597689991)) (node (lf 10994520702001000833034) (lf 963880284506996808) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 130306960629901) (lf 1008919572671741996) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584210991) (lf 127553281785876) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 4094074931) (lf 7600743184681767469072) (lf 4094074931) (lf 4094074931)) (node (lf 135254360244374) (lf 9150485879449511854132) (lf 135254360244374) (lf 135254360244374)) (node (lf 16980549861) (lf 9003001993354556440618) (lf 16980549861) (lf 16980549861))) (node (node (lf 12147957909) (lf 819744752580083736) (lf 12147957909) (lf 12147957909)) (node (lf 35738221977645) (lf 927825091356885016) (lf 35738221977645) (lf 35738221977645)) (node (lf 876647) (lf 7896125307828606435400) (lf 876647) (lf 876647)) (node (lf 114852565098911132447113276) (lf 115461338054716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990879889287708812) (lf 1135002774548742190) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8486466154191170060422) (lf 9150503878454858579992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 107761266884616) (lf 136905372803303) (lf 136905372803303)) (lf 3318163))) (node (node (node (lf 9740205143286557491204) (lf 3162443) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094009357) (lf 1008918479804039244) (lf 4094009357) (lf 4094009357)) (node (lf 113813011087502) (lf 7379508373079091216430) (lf 113813011087502) (lf 113813011087502)) (node (lf 13577380161132323242088) (lf 8117477200926966628372) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 3375481) (lf 1187857) (lf 1187857)) (node (lf 1098981675319574676) (lf 6862999522521609830416) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12765696388745191374874) (lf 9298122882434240004148) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16712130775) (lf 111062620389426) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 981891931351760920) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 9150368770466037219352) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 9150566955237920948296) (lf 1990851) (lf 1990851)) (node (lf 139104127525053) (lf 127556503011396) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269903) (lf 1135006070465912884) (lf 1269903) (lf 1269903)) (node (lf 128106595131529) (lf 8855446045267516456984) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 8117333081340843999244) (lf 7449976939) (lf 7449976939)) (lf 3178773))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 155653) (lf 155653)) (node (lf 4362346521) (lf 927841589735833654) (lf 4362346521) (lf 4362346521)) (node (lf 127556839325832) (lf 9298275989428408090648) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040960235) (lf 108861046964236) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778631) (lf 3342667) (lf 10268778631) (lf 10268778631)) (node (lf 1433647) (lf 1135019267223158860) (lf 1433647) (lf 1433647)) (node (lf 63227757748243) (lf 8855247898978539700270) (lf 63227757748243) (lf 63227757748243)) (node (lf 132507192107241) (lf 129752305074196) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224996691971784716) (lf 3375485) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 65424633258007) (lf 7896017190651223769104) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003407855819) (lf 8855446060660679245876) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577781943) (lf 134152364916786) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 1116982327987077144) (lf 13745439023113) (lf 13745439023113)) (node (lf 175930450911264) (lf 7527082313574408159256) (lf 175930450911264) (lf 175930450911264)) (node (lf 7047258181) (lf 9150666034429723279432) (lf 7047258181) (lf 7047258181)) (node (lf 9335178535360133824700) (lf 8707908145663846449220) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3244331) (lf 1597579) (lf 1597579)) (node (lf 160532187676676) (lf 1008913531397734458) (lf 160532187676676) (lf 160532187676676)) (node (lf 129206509461643) (lf 1080962874132037676) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930637) (lf 7748515293456293724172) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885902347) (lf 3490139) (lf 2885902347) (lf 2885902347)) (node (lf 1433745) (lf 1117010366271782998) (lf 1433745) (lf 1433745)) (node (lf 14832787605) (lf 9298276001523035996206) (lf 14832787605) (lf 14832787605)) (node (lf 16443662515) (lf 120957419880486) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 138549404860483) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487963) (lf 8043681215233716191248) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832853197) (lf 8855337977568157040698) (lf 14832853197) (lf 14832853197)) (node (lf 2056315) (lf 1622086) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 113260637044780) (lf 6107389979) (lf 6107389979)) (node (lf 11953940559313576148996) (lf 8043618169236979400728) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 9150593984532266614870) (lf 7449944167) (lf 7449944167)) (node (lf 8658067577) (lf 127557442535506) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1008911876090257472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468941) (lf 918844280247222316) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104127590605) (lf 91269397528596) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81000834017446539126980612) (lf 3260771) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 133602945179827) (lf 1135039058432458864) (lf 133602945179827) (lf 133602945179827)) (node (lf 7986667603) (lf 8043645206227906461748) (lf 7986667603) (lf 7986667603)) (node (lf 139104933028083) (lf 8707709972986590625834) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268876947) (lf 981891930814890000) (lf 10268876947) (lf 10268876947)) (node (lf 1126003273486450858) (lf 9150593946049359642640) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1843297) (lf 8855355995265201438784) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 7305793462074738245692) (lf 2072701) (lf 2072701))) (node (node (lf 10805747853) (lf 918829992434565166) (lf 10805747853) (lf 10805747853)) (node (lf 127007486189767) (lf 7896107267041817853976) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 93467615510536) (lf 1908841) (lf 1908841)) (lf 17249018049))) (node (node (node (lf 13355835527) (lf 3195205) (lf 13355835527) (lf 13355835527)) (node (lf 129204361715851) (lf 1117002669690388552) (lf 129204361715851) (lf 129204361715851)) (node (lf 8707854107422429315212) (lf 1117010363385823276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 7748479269057321205780) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3457393) (lf 5301985295) (lf 5301985295)) (node (lf 7852236853) (lf 9150269686876188377104) (lf 7852236853) (lf 7852236853)) (node (lf 8120885321) (lf 8855355988668131672116) (lf 8120885321) (lf 8120885321)) (node (lf 2023543) (lf 115460666966066) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 878307490654584856) (lf 1237015) (lf 1237015)) (node (lf 106115557187765) (lf 1116976278525018136) (lf 106115557187765) (lf 106115557187765)) (node (lf 1925349) (lf 9298077857433082495048) (lf 1925349) (lf 1925349)) (node (lf 139105067180253) (lf 8117513251714218213436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270363) (lf 918833290969448500) (lf 270363) (lf 270363)) (node (lf 40136939708425) (lf 9150512885654113337368) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 127552476479496) (lf 136905372803301) (lf 136905372803301)) (lf 3178761)))) (node (node (node (node (lf 9518817189505810874372) (lf 3195173) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 6510092321) (lf 1008913531129298998) (lf 6510092321) (lf 6510092321)) (node (lf 58829979639883) (lf 927837185984806956) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 129751768203276) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268778629) (lf 3408207) (lf 10268778629) (lf 10268778629)) (node (lf 1360147563759845390) (lf 981897979403911246) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12470512453668770955282) (lf 7527136368864564609070) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17248952557) (lf 93469628776486) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956873) (lf 3506557) (lf 9731956873) (lf 9731956873)) (node (lf 1396180759362289686) (lf 9150395787665754980368) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1126020867820175514) (lf 9298239976024551850036) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8121147509) (lf 1540156) (lf 8121147509) (lf 8121147509))) (node (node (lf 84122774184073) (lf 95668450738220) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 8264952076524132401176) (lf 565315) (lf 565315)) (node (lf 893029) (lf 9150512914241415659596) (lf 893029) (lf 893029)) (node (lf 1007735) (lf 115462009143366) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (node (lf 1315106070263595012) (lf 1135009371618508858) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 8634058123378647646346) (lf 864793387331960876) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824881924623630630988) (lf 108861046964236) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476770955) (lf 3342685) (lf 11476770955) (lf 11476770955)) (node (lf 16174669969) (lf 1008926176385433690) (lf 16174669969) (lf 16174669969)) (node (lf 16443482309) (lf 7379535397975390371892) (lf 16443482309) (lf 16443482309)) (node (lf 16846315699) (lf 97867943788586) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 783715955024183312) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446281258) (lf 9298059812248247402512) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14832853197) (lf 7527172407557188288576) (lf 14832853197) (lf 14832853197)) (node (lf 8255332411) (lf 134153975529546) (lf 8255332411) (lf 8255332411))) (node (node (lf 1794203) (lf 123156241842220) (lf 1794203) (lf 1794203)) (node (lf 15369576645) (lf 9297996766251510611992) (lf 15369576645) (lf 15369576645)) (node (lf 7986798631) (lf 9150593986731289870426) (lf 7986798631) (lf 7986798631)) (node (lf 8658034801) (lf 134155183489116) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 13221666949) (lf 13221666949)) (node (lf 1908873) (lf 1116998271643877440) (lf 1908873) (lf 1908873)) (node (lf 130305886871749) (lf 1080973869248479276) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399416012) (lf 7305712375291212873748) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 112709673787531) (lf 3211625) (lf 112709673787531) (lf 112709673787531)) (node (lf 133603213598867) (lf 6420151563962208682000) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116164807) (lf 9298023803242437673012) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576181) (lf 111062083518506) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220755) (lf 1134996725959720976) (lf 1220755) (lf 1220755)) (node (lf 1548349) (lf 783709901133545496) (lf 1548349) (lf 1548349)) (node (lf 15101296800) (lf 9150548936441364922432) (lf 15101296800) (lf 15101296800)) (node (lf 68727329366077) (lf 8117450201319434911804) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14832377997) (lf 963877534318641198) (lf 14832377997) (lf 14832377997)) (node (lf 127008023109831) (lf 9150485864056349065240) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 107761266884616) (lf 66528037642313) (lf 66528037642313)) (lf 9482761497348356702400))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981793255562) (lf 927853684363739212) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1504245711217672206) (lf 1080987063388209196) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16040911055) (lf 107762072190996) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 3424627) (lf 13892722831) (lf 13892722831)) (node (lf 134702859460787) (lf 900799095143497744) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510157849) (lf 8265069185507607035956) (lf 6510157849) (lf 6510157849)) (node (lf 7986896983) (lf 134152364916786) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838921751) (lf 918817891968114712) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021045) (lf 7379481339386699038744) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925351) (lf 9150512912042392404040) (lf 1925351) (lf 1925351)) (node (lf 141304224719069) (lf 108864805060676) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221199) (lf 1008905283517022260) (lf 221199) (lf 221199)) (node (lf 7047028805) (lf 8855401009271242670104) (lf 7047028805) (lf 7047028805)) (node (lf 15638241481) (lf 81373255860236) (lf 15638241481) (lf 15638241481)) (lf 3178765)))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (node (lf 1843361) (lf 878307492936286266) (lf 1843361) (lf 1843361)) (node (lf 99740291233317385788735498) (lf 1135002771930857516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 7453331359479384997900) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187435657) (lf 3162451) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040452267) (lf 1117005968225271886) (lf 16040452267) (lf 16040452267)) (node (lf 16309248211) (lf 9298059828740921819182) (lf 16309248211) (lf 16309248211)) (node (lf 7852679251) (lf 120957419880486) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 3441023) (lf 10805715081) (lf 10805715081)) (node (lf 135801968320663) (lf 7379562399781945344016) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 9298059833138968330294) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554793) (lf 134153036005436) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 87971199107220) (lf 100066497314860) (lf 87971199107220) (lf 87971199107220)) (node (lf 1614019) (lf 7379517368183718068248) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 9298122895628379537484) (lf 15906709733) (lf 15906709733)) (node (lf 2105595) (lf 8707854103567829532742) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 4630585349) (lf 4630585349)) (node (lf 1324087980348203014) (lf 918841539252813888) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 59928551710789) (lf 900825483422728236) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824868412175078228012) (lf 8117477196528920117260) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11476885643) (lf 3440993) (lf 11476885643) (lf 11476885643)) (node (lf 131954281660560) (lf 1135026963804553306) (lf 131954281660560) (lf 131954281660560)) (node (lf 134155184259268) (lf 8264979113515059462196) (lf 134155184259268) (lf 134155184259268)) (node (lf 68727329415221) (lf 111062083518506) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7748434236364146507923) (lf 864780748316999696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 9150503874056812068880) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843421) (lf 8265042170506912530496) (lf 1843421) (lf 1843421)) (node (lf 16980599003) (lf 1933420) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 136352529055788) (lf 14698111115) (lf 14698111115)) (node (lf 8412634141899923931268) (lf 7896071238244798824472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 9298276037806919712880) (lf 15638257863) (lf 15638257863)) (node (lf 8657969217) (lf 9003074078436385194076) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 32438613270539) (lf 918844286085726280) (lf 32438613270539) (lf 32438613270539)) (node (lf 130306960629957) (lf 1008918473160097836) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211051) (lf 103364025614356) (lf 7584211051) (lf 7584211051))) (node (node (lf 13758505101) (lf 3195245) (lf 13758505101) (lf 13758505101)) (node (lf 8929061900174174208146) (lf 7084234350616960499728) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135254360342726) (lf 8043681235024925491252) (lf 135254360342726) (lf 135254360342726)) (node (lf 139104933028021) (lf 129753781469226) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1253525) (lf 783715955561054232) (lf 1253525) (lf 1253525)) (node (lf 33539064504365) (lf 864774695634173976) (lf 33539064504365) (lf 33539064504365)) (node (lf 843877) (lf 9150593972437638709312) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419772) (lf 111063291478076) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14832607381) (lf 1080959579020197934) (lf 14832607381) (lf 14832607381)) (node (lf 8486466157489772093634) (lf 8043699234030272217112) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196222757368004680) (lf 134149546344456) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 3260743) (lf 40133852274697) (lf 40133852274697)) (node (lf 3020251149) (lf 981896879892283468) (lf 3020251149) (lf 3020251149)) (node (lf 113813078204559) (lf 1135039055815114796) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 8560181044298291658772) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 3342709) (lf 13892706439) (lf 13892706439)) (node (lf 134153036538034) (lf 1116971880478507024) (lf 134153036538034) (lf 134153036538034)) (node (lf 51133398278219) (lf 8265105214304626065460) (lf 51133398278219) (lf 51133398278219)) (node (lf 113038991888536552793096246) (lf 9002857882564526833714) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14429659287) (lf 963859940656201752) (lf 14429659287) (lf 14429659287)) (node (lf 16980123837) (lf 8043564126041450856472) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 9150548940839411433544) (lf 1990891) (lf 1990891)) (node (lf 139104664527069) (lf 8117477227315245695044) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319063) (lf 1116991671687995444) (lf 1319063) (lf 1319063)) (node (lf 128106595147973) (lf 8855419023669752184856) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016073) (lf 7453250294686092181516) (lf 16712016073) (lf 16712016073)) (lf 3457297)))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (node (lf 15101075617) (lf 927843788759089210) (lf 15101075617) (lf 15101075617)) (node (lf 129207314784459) (lf 918833285130780716) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722712109) (lf 8707709956493916209164) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1138699) (lf 3178841) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 1008923975214694486) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 9150548926545760272430) (lf 133605092909203) (lf 133605092909203)) (node (lf 111830139851395719213236274) (lf 107763280150566) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3422724115) (lf 10939293740) (lf 3422724115) (lf 3422724115)) (node (lf 135252212498582) (lf 9150449830861283524624) (lf 135252212498582) (lf 135252212498582)) (node (lf 15101305051) (lf 7379562422871689527354) (lf 15101305051) (lf 15101305051)) (node (lf 140754200477940) (lf 120959433146436) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1269787) (lf 109962102112300) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 7084387477402337886232) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 9298239989218691383372) (lf 15906676933) (lf 15906676933)) (node (lf 2056431) (lf 134153975529546) (lf 2056431) (lf 2056431)))) (node (node (node (lf 172037) (lf 3359031) (lf 172037) (lf 172037)) (node (lf 11745419399) (lf 963877535526600768) (lf 11745419399) (lf 11745419399)) (node (lf 59928551710733) (lf 1008911876090232876) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 129751768203276) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 32439284424723) (lf 1117015865977405536) (lf 32439284424723) (lf 32439284424723)) (node (lf 1098999269451923604) (lf 7379562419573154644020) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13724936103172250681396) (lf 129753781469226) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1243022086067363858) (lf 927831143100301328) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 138001394393243) (lf 9150548910053085855760) (lf 138001394393243) (lf 138001394393243)) (node (lf 16980353229) (lf 7600977398250670227520) (lf 16980353229) (lf 16980353229)) (node (lf 16846250203) (lf 134155183489116) (lf 16846250203) (lf 16846250203))) (node (node (lf 14832328853) (lf 837765199141748782) (lf 14832328853) (lf 14832328853)) (node (lf 98530627489893313900199942) (lf 9150449835259330035736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 81372987424776) (lf 16577781959) (lf 16577781959)) (lf 17249050849))) (node (node (node (lf 10134560903) (lf 3506497) (lf 10134560903) (lf 10134560903)) (node (lf 10994736874783114616842) (lf 981894680869027912) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1062970472097464516) (lf 1117005965339246636) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449960495) (lf 129752305074196) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140973579) (lf 3285391) (lf 1140973579) (lf 1140973579)) (node (lf 3557187605) (lf 7895891089861657165840) (lf 3557187605) (lf 3557187605)) (node (lf 1108003719927611542) (lf 9298059832039456702516) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664461493) (lf 103366038880306) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147925125) (lf 878301993096364056) (lf 12147925125) (lf 12147925125)) (node (lf 68723839311925) (lf 963853888912719896) (lf 68723839311925) (lf 68723839311925)) (node (lf 942183) (lf 8043699260418551283784) (lf 942183) (lf 942183)) (node (lf 114852675792886373586534460) (lf 120958896275516) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990895282853200020) (lf 837768497676632116) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8486466157489704943750) (lf 9298077831044803428376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145191) (lf 108860778528776) (lf 16175145191) (lf 16175145191)) (lf 3326211))) (node (node (node (lf 9740205143287027277830) (lf 3195211) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7315365933) (lf 1080976071694614604) (lf 7315365933) (lf 7315365933)) (node (lf 130855776895118) (lf 7527082325669036064814) (lf 130855776895118) (lf 130855776895118)) (node (lf 1657386792662171752) (lf 8707773011286746021908) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 134153036538004) (lf 7084360451406527102992) (lf 134153036538004) (lf 134153036538004)) (node (lf 12765696388745191309338) (lf 8265123228703135580212) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16712130743) (lf 9002920932959310135346) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 1008895936929988632) (lf 14429642887) (lf 14429642887)) (node (lf 175926223011872) (lf 9297942723055982067736) (lf 175926223011872) (lf 175926223011872)) (node (lf 1990819) (lf 9298140907827865796680) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345131228) (lf 129755526299716) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237135) (lf 1135014320561684532) (lf 1237135) (lf 1237135)) (node (lf 127556839325892) (lf 9150593950447406153752) (lf 127556839325892) (lf 127556839325892)) (node (lf 7315742795) (lf 97865930522636) (lf 7315742795) (lf 7315742795)) (lf 3277077))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 90119) (lf 90119)) (node (lf 6509830169) (lf 963870386754863158) (lf 6509830169) (lf 6509830169)) (node (lf 127556839309448) (lf 810743593928343596) (lf 127556839309448) (lf 127556839309448)) (node (lf 16846266603) (lf 1146892) (lf 16846266603) (lf 16846266603))) (node (node (lf 110511187370119) (lf 3391821) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049810471) (lf 1135019269370642508) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026183699) (lf 9150395804158429397038) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175194349) (lf 134150351650836) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784712) (lf 3391869) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424633159703) (lf 8043591143241168617488) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126020867820241098) (lf 9150593965840568942644) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16577650871) (lf 9002956961756329164850) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910025) (lf 1116999920173121560) (lf 1677910025) (lf 1677910025)) (node (lf 12953559201) (lf 7600869289869380583448) (lf 12953559201) (lf 12953559201)) (node (lf 860261) (lf 9298239987019668127816) (lf 860261) (lf 860261)) (node (lf 9445872510601273245884) (lf 9003056050843736145988) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 160535408967724) (lf 1080966176089964602) (lf 160535408967724) (lf 160535408967724)) (node (lf 8634058124478226456770) (lf 1116991671687872556) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930605) (lf 8117450174931155845132) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033517067) (lf 3178845) (lf 5033517067) (lf 5033517067)) (node (lf 1974447) (lf 1117010368419266646) (lf 1974447) (lf 1974447)) (node (lf 16443400389) (lf 8264961099116549947444) (lf 16443400389) (lf 16443400389)) (node (lf 16577880275) (lf 129753513033766) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 734170311808974864) (lf 12013707411) (lf 12013707411)) (node (lf 67624059232307) (lf 8265042144118633463824) (lf 67624059232307) (lf 67624059232307)) (node (lf 16980353243) (lf 9150485882748046737466) (lf 16980353243) (lf 16980353243)) (node (lf 8389615707) (lf 1654858) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269907) (lf 117658683621420) (lf 1269907) (lf 1269907)) (node (lf 11953940561512599404548) (lf 8264979098121896673304) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986815079) (lf 9298167937122211463254) (lf 7986815079) (lf 7986815079)) (node (lf 8658067569) (lf 134154512400466) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 1368201) (lf 1008913531800387648) (lf 1368201) (lf 1368201)) (node (lf 12249124504285601153036) (lf 927851479636181036) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368016167116) (lf 93468420816916) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9887797121270128132100) (lf 3309923) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 102816485367955) (lf 1135043456478969976) (lf 102816485367955) (lf 102816485367955)) (node (lf 7986667591) (lf 8265006135112823734324) (lf 7986667591) (lf 7986667591)) (node (lf 16712114419) (lf 107763548586026) (lf 16712114419) (lf 16712114419))) (node (node (lf 99516071190675) (lf 1008895936393117712) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126003273486450842) (lf 9298167898639304491024) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510321697) (lf 9150503900445091135552) (lf 6510321697) (lf 6510321697)) (node (lf 68727732019293) (lf 7453367414664683094076) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12684894357) (lf 918841538044854318) (lf 12684894357) (lf 12684894357)) (node (lf 113812943986823) (lf 8043681219631762702360) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642343) (lf 93467615510536) (lf 66528037642343) (lf 66528037642343)) (lf 17248952545))) (node (node (node (lf 11208417415) (lf 3227973) (lf 11208417415) (lf 11208417415)) (node (lf 129205167022219) (lf 1117002671837872200) (lf 129205167022219) (lf 129205167022219)) (node (lf 1062970472097415308) (lf 1080983764853276716) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194319) (lf 9002857866071852417044) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3482023) (lf 9731956875) (lf 9731956875)) (node (lf 7852171285) (lf 9297843639466133225488) (lf 7852171285) (lf 7852171285)) (node (lf 5839069209) (lf 9150503893848021368884) (lf 5839069209) (lf 5839069209)) (node (lf 8121147507) (lf 120958225186866) (lf 8121147507) (lf 8121147507))) (node (node (lf 3691192343) (lf 900809545872900120) (lf 3691192343) (lf 3691192343)) (node (lf 12953559227) (lf 1134990677302935576) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 7896134315027861192776) (lf 1990885) (lf 1990885)) (node (lf 139105067180221) (lf 8560280145480326545468) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 270359) (lf 918841538447507508) (lf 270359) (lf 270359)) (node (lf 7047028807) (lf 9298086838244058185752) (lf 7047028807) (lf 7047028807)) (node (lf 16175145189) (lf 129751499767816) (lf 16175145189) (lf 16175145189)) (lf 3211529)))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 1319065) (lf 1116999922186387510) (lf 1319065) (lf 1319065)) (node (lf 50033081278475) (lf 1008901980485435436) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 134149814779916) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187370117) (lf 3457359) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142328842320922066958) (lf 1008919577168183374) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14698602707) (lf 7527172397661583638574) (lf 14698602707) (lf 14698602707)) (node (lf 17248952553) (lf 97867675353126) (lf 17248952553) (lf 17248952553))) (node (node (lf 88520417976457) (lf 3539325) (lf 88520417976457) (lf 88520417976457)) (node (lf 1396180759362191382) (lf 9297969740255699828752) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1126020317460381850) (lf 9298276004821570879540) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8121147497) (lf 120958896275516) (lf 8121147497) (lf 8121147497))) (node (node (lf 88520954912905) (lf 98966985670700) (lf 88520954912905) (lf 88520954912905)) (node (lf 581699) (lf 8855247886883911794712) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 8043744298613848326220) (lf 7852564549) (lf 7852564549)) (node (lf 1007727) (lf 127556637229126) (lf 1007727) (lf 1007727)))) (node (node (node (lf 872488965) (lf 3359023) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 900825489529700416) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 900822184887795756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630630956) (lf 8707754992490189996044) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624254603) (lf 3318163) (lf 13624254603) (lf 13624254603)) (node (lf 1581201) (lf 1080983768276009050) (lf 1581201) (lf 1581201)) (node (lf 14832672917) (lf 7527109350565335220276) (lf 14832672917) (lf 14832672917)) (node (lf 16309182643) (lf 8117369126630537445418) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 810737552788455440) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446281242) (lf 7896125277042280857616) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16980353243) (lf 7600959383852160712768) (lf 16980353243) (lf 16980353243)) (node (lf 8255135803) (lf 1720402) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 123158389325868) (lf 12550627475) (lf 12550627475)) (node (lf 13490495621) (lf 7379562404179991855128) (lf 13490495621) (lf 13490495621)) (node (lf 6912794663) (lf 9150666047623862812768) (lf 6912794663) (lf 6912794663)) (node (lf 8658034785) (lf 129757942218856) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 882786900221427845) (lf 3522875) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15570616456) (lf 1116999922857476160) (lf 15570616456) (lf 15570616456)) (node (lf 112713566560397) (lf 1117002666804314156) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 97866467393556) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13758472331) (lf 3309929) (lf 13758472331) (lf 13758472331)) (node (lf 6863008549520194945170) (lf 6641512492847125954576) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 7527172400960118521908) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662517) (lf 115460130095146) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147925139) (lf 89620398571544) (lf 12147925139) (lf 12147925139)) (node (lf 35738222026805) (lf 810731499300421656) (lf 35738222026805) (lf 35738222026805)) (node (lf 140752589652128) (lf 8265123235300205346880) (lf 140752589652128) (lf 140752589652128)) (node (lf 68727329235005) (lf 7453376421863937851452) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14832607393) (lf 981880387217866798) (lf 14832607393) (lf 14832607393)) (node (lf 118211393151111) (lf 9298059816646293913624) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820872) (lf 1114120) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162371))) (node (node (node (lf 1122313) (lf 3162439) (lf 1122313) (lf 1122313)) (node (lf 1053944578863022218) (lf 927853686511222860) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1504262753983479822) (lf 1117015860944044076) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16040911023) (lf 8117450179329202356244) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 3178869) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573461) (lf 927820693310373904) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120967193) (lf 8855364995867386429492) (lf 8120967193) (lf 8120967193)) (node (lf 7986896951) (lf 7453331380370105925682) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268893331) (lf 918841536568459288) (lf 10268893331) (lf 10268893331)) (node (lf 16980091067) (lf 7527055291976643887128) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 9298086864632337252424) (lf 1990887) (lf 1990887)) (node (lf 141304224719037) (lf 8707755023276515573828) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 188431) (lf 1008913530995081268) (lf 188431) (lf 188431)) (node (lf 4899512329) (lf 9150548914451132366872) (lf 4899512329) (lf 4899512329)) (node (lf 136905372803273) (lf 91268860657676) (lf 136905372803273) (lf 136905372803273)) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 12953329817) (lf 900822190994817082) (lf 12953329817) (lf 12953329817)) (node (lf 120410416455883) (lf 837768490630152236) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444023324234301610) (lf 103363488743436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490069641) (lf 3277139) (lf 13490069641) (lf 13490069641)) (node (lf 11745419407) (lf 1117005970372755534) (lf 11745419407) (lf 11745419407)) (node (lf 14698569875) (lf 9150503890549486485550) (lf 14698569875) (lf 14698569875)) (node (lf 7852679219) (lf 129753513033766) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 3473791) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 100617260679318) (lf 7527136352371890192400) (lf 100617260679318) (lf 100617260679318)) (node (lf 68725718605901) (lf 7896125297933001785398) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956283625) (lf 108864805060676) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84122707067016) (lf 102265520603180) (lf 84122707067016) (lf 84122707067016)) (node (lf 1630403) (lf 7527091320773662916632) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 9150566957436944203852) (lf 16443580645) (lf 16443580645)) (node (lf 2105591) (lf 120959835799626) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 1409392645) (lf 1409392645)) (node (lf 1324114368627269638) (lf 927847087293972544) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 42336231399437) (lf 918839882200645676) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016824881924623227781164) (lf 8707773006888699510796) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13624369291) (lf 3473761) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1080987066810892384) (lf 1466419) (lf 1466419)) (node (lf 120960373522580) (lf 8855274923874838855732) (lf 120960373522580) (lf 120960373522580)) (node (lf 68727597867061) (lf 1392682) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 878307490117713936) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 9298077826646756917264) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218701) (lf 8855337980866691924032) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980598971) (lf 1998964) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 138549404860460) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 8043645190834743672856) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 5460866824533992112136) (lf 15638257831) (lf 15638257831)) (node (lf 8657838145) (lf 9003074085033454960744) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 58827831877675) (lf 918844288233209928) (lf 58827831877675) (lf 58827831877675)) (node (lf 121509793800333) (lf 1080976068271767596) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 107762072190996) (lf 7584211047) (lf 7584211047))) (node (node (lf 13758472325) (lf 3244397) (lf 13758472325) (lf 13758472325)) (node (lf 8929061901273685835922) (lf 7379382255796850196496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 118211594469526) (lf 8265042163909842763828) (lf 118211594469526) (lf 118211594469526)) (node (lf 16712114405) (lf 134151828045866) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516071190661) (lf 878297595049787416) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723570860085) (lf 900803493190008856) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 9298239982621621616704) (lf 876645) (lf 876645)) (node (lf 114852675792889672658288700) (lf 7748542341442337062972) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832607373) (lf 1116988376039227438) (lf 14832607373) (lf 14832607373)) (node (lf 7896134315035445444742) (lf 8265060162915189489688) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605860044872) (lf 103363220307976) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 3293511) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315234859) (lf 981896882039767116) (lf 7315234859) (lf 7315234859)) (node (lf 131405532684431) (lf 1135043453861691436) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 8707754996888236507156) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892968591) (lf 3252619) (lf 13892968591) (lf 13892968591)) (node (lf 1098981675319574676) (lf 6641611572038928285712) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 67626206978123) (lf 8855401024664405458996) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130803) (lf 8707746006181656166450) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 963877532842246168) (lf 12282159251) (lf 12282159251)) (node (lf 16980091061) (lf 8264925054926368129048) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 9298122893429356281928) (lf 1925315) (lf 1925315)) (node (lf 139104664527037) (lf 8707773037675025088580) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319055) (lf 1116999922052169780) (lf 1319055) (lf 1319055)) (node (lf 110514274869385) (lf 9150566928849641881624) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063176) (lf 93467883945996) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490065)))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 963877535123947578) (lf 1368227) (lf 1368227)) (node (lf 120410282221707) (lf 963869282075574316) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930661) (lf 7305793435686459179020) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2885787659) (lf 3277145) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 1008923977362178134) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 9150566940944269787182) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 108862791794726) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 95668450910254) (lf 5570207763) (lf 5570207763)) (node (lf 1107986125593821334) (lf 7527172381168909221904) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890977997) (lf 9298023806540972556346) (lf 123709890977997) (lf 123709890977997)) (node (lf 136905708437736) (lf 127556503011396) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3959644179) (lf 109964249595948) (lf 3959644179) (lf 3959644179)) (node (lf 11953940561512800755778) (lf 7379535382582227583000) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443547845) (lf 9298276018015710412876) (lf 16443547845) (lf 16443547845)) (node (lf 2023663) (lf 8707809069770579001418) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 4630683653) (lf 4630683653)) (node (lf 15503581351) (lf 981890282822516800) (lf 15503581351) (lf 15503581351)) (node (lf 59929625468997) (lf 1080969471201902636) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091621) (lf 134149814779916) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740152582155) (lf 3162467) (lf 24740152582155) (lf 24740152582155)) (node (lf 63225878437907) (lf 1135030262339436640) (lf 63225878437907) (lf 63225878437907)) (node (lf 134155184144532) (lf 7527136372163099492404) (lf 134155184144532) (lf 134155184144532)) (node (lf 13724918087124272316468) (lf 134151828045866) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836929063844724740) (lf 963859940119330832) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 102816351084699) (lf 8265123208911926280208) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810637) (lf 7896125303430559924288) (lf 1810637) (lf 1810637)) (node (lf 16846250171) (lf 129757942218856) (lf 16846250171) (lf 16846250171))) (node (node (lf 12684845197) (lf 864786796906020910) (lf 12684845197) (lf 12684845197)) (node (lf 98531217785703672605851654) (lf 9298023787849274884120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 7231790284410349322248) (lf 16577781927) (lf 16577781927)) (lf 17249050817))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380184383498) (lf 1008916278633300040) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 990904631520952460) (lf 1135020364117164076) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449927727) (lf 134150351650836) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973575) (lf 3375473) (lf 1140973575) (lf 1140973575)) (node (lf 7852171315) (lf 8043465042451602014224) (lf 7852171315) (lf 7852171315)) (node (lf 6510272585) (lf 7896125296833490157620) (lf 6510272585) (lf 6510272585)) (node (lf 16980549813) (lf 107764085456946) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220741) (lf 837759151089598488) (lf 1220741) (lf 1220741)) (node (lf 68723839311917) (lf 981868287690637336) (lf 68723839311917) (lf 68723839311917)) (node (lf 942187) (lf 8265060189303468556360) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 127555966140476) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990895282853200012) (lf 878304193998700596) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1646665) (lf 8043708241229526974488) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 111059801817096) (lf 136904835915977) (lf 136904835915977)) (lf 3350935))) (node (node (node (lf 9740205143287027277828) (lf 3244363) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7315234829) (lf 1080976073842098252) (lf 7315234829) (lf 7315234829)) (node (lf 130855776862350) (lf 7600869301964008489006) (lf 130855776862350) (lf 130855776862350)) (node (lf 1657395039200723052) (lf 115458653700116) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10035172900632860393480) (lf 3539321) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 7379508356586416799760) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 8855419039062914973748) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880279) (lf 115460666966066) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 1008889885857701912) (lf 14429905047) (lf 14429905047)) (node (lf 175930450911292) (lf 6862999526919656341528) (lf 175930450911292) (lf 175930450911292)) (node (lf 8929278100447367282850) (lf 8855446071655795523656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345131196) (lf 134153572876356) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 87971266216078) (lf 837769597188259894) (lf 87971266216078) (lf 87971266216078)) (node (lf 110514207752328) (lf 9298167903037351002136) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315742763) (lf 97865930522636) (lf 7315742763) (lf 7315742763)) (lf 3293461))))))
set_option maxRecDepth 524288 in
private def p39217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a2136c22104d909ae110826a876b0e541da442f873210ba214c3990851109e1cc84269f9f088c7e74245843e0912137c22104dd0a76058829c859f088c16742d384460b4a24fc39b093d0f6e1cb83da85af088c16b42d184460b4216ac22305a909c6110827087bb0e5c1ee43d9872e0f621eac39707a90f5e1cb83d688570e64215442d873210b287fc6671fa93f261cc8fc8a1d30e5c87450bb844242ea0f1c22303c543f62cb86e2a1f7115432750f982aa064a87bc03f074943d62b786e2908323f442050f380c607fa878c53f19cd43be14980b104d943b62df85b70e3543ae31c863f0afd017e02f806b080543a603585c107b9439e07980ef00550e961c683a4a1cb1bf4871c1730635153e299854ea1c31cd42978780a1bf1cdc1a250dd8cca198c2bf50db82e60c5a86cc7970f361df286bc39b072a12ea86ac7030792136a869cbbd17560d445b250d1873218542bf50cfa196083c0fc81dca19b16fc2dd87a0a197083c0c850c98e6e0d1a81ac7bb2069431e3df838a919f233c3f4c8af0fd13fb610b8373071520be7f6882ea18b038414650c38b5a1a64181856104721f7c46450c184220dbc2a190bca17f1cdc1a450bd8356077a85dc615017209ba85cc7a50d6e1d5a721c66f0cd615fa71bc09f04bd38d63e385529ae313c46b84e2989d2138c2738d809c4f342c68090951a1d38867108e291c4e10d47214e299c4238d42198e289c6b10e4710ce371c6a10fc71050b79b8a062c72350b58f361e5439050b382ea1362858c43b086e3e0a857c03b074d42b60f981f9032542ae35184b6874f162c1d3486b915e21aa854c1f303f20662853c7fd027d1ffe45787fea14b1a3c34487a0a147166c3bb86e2a14321b4400c8531001427e2b6856f0e8542762b285670e85426e3ce83c308f14266076847c91871f2c10e838a904b1f2c2a8481b8f7e1e0a3fac20b0f66196c0708321116222dc48988e7100620bc48887f511ca425c1468105020e19fc34082510b56015404f802f0bfe160412f8827104a22bc47b87d91186206c0068561047205ac37781f10f2606743928348a12f196c070828aa12b1e9c39386250a2e1d6433f9093920e242447050918f520834847c35f0705423632d86270cfd0e063d58380a1171ecc2a450898b121d3431a50878b1a17fc04f901f04ba20844055085a0ba1ee43d0507f8f9641fa72bc18b1cad420e15080b301ee10aa840c0a704b941fe10e8552a0fb03b408b507ba0f63df42c78fb2a0f716242c58f7e833715fc3628646832f065c0fa819aa0f304cc24f50778fce219283ac035074541ce1cb806501ee0f72838c0af085141be0d681a9085141b6328802b034e07fa835c85520d3244c4175067842e41960ba8198a0c71ecc32c847120c31a0482fcfed1115417639987310afd416e3068672a0b302bc2155051a0b23df48288f70a0b3416421b84351c7941667cd84431c61415e6ed90559bce10d46ef50538e6a14bc3c15051887a10d47114ff581ee3fd2827c0af0859413639c84950a15412e6ed8de7088636ea824d0491efa110471e5049887e111471150479c723eac2218f78a08b1654304864aa087083481f90418a92217445cc8bb117140fe1068384a07b0124091802aa07705cc10b8198a0731cbc0d2832ea06f1cfc81ac6630f4140ce02683b4a0631b4c3c041e38d5e04cc16941e183c207cc0f150218ac2408431a502f8b0e08aa816c5af00b20f02815c229205301e4481c80d0fcf240c3f347238e6e1e8238fc7230f2e1c7a813c7bb0ef9409646b880ea0471f44431439f871a0e7a810c8d3120222fa80fc03904fe08b280ec5fd0c61406e021811101b140661c683a6a02f17fc13c8630a02b085c0ca5013841e0652808c1b9038a07fa807c86711af23dc46b47db90d61f6c806c8130451402e383817f063521ee43d890110c540260c7818d03fd401e356874105a94016383817f09b1400e0a087fd902223743fe5001818e21ec48087ec9fff1c5438b87a09ff7012c1da40c9888a032231bc7350a1518ce1cc8ffa8aaf18dc2ab86329ffb17f421c86349ff7185405c842a9ff3156c2e94125815a0a441364123824a048c0ff4ff789a61c227fac67108f91e1e33884808f0b1e143ca87869fe701a40154ff184460bbc7e7481f82e606423efc7df103d21de45788769fdf1e4c34089111fdb244c46f486f920221ea3e8c7d110dd20864808820912f05d40ff47d78fae225a466c5d50fab1f5446648718faa21c27f5c87b1202234a7f4c7a70d012066481881891071f6c44148179202205a7f3c1091fcb22dc7f1c8e70fe919460bc817d0055193632885650c993f860bd817700553f7e0b8816f00553f7639a8fdb835a142a7ecc0e1020d3f5e31580c3088d3f5620b847c9fa707b439483310eb21f8e423891312091f8632d87b301c2082c2a488b1116e1f8c3f088a10fea239427e8105087a19fa7e8c081011600aa14ec21f053a09a27e7c1270d4a0b4a794c1f503f2077a78ecfcf1e3a10dc7944fcf8876110478c4fcd97b636642718d929f97083c0b981989f9306a40d6842c9f8f07dc0fd81de9f8b1e540d583469f833f047e1c2e505b63bb27e0cedd05be3c527dfcee305b63c327dec06300ce07fa7ddc795036e142a7dcc173032d0e861c683a09b6f00cc01e80391b6d) (ReplayFast.packedGroup 6 0xd3468787a70c4a46cc66582092272215c42d88dd11ca19fc3c787590a2215328d9cd0b2366343a8e1c7bd2255470607591bf8a7246f610a854c8d0701d408340eb9a160d3468387b30d060dd41b78ccb184e083489c912710b6144447280eb19ce18a4289867f1a02194c32c865b0e6a3f740d6850d19e2321c24790bb01ee33e415084e3048e2e448aac155032d03ae6858d070d060dd4665820d069a309c89c885520d2449c288836f1972455410880d501d646dc66d8097022d45566858d070d060dd4665820d069a44e442e87f713ee27cc5869155017a035c0df80cf0396041406d81ff0ca23f7c67c84e3172145566858d070d060dd415a87b3199608341a6913910b62394893851113ee27cc8db91bd19b62e442718cf90752455423381bb038e05340af86190eee1d9c3b990e70cfe12d40ff865309a21e828dec34d06ea332c10691270a2246dc66d815522a946ee39a91b9835a455a8dbc9f713e613b45c88155229e069c0d490ad011a021401551218422035404b907c8d07343c6838d0b069a448467385190d06332c8dac20d224d1a0e31285190f660d341b38c2719721ca48b7908d0eb207945868905108e1a0c19851219a1e341c685834d236a0abc665820d224146d66878d0b1a0e0d34586820b2366332c890d1270a22145489c8d0110b606b44729120a3670d341b38c27197244648d8c2a3190d46be06b815f03b542363d9908d220946b63de85370a9546ae204846ea3531ef429b911ca34f205443651a581c2094c0829097234741a43f951a18e5e102c27e519f9fc20c728cec0e508e1466e3139030a3331d0428751258cb244928cbc0e308e20fac340519581c2464e1c19191a26204128c7c73b035e0b341a5518da23e19fa8c5c1b70a19462613f8df6a30f06943978330a30b1b2c3be518387520ffa8c0c3a9096945fe0d284fca2fb1a2c203517b882e34028bcc1f703fa064a8bbc173063945d61e2857ea2e709ac13490bb0c76033c2315171882e14228b7c7a90a3218ac8b6d08d0a9145ae8988382a2d316d423c5167835a14328b2c65908dd458e30c8466a2c317041ed515f83560de28aec1fb022d456e39384fca2b3085429a854ca2af105c28651558752119c8a9c777097d454632c8cf0a29f083c0aa81daa243343c3d38c2706f2189c3a0867f0a1a1964890514d883602ea8a5c4171fe9452610580e30cb219fc47487f71122041c238806f076e0ffa89bc7a7226e441288cc7291202196c12988df20d2211c88c828a9fa71ca43ac8fd3120a41a4145514791d21a028a2c5310aa1450e2658cf8a283105c89fc1b70e82143289dc79f09b51a0e129913a8cfb1a0c3c5867ca27b148c7d5513b8552321a89bc8b3116e23744729136a2731ed41c151378eb21e3c33f51358436154a899c3a908cd03ae06d80eb190e196c129828aa2631fdc42e512f841a449c26f851319f23404896c48f1fb944ae29d854aa2531edc1c151278f6e41041c1512581c611ba891c8e50d01448620b8cf0a23f217c475511d8436154288dc1d70aa144660f68330a22f14d40ed51158a92444e45c88e8a22340ac083510f91161fca886c6610519442e8158680a2131f5c43450b18e4e13ea857c1fd033142363ac88dd1165421e8828fe5020d420e06a81da829300ac0a48194a10306b46805075816202e423e4fe78416030c7f38548a093016c02e81fea08f3f9c882503583e22322818c1050cfe40ae3fc88ea9fb3083c87c491b819e00aa48cc6670d21245e1e184da922b038c083491382661abc16a491191ba1d720cdc59b03351f8628987e092130e648414907806640aa480c7a72119032601b80c891fb412482348f9887a42c247bc443215d239e3999034874f0e341d348bb84fe421a457c38d20e92296301908090c31ee481841258442049220ac39108290f061048fd8871f0e3c1e043a3871a0e8a245c39309150ef61c783bc877f0e3c1df448987261222401c8611005217e430885e909f2184427484590c2211241bc861106d1fe643087f883e322ec0f8488991762222448c8bb1121214e45d88a48fef22ec3fb400d90a6003240ac85310291fc642987f08fd7214c3f547d9915e1f623f7c8af0fdd2266457889891cb239c472488f91ce223a419c8e7106520b6473882c8d3b23f434e489b91fa226a46ec909120d228e48488a2910f242444348499212212241dc909107520ae484882a918b244c46247dd92261f72450c9131141222e489888a908f244c423483d922620f237ac8dd0de923ce46e88f291572374455489f91ba227a428c8dd10a122a647b88a890ff23dc43f48bf920222fa3e7c9010f9d225648088948f27245c3c948ed92361e4a464c9190f25231e48a8792918b24443c946f591f21bd234ec8ed0d3915864628560918323042b048bf917e1582404c8c90ac1201e463856083e3201c0f84805900a07c2401c80903e11f7640181f0801b1f7400647d98fb200323e9c7d300191f3e3e7800ca20f119c216441187221042209c391082512361c9848ca1df088487750d184424342860c0d521814416105908aa2071edc81f506f873241ba838c39920e141e63579078a09f0e64827501f8b1a407a880c2150aa5401e1119006a0b30e6482c502d871e40b2819c39520653fee1ca8ffa9fbb14bc7ee42698442)) (q (ReplayFast.packedGroup 6 0x332c8ba835119721cdc1a48291052a098c1498347211a033c06b91c31a0e42044fb89f30c321e143c186a50f2e3f3c1078b9109da336c36d83a90afe11742f185c3078a10ba8eac2ab184e3f5c665917506a232e439b9081211a02f458691c31a0e082c8dd850d19e2102432c80e323aa11ba8bad1b10556470c6838fd719961edc840908d017a2c3410580eb13ee27cc894919310ba036c07187f719e204247fa867108fe1064229844f0f0a3d241f78cdb0db61b2c8ba51b18556470c6838fd719961edc840908d017a2c3410591fb056945ee1e3847ea1e309f476a5081a11a02f458682ab2386341c6138511210248448d88ccaa11b381c7eb8ccb21020aac8e18d070f6e2c3461380c319ce423468590f1041e2e44904885b11ca138c2768cf919b60ea423386190cfa45242e28cf107860ff2878c0eb184e0aac8e18d07161a082c7eb8ccb210207840618ce7211a0ad46858fc70f6e27dc4f990bd03be32e40ce81ad034e06a41a88d0122521cbc42a885b108e23940af83310056094413c823d0cfe194c150508d81d63f5c665908103c20aac3219234a1030aac8e18d070f6e2c341058c2701d614442a1852f224e15246738351116e030c65c8fe3242206ac39b8349020a321c131826101c610b47fa8cf09faf0aac07588898426431a155cc27161a03ac68782ab199608243d5835f210202f48ca9193190e038c6788ff5211a341c10a88890aa21f1c68586271ec2114c32648899a1e0aac6658b0d0412309c1af87ab210202f48c980e319e246546438ff5211a341c204838310ba222428885391fae339a846d1270a3214548bd8ce6a103309c68782ab19960d7c586820901d6479470b8d07018646fc67342ab84260aac68387cb0aa50aae84080bd0426343c6138b0d01d627dc4f9820b0f52423468582ab190e038490881050a22146428a87f31fc6339c680888b116e035c06781ad13ea0774678814d0cc211c4905802b076e336c8249182a11b343c5868c2723ba46c2840c2131a1e309c58690811a0e1f2c2a8853919ce030c3158e3d05621932840d2390f522c3410582132102152445b88e51166221c61380eb0c4e477433f8c870f1e19648468cf106b23fd465c8409217a3f5c87852398562342a29bc5370aa148de0f9838aa46b1e1425984669147228c4595233842a38d28fac20f23e948c610a8539239148be0718104a45b14f4233522ba34e0e92914c4531fea33c4913c65901c640c2912c62523ad488e45c8548a443069c0d48fd0a0db0344836521f905e19fa90ecfe103c5486e0d381a90055486623883e70d01485e0d681dea42b19642059214900b3f8c40252158cfe417c237488d91462232909c8df0cfd484610580eb01c204143f98fe320d222dc2a4878b0f520a2c687825104a632e4907c1ab217d483610781550329482e071820b01d6152428884ed1722083c0aa81e103ba02f40d5810519721fcc129906923d53f3e0ee81ff1fc23f3a904d1031995481e0d3814d03b921ee43d83a4a3cf196c070889311161fe441b88df23cd47763d9820b240a441431391dd017a475a902c65b01c222c445b90691fc623948f3d09723ce04123f0c1a50e5e1f82901c7970f361e0a900c7f111b547fe87084ab03b947f63d5835f2381454606d80f722a240c28fdc7bb184e03ac643919506a232e40d58737217e1e0c056863904d947e63dd80eb23f2190c3c151f98a22150c893835f1a1d47de37f87a0a3eb05540ec51f3881647c6330846ea3df1cec1a391ed8d521e828f5c661051547a610990bca3cf09e433f51e586be477489351e38baa47863ea880c9107202c34b88be900f220c40351df8e7e0d228eec0eb0a223ca4840851503e6083c6808b9109c633e48edc48f0a1647663cd84d8a10303ac28885152102077a2a7c7bd0a9d475e070865b206147568878104a3a7038408251d18f5215228e7c251212d473631b81e32191472e0f18346a3931f1c2a842bd8c1609aa075c0eb05660af2895c7ab238d389e1d4845c857b2c34075834d1c4e1f1c10a82bd199608242a8912b0a2214e42918d0f19ce34043d58727184e18ac8e3c3830eb2471646e8856a383082406191929c4f2c347138d06a36f05440a2802a9c4f082c1a682bd1996449c28891c11a1e146428a8e2719ce34040e581c7041e46dc5c88cdb09c60ea467c848f096d470615e8ccb0f6e082c1a6912910ba22443fb91270a2203ac3dd8c27238233c40719193020e02f4061806f236e339c66d86430be6101434883b70ca611c28e0cc2701d60d3410582bd199644a442a8847224e14443db91c119ce030c8ca82a7190d4706613836f197203ac1a691bb1a020a9c39781a5190e46ce12983309c4f0af466587b704160d34894885d0fee449c28880eb13ee27cc28c851519ce34040d691af13ea33c40719193020e02f403791b719b617cc654c3a9080d27d687f841701ea03c4284849700550af615880eb81d6470c07582150a9a0af458691c119ce03ac685834d0a46389c32d82a5190d0af68e08ce71a160d344fa91b306ea0dbc6658cb9184e1ed41048629018644e48d2919310ba215442b885b190e036c0f680df01ba038c3fb8847105623946788109050619fc33e867100660944817878f0542202c197823b0f9e0af465451b3a382339c07582151a16) (q (ReplayFast.packedGroup 6 0x4afe41e8854a57b1ed48c9c20923254aee42f88eca57301043ed839e893b15bc1ec849d09b947b635691ec8eb31ca43ac52b79cb20b9c79b52b5807a0892959c59f1ff54ac636586db1c8547c607291f0a55f1d4c911890ca55b22e4429854903ca13f2955c0d50422077a954c07b254f240c11552a580aa00d403d907707413fce0ff812d1fe54a8e0db87410a154a863dc86d30e394a7e3e1871ca53b039c074802aa53714d494cc7c30a9514de3de8536a52f44c41c248258e520cba10ec21d10494a563d485150a914a4e289840b1f2d4a463e18552a51f082c917528d9082212a404c81510114a2e2c983a4a51313bc2718daaa50f3f8401582c3063540f60568221207938a66e9818b1cb936960b386eb061d35c679f87111e852fae6b88bfd179213945f54d719c5235c46d24bef98de312c2788b60978b2f142768beea50b189c3ae528382fe13726bac72722d92f169418d7509de2f12941c4e109c62f325f7c4eb09be2fba940c1a703b13dd671088f91eea110c7d0413189de3f32096c131025a07fa93fc6290c4a31da93ec48f09a949ee0b081d89a2f059c0b48d16a4f306ac1b581d8a4ef081493ac35d070149ce3d587270a2e471a938c1ab03fd45ee07a866722f549be0d58348a4db06b420e850ca4d714fc06b83b308cd43e6107891b21f149a629f91af242200aa933c7b30c4e1c9c28a8758a4cb08ec1504b9184da19a45c8518b8ce203dc23f514d835203c48a6416d82da462a931c35124c3094c8c3525f8bee093a92ec1c70245496e16c91fb1f814966106912984a60d4439781a522520cc492bc84910ad4956056882c9997332c1d1482d8c1609b2414c65b06a2094c1418829105a41a442d828b03d244e2929d06b0515483e1b7920ea4a30834894524f834a49364238330a37714ac8dd524b84a60d441418829105a41a442d828b0f160e0a924c1ab2191491e10490970f6a41a4922c8550709490e0fd90ef0691343e3978d0ea427231490952419fca0412913c7b30416489a678c79519e120164028104a47f123c26c5229a45206c4167523d8b361b8a91dc055047148a60f1922905a148e63938758a00f0b5480386af0a1548a6356850aa43b011404d521982ee0c5a888c0e122222402447c88f116d48561bc81dca423069c0a681daa4170ae481c520991d219fa8fdc127059d47e64239038a3cb05fc26d51dd82ea136a8eac0e301c232627e9c2531fa545b63d4916ca2af455c247879b0a15472e1cd83990a1136862718da09a1f094c84b8d0f066147261299096a36306ac0ee491b8a7e07e40b8816f229e46bc48d518b8de60c328abc48f0a12136420f8650a2a3107c0acc1b50a1905260a48199032e05647ef4149810a02347ef8148a28b19643f987f7111623a490c512f882e44ba8a1c803112544de8878106a25f1e543cc8fbb8a1a07ec23e4d0f909220c2685c627226d341e0fd850c91831f544604d018132419a67cc47108de16a4403841299e306dc8e58fba99cf123c8024cdb833e0cba665c5d519731f54432408383c23f1c0ef8083022d321e10a91c881070114041921a984f0114824802a9723185423e49f78b7a0f6a4f9c73522ad0aae10e87cb228903ae15580eb0566342a075cb912386341c1558c8701aa339c08580d1019633e46658c27042203ac4fb89f30c5233c466d8351197206ac86490bf1a1e144c6808fdd243a07fa687cfab0c160a941364cdb99e20aac64380d519ce309c3148cf919962e448e18d07041a044410880eb225e46d48948cdb0a26216c68088e5035a3f7433e81dd095217142034cf18556321c06a8ce7184e18a467c8ccb1722470c68387b7041a042c05e85110a5e152468088b3116e221c47284470cfe1024205865308fa33c25c8c2ab190e03546738cf91996309c0758d0f06be2e42643ccf91996309c155821101d6450c68582ad190e462c85e81df197206a41a8825304d23b028a1d1510556084407589f713e6450c8c5922103bd462e2a091518556084468791511a0e462c71a8d0aa317343c8a88d0719f2332c613835f01d619d43138f6122eb46fc326515199f2332c613820d23c9450e8e18d070f66309c155821101d6045c83e80db1f8e33c42a1852f19ce34043149214a11b05cc0ca508189661e127ebc21b0a9d3f3e13682690c2a462a67cc2af05552e463158f61161b0acc32642ab961a309c15591c31a0e082c7eb8ccb1f9e339c5c881ad0356340465c851306a2449a5c8d1b117220a9c6854b919f9e339c8d882ab2386341c7eb8ccb0f6e420484680bd161a082c61380eb0c5245448a1835119721cdc1a480ad052a0364025804903ba083c5c884ed19b64524678847f0786138c67c5143961a0aac8e18d07041646c484680bd1fae332c3db8fcf19ce309c31491512252449c8e0885910b6144c0f780e3113623946808cf10cfe3f74338847f0f22120c24783b722853f3e7eb8ccb161a0aac8e18d070416309c8ba835119721cdc8fc8d0b035646c415591c31a0e3f5c66587b7211a02f4586820b23aa48a48ea8fd7236203ac1558c27199645d41a88cb90e6e0d24148829504c60a4c1a3908d019e035c8e18d070f6e420458689f713e61e143c186a51f9e1e5c10786db172215fc2768cdb0752178c8a485c3078a33c28ead1d51fae46c407582ab184e) (ReplayFast.packedGroup 6 0x449aa21c593073d50e613c94389f1f05ec7c7544180664da26dcc0411b7149b6296926ca3730dc444449f38a5627ca47bc52d23710e361c688f69fdb1efc7f64e9f8b5216ac74f543f84460884a1ec379287706ac1a553b58b264ed2a1cc09f286f17fc12e543589fe10b2041c21101054d662c29358a3cb1c1c8f254338b6216cc3d052eb8b324baaa18c5991ff550ae294942aa85f1bac186542d8a46321aa15c48f1fb550a62b885690bed126e39c849aa84f01a41eb542583f207d40ed449b835a126c296850a893b006c0bc849ca847183421754218c0a16542bf541f8b720f62a0ec79f02fa136ca0dc06503fd3e3e120831c88db038c2364f6d86fa41ac8624ddd842203a40ff4dd99bb237747c783eb1ef537766ee8dda9bb33db46ee8dd89edb3e3c7b65419823a4d02782d41905ba0b9c78254199d0e505e16f8e4e9f1f0fc41f28f8e9bbb37941f18ddca82b47b416a4977843e0e5c2e0905c92eb25d44bb857ea8271c2c7e68d9109de2f4a552caa509c62aea174c2b905d1504630a80b90a8614bc21651978cb2038c42e885b0fee22444729197020d503e334857e8a3f147c20b912f0aa207cc0fb850d0f3a11f2a06c0e124824412821c7b72085502e31387a70cfd5026071865908e14ed602093b4a80f02b413754058f321e743be54038f721c62a00c51322094ffe10880d520f94ff6109838aa7f71b6438f53f98cb24e729fbc20b25294fd628a8bdca69b047c9a653f38d46127a9f8c515238d4fbe35286e2a68300f49a053ed8b364fae30593dea7d3166c85187770aea19229f3c0ad052209a29bec4f526fa4cea9f2c3a901b14f8e1b78780a61f4c3c11553e18a7e076a9efc7770c914e2e01e938aa7bb127c25d486790ce4f6e46b862ca7b3205c3f253d7815a09b29eac60b02494f4e3f58878a55300cc02a92a8a71b4f449c68b8ca7a313842778b88a5cb167402592e4a79f02bc21753cd8c3211729e5c8cb0fa240b2823c20b208d4f260b080eaa78f1d2c35d53c58d2a1afa9e1c055120d173e2e78864a783157435f53bf8c1609ba243c7cf090e22fa8a1d14308dd201e1c8880726754ef609382d4a777182c324412189ea04822e7c7d50b9d4ee6352812705de0b529aec59326b90efe02c85af077d4ede13c92dea0034004209532d8ac64cb29dad019234e4d729d9c575093d4ec605c8615085d4ebe35282d4a75b1b645c951c5a38a1d529d5c33306f11f6e02087daa7531b7c3c053a786360c7416293a5848615fa9d1c16103b947ae07291eaa7374e6c2a453a1a14204ea929c0e50cc2494a9cfc7b50cb20824891d12307094e763d991052737444c34053998f6a0dfa9cbc35f238d448e891885aa72b08343db87270a2a0d7493a9393a38a1d5a9c8c90300fd4e3e094849ea71b13a467a5079873641e29c5c2e704554e263048426a70f01841eb53858e8206dc1a451c78f561c9c8e3516180d645829c1c7c10e411c8e3dd8722a7030e7c8aeccb90ba52cf60f9915c96772cec59e52f18b064bc244cc21b2521122e3ff8899027e13a4245423780b208da99dc0a108764cea9bfc849065d4df62af848ca01b1fbc806537b8b6a0f629bcc2d526ef15d4137501f866642ea801d003203d4dd63e0871926e71e7c34853718e6a141a9b7c60b0c9d4db6305864aa6d70a4441653698b0e08a29b3c61508594d968f08228a6c7028421e80c4a6c30ccc16a4e378bfe09e471b52838e0e4a0a9afc3d507ba0184203535d808208b26dcc039006636e2884d10920314d6e2c99359808208aa34dc0d50c990486090869aa6af164c02082288fb71f6c80c469b8d3612329aac18b00f54d4e304864ea6a30d4c60c48ff90be23fa9a7c7b107094d3627a848ca6971f3c3fd5349902e08da9a3c013004203629a2c5ff0c614d0e00c80d8a683400c11552f9a5f223d299fc5670aea193a99ec27f04514cee27a8412a67320541135337844e40968128630a62718c498988daa66b16a42e95333818e48047fe4827904e1fbc96f52fb8ea24bea998c22b234e0e8a997c86307494cb62b6864ea5fb09ac97e8268a65715b432353298ac615b43255327824e0b5a992d2c5105e4312991c60920b14c8602b807aa63f15d4371531d808248ac115531b85a20b3c2b793198036091298bc09f01894c563ea85d2a62720541145311a45608a2138c615017209c2460c8c10ba94c3e8f085d282633f346c8813117a54c3600783b49f9b13047e684e109d22f5a43ac40520651f5e3eb8874a617161c8f1902ea6132fdc2898bfc9b5b145c6d653078b220b7c1154b3b89d213bc59d4b3d967a2b942718b449207240c114530581ca07c2981c24708094c062e0806b04894bfe2f78718a5fb15b400c8244a5f7163411690251ff94be640a822aa5ef028497ac8130fde031a979c06107b5180e053860308254bc638886bea5df04cc35782d6a5db182432352eb87f64ba602383b4a5cf235c31752e588b20ed2971c83711d94b8635282d0a5bf027c06352dd87de0e9296dc0ad04d14b661f585a900ae0e3a3fec03d027e1ff411552d789661c72945c04125154b562da83daa5a71a6c090848aa5a3093439052cf971614545c952cd8d7e4b2e4798810a5931a5c35f52c782b60652962c65b0cfd4b0e39488c4a5834b0465e835319594b061ab835d1a39)))) (q (q (ReplayFast.packedGroup 6 0x32a272ac18b1ca956565b284ed189d4e9e88f913881a703340698fe0a74b53b49d342c5a9da05fca4582c527494c5e13a9316a9fb437ca7e90c8ab2707d40fe8116ab231ed433f558f812e101aac6c4ef178151665f784ef28b1562e1cb83950805348e27784f11a45562609984baab0f166c9f75585886e3c9aa49c5b92925538ea6894e2ab0714642a4537f83f207f405d8fde909f4dfca1748458dd60ae44768845109e3ddea1781eb83d60cba7bac5270ef938860d6914e91f338847ba88f9088a11047bb423980b208e2ac0c16103c155fe0b094eea6ff4dfc41f48d18a3a0872400c80111a155f6a698bc4aaf70b8c74355799e661c4479b557782ca0c3aabace5505ba3b72a9bc0991fb143cea9b90f3048904060808548aa430b04a908346a90f521c2a955738086026aab8c1f30aa155be1e7806c9207240c03d53dd8a4a4f72a72c79f29ca503a64ec4e31939326e27784e919352cee0c18b3aaadb04a425a556b92264ee425b556983ea0c72ab3c4a90d6146163ce8799230947868f08226851f0394147556587c64cd2ab1cf3f1c16110c78f5477836651daab0c4ef09e2297a532ca65157613b44c2555f8ae615e4339555d8f3a1e6429393a8a8f751ecaaf955d17f5557e27784e91b4555762708becaab716e41ee55598c4a45b2aabc6a505a55556076847a81d303a4036553780ce54daaa9c49309b1346e37486eb1a354a1e7c79286aaa3337466b851519a9553e83c84b8aa9b47945e2554b8b2e53a2aa4c59929d1551e2dc83d4aa77158ca9d5545803a006400782411fc201b2a60ce791d0a10d47364beba9822f5a5e2cbc517d5534ea6c94d2aa3b1a94a8e5543aa865506aa0954509c2296aaa1d543157955162759540aa872a9c26f8a66aa832a7c2728a60aa7f13ac2708d30aa7b1654a74553b8aca19caa9cc6db280954de3ce87992a4d54d6306842aaa6702ac05481feaa6304bc19a82ceaa5f01941ec552d8c1e09b2a95c2b902d954a605a81feaa4f43341224da9aa4e36a426f8d84aa4f13ac2708d72aa4b0264a815523841e054c86781dd011a02140d381a90056088c179552183f20c6aa8fc39b072a12d2a8ed4d70975546e1108223147e51b450955198a4a141aa8bc01907b154560b2831e99c3146428a8ce0aa27183c135551188163e6aa87c6270c5233a2a86c8b918064a545fa550b8f3a1e643bf845b0f0112562948494aa134d7c1fe52ff8f321e7c97f550791222172a82c01d07b1540e0ad8196aa0315bc2ba8672a9ff1b8c7e05447868a511c1a354fd836609b2a7dc49109b153e60fc8636a9ef0ea425f54f587861352a79c6050c9153c60d5836b05820d1aa77c53f03c153b610f8223063153ae3ce879906ee1dfaa74c5b10bed539e302864aa9cb0f0ca67540f8cda503aa71d4d90afd125624a8fdaa9c31e743cf84910d9e1ac2a6fc23b2915537624894db89b213540be83d8a9b30e6c1cb84d4a9af088c1cd86af0afd254e4a789530afd26d64d989b50afd26be4d689af0afd0b16162831a98cb535c63784df18c9535e27584e518c1535635784baa9a7194426d54d1892242caa67c49109a9533610c8e34a99714ac28654c986663c12a63c175247d53161b7877ea98702c413654c19abe13c46cc488da34222348f949118f4a0d7c1028911297952fe394832ca97b0d7c1c054bb8a7e119aa5cc40908b952de79994b59e4a0f8c78d54b3823e4d02820c7b7040a14648209276a96306b4296850ca95f14bc8b354ad866609aaa55c021003603e2a54c1d51e09529e160900aa94b3b4c1f88ec6a94705fc18f54a186ca0b5c17c549f8f321e7c38d549d86d20dcc16a549b903a08daa4cc1f30a1551a6a348d7f09e236baa4bc167285d1f9e3f387d2a54f14842864077a54e01da80cc041203101e602b80792669525627684ef1a714e460199390a9270f0c33949119222215aa48c4e718c93cf63a8874d1e79523e39788c4a91b00cca2083eb00ae40a2a45c17f06394d269a4880aa913006c04d52e786de1e0a7f2d2e7101d04067f28100846f16bc11b548783ea136aa42c1f50aa5520e78d8dcf07ca3c92a30d46128bd51ae097946aa90314fc8a753178072403498b547f86660be2a3ec03d045151ee6d78c0109c636a2a3cc53f08c951de0d78fd0a6c30bb49b054759e7e374c1f88f20a8e7011c04d54718c4e3522a37c6270c523592a36c1b70695310e02a8c42a8d70cd416a546989da519e2778d84a8cb13bc636546396c213845ae546189de13a4630545f96ca31bc2718c6490ef10d4457481d903a21dc816544f8022513aa2ec4e92059516e3e8838ea8b313ac5ab48cf824e0b4a03cc8cf00f1515e096849e9f43145c2058fa0a8ab08ec18e5453847645da621c035188541de1fc806126f5310e03c8c33a0ee22ba33cc8b711ca19e2616cc2d06ba0d3c6194c2d985a0d5c6215451815a03629a5d34b0281513e00c809aa89b010c06c544b84220762a24c06107b145768ae83a28017002c0635447816a09b299bc58d266d400e01c9002a88b18348834f6d84123db29e3c589278d35d628a8d74a64b196c99252858f4e4a1248dc1f5123544661ac9118a237085488d519584124652a10c5b128415036105940ca67b00e499e53df8b364f7a8f9c0e523e546860d291a0a35f14fc8d751278416) (q (ReplayFast.packedGroup 6 0x321c5dd421984320652400c4eb027620042e941e78572079a41ec83d108e3ddab63c1ad042a148c0ee50c986d24322b62c6fb09a95b0e36b86c70afd5b0633787a0ad7f16d41ea56bd8a564542a8cc1b52a3159f6021967cad77091c20056b982ea432ab5bc7770c9d243e4878754ad6b1d04a1556b3ad4a5a5428656b18a62086e10d854cad5f166c3234421ad4a15fc210850ca14f4ad401e811d214d5ab620b845cad57085c1c5490f921e217c1c156a98b6a4bcab53c66d079a11fab4ac3990b365a5248bc7990f2e245aa8cc1b10055107620e9518a39f41a48e75571842241f2953c0d508bd46660db91988a431ef42909571254d5a9639c873d0afd5a8e333847cad43580cb28569f81da11fab4ed4e90bee16d423f569b8b661bfc2bf56998e8a17e432456978c0e182428356958c1215fab49c6870f415a467eb864cad1f1ef42a5568d8f821a42b45c7c12c815a26057901aad0f14a4216568587860ffab41c04901b15a06229967f815e0362b3ec0af0055043e05595332012043cab9567b815a00aa12fc0a9015e11f2094c1290055029641080a504be067c3e756798bfa104a83ac66720ea20b2b3bc74d0b1218baafdc0e52bf509c6a89827108f959d637e87a0a6cf02e49b3566b80d659aab39c2190a9959c61bb87848bb717942ed857eacdf005401180d8acdb3ef4122566b8b820f62b34c70309b5599e1cd849321cd59968f682d09cfb3a2473984331cf9598e35586a70f41598637f87a10d561372b2fc59d07695976350869f0f41596e39b834aa09f413c39f86150691423e104908eacb317bc3485657829a057c873565582960574873565384120d441c1510d81ca4432b28c5950bed593e37c86f70afd59363c78754ac97196c86256498df64a82b23c60b280d59163e2884eac87196433f529784124a5ab20c6fb0e3158fe37d89178786245c0fe847eac7b17bc9c15297a52e041ab13c2b501ee19c4b138ff4ac77177c2f4905cac731ee43be56378786462ab1ac6c5280501fe37d84da80fb01fc000807cac670dac937563182ba035c0f0562f8c1210bab16c5bd0f4158aea1985f6ac3f4b04b0f415182a2051487381ff035246dab14c21f0541589e85d82a0ac4b082489c53f3897e4fcc25b562380ca0f5ab10c2090705587e69d834f1a51465e10487b5232e0e0ab0ec65b0cfe20bc14655fb8cc247c4afd828ca5c71984971828cac374a5c082525f843e15cc2b5925ea2d708248b580feac330e641ca85770ad2192422e5617a6a211e2a82c5732a095856b0a8c1b186a0d746285615ac2632f41af8cdcac270d6c1b08d3aac23196489c560f82aa07724cfc99d133e00aab05c6a505ad580e2b1856d0c914e4e1ea935187b6019423e4c17982e4d446144b4186ba1eac9c99276928b181c324484f86e24ff20f3c1e703ca213a0f5c85910aa210442381eb06191da639a87691682250c4a287950f36580c369871aa31b15043c24b198f3a1e5434847698e6a463458c87352c162b7c3b484ef167d5836805891320091da646187690439582e10b960986ea431ab03c5412c0b1b7c3c256038bd6178482e56018da6500aaffc5e50bb64172afed1eb23e257ee4488834a31b1cd41bd8943128a1e743ca82b50d220dfe2ee85e720b9050e3da918d06fd04f60a18005027957e60f6846eabef3c6c1f68f32a5bb00c496e55af8e6e56baa7dc6ff29f54a9e39a92a6aa7b1a14a9e54df8dfa537aa67c6ff299d4676330919c893b1bfc24e55f5806640ba99ec58d2679125639c8494a95f1cd4a5754d18dfe5342a45c707291549b639e926ca4930dbc92444878726121a7f9c3971fe5122e08f848aa2af472c8ab49f5a39627d2af9ce0b1c0a0f8c70154638dbe0bf2a30c2f30eee0be2a2fd45f28c2518aaf8cf351c0e110c78d55ef84f23adaaf6ce0704ea3adaaf5c4411c0d2a96af58aa5130957aeaf5897d09d22a72af5c4ef09c225d270ecdf11c3957468c495d0abd315fc4a989af09c6269a6f8c27d04fe09dc6f855e780c2507aaf2c5b10ce5578e1e191e4abc342ec22f55df844e4b2c36155dd8b7211cca2455db83f2142a718c4331c61576613a8ec0a663164c02093309be709cc13d8df2abaf081c88a4d3f9762138c69f55a5ab4a355288ac7b3222a19faae7d5cf2b4d575616090de8cf31ecc33c8548aba709dc75d518984ee4622ae8ce0d04ea3af289cd1392b9f447cac855cd8b3a539a915d35d0b26010491555cb93062a842718ab6ab931dfc2568782ab8f161c7db55c58b0e16342c98f84a7530dcc9d451298d2a1b025cfcbc916ae2ebc5cf8b6d22522f1a9cdc7b32735570e334904f2aa9570678d8dcf07e23ccaac6d58d1ac55296a528dc6ab7f375c7af83f11e9156f602a9028ab7701542c69029806640a4115505b88e6416aadccfdf033136fe01e8dbeab6f163411555b584ee3712ad9c2771d6556c64239262ab5f0db41a455ad84fe3cfa762cc5909de2d6270ece1d04ea3b12ad5c25323d556a61068205179153ae36f94eaab3f0834102897ca9d7567ca754d239a462e7aad3c7b5070956966a584e917714ae62c992b8ab471bac1855113a22619f2ad0c21f049d567eacf879d0f320ddc2a193a8ab3f1814159864b0dba0ddcacec16105f9566e2ce8406ab3313bc2788d348cf71ed433d5597812e) (ReplayFast.packedGroup 6 0x5d344b24521872e0e64b9d42ad872a0e6429e845c8553148415685210552266cba98a531496189cba08a390ad215dc3248399073651e48cc8a411f4214fc51a862707325442a3cc99b14a6292c3d38659142a0d64a3c8a35281642544708a4111ba472c2889700a8f315dc2b48649072a0e6406a9478aea714841548399295e29044cd974114720ab452597552ea628d43149510aeab15a42bb83950732192c06a854308bd5d4e1ca839901aa5d462a184649f430e6472980d51f4228d2729c3950732119447c8a349c97392c72949a38c4e18944d1574586ea5b5a545c4ef09c62a5cba78a8aae03189c3ac513d8af615a41ca839b096e44f425a5609842658227cbc4351f2d14861518520a6e30e641cd93708a430a9c290542982c212f28a4c39b09d613b426f8a4f12ca5c0451e513d82c21b8a290c937149650a48a4913d0a421e9cac5d1c314a5547e29191caa27b28d452585690aee0e544cd864b0c523df2290ca352e8228e452580e30732562cb2188e911224594205843314821484894913ca29350a451a89372e8228e45258395148e1ecca8f91492b1718a44cd551f9462547c2758a4eaa3f28c426f974f147950a649b8395072e0e6ca8f806f237e291cac58a3100ea137c6ec8965147a5c04a14558b80de5d142fa958aae8b291c52797452e9a138451e574d872e0e6cba5c17509ad5d165278a4709de2592a8fca4b2a3e1ecc3d38a47235a294aa8fd7411472292c49b951f2e8a294aa8fc93714965d34ba08a392e96038c10581071fc622dc88291450a2228c404c951f12ca1b4c2778a4eae9b5d0451c865901c60e541cb974d14a646b4523820b020e1fdc4748681228a17142018a30ae9f1beca6c574dae8228e4ba2d7452e9746fc52357418ce25d02ba4ca150e4e5d1e8cc8a40ae8b038c10581071fc622dc88293f70a225d0e8e58a40ae830e5c1cc80f709015cfe0fc81f503b95cf62328a7aae77199c23c51cb835a472ab9cd28f234647aab0cd2312c311e1e07b8786ae6f0d243ca884e8c6f4ebc489812f0c6d3c26109837103b93a267448f0905c23ed2b9ac625222951fea3f82fcae67083c93857318b36192ab97c17503295cb65a784ed18351dc63b887650f415caeb9584f109d62e32b95ccd709de2e0ab94c45108f95c9e103820d17755c960b9831d0b7a1c1c97957238ece4cb2b90c3530eb15c7e2de86fb25e55c662af8488ae07199caf351578a4a455a302c6050c0e1e82988c59326215bce30497190b365c0cb4a84b70d965bcab8ec75f0eca12fab8dc6fd25415c66a1a8451097d3b167628c54a63f159498f5717892612dab8ac4351e4d5c4e0bc96feaaa71becaa957118f3e1e64390442581e21092368c6c50da215fa988c04126214c56406855b26295c3e3e296cea8cb51945b1570d841e05440ca570b892612eab84c17909b15c1e13682690c260d1ab82c5bd0df60f72b3dc22100c20e5c021967aa647114c99140c581420312b81c6a32d29046e08d8140884b109423e531d8b264c72aadc6672ab55c060ba96ff8df61362a51d0e907fd4b66b6196409c6f1c1ca514827904e38da946c3c32d3d207e10b881e8f9f1cfc1a5448586ae0ae4905928d02d90e4e02b83930fa21f3c24292d8adfb170480582448a071844281842ca7a702e430a826ca0074f4c9904ef58ade159c2fb4e67823e0b9c8014e4b85be0b941738e4a9ca7394c16e82e31de9394e73382db1ca55bee37e9176adf33facb3c56f7a262040a1e7c667079e11fab55c7c52d5509c613480f104e142ae85586e2adeb12b40ee40c7814210ec06356f388a2193a8d5c85d1122196407191ab01c6217442d87f711ca0414b2180bd0c32118ab78c2b91db95bbe28c916caddb47b416b46478ace191a93ad27501d550d625f943509755bae0bf870704760c7ab74c1b1092e1422b73c4d307b90cd619a82d6adcb08440ee4129808a04a2081c10303d20422401c16710055b8e0fc8346adc3038c95e51378a26102c27e48a381c644dca0444fd8a92228c27e56df8f1a0cbab6ec73710355b6e1e19554adb302f49135113a22644120f3c35703cd5b5e3e293fcadab1ecc91156d38a8659c2b68c2692a5302c4a9456cf8dfa1c82b66ca35146600aa4b7c96f12d600aab65c587044d5b267bd84431f5d5936304842cac5f17842f5857eac5315e42b5864eab0b381cac28f1aa693117cb178466a5f349fc639862b1b6948062bc856b0c8d44a62bb85690c8d40562e68fae9eef15b42b285f69aa70884b144a458be24e0a47dc2c3062d212e90d81d8908b02640cb483d8b1a409499e48178b56174a11ac817046920e60889572900308141048ae08ff717fc31a469da4024b7a33bc59125f244a22fdc5950d1619220a1c7ab0c4e59340a1448d95a22b4c15c8ace87031a54246430b8b3a4bb20f5d3490451079e15c86eb0e521e9435b883d107223ec48282e90e261d542c081e710960cbc196819f04ee211433b85a5007a08a4409880d0ffe1f5409d84f10ba5079e35b87290f4a0ae441e89050eaa1d5c28886eb11f61c4c2c085c510720ba401e813703d6079c1c088410616525ca17816d0b5605940b588450ca619dc2fd88011eee1a7480a82b117f51a7601e8bb91aa629146a596c90f2e42cc241869d117e1fec09d56c98c321a427bbc21d2ce6))) (q (ReplayFast.packedGroup 6 0x4e545544a098a822aa41a6857b0ad215dc2b88a0912ea081c29f852914e62a6c4d4862b1ae928261ca839b141229044f44a09856e439450482b906ce287a523c15b05e527f636c82f493bf14442a0853515522a7c4ef8ee513d227f44f1c35d2369277e54f857b0ad215dc2b88a4692a715ec2b485770ae2254c72689df0a6a2a7c4f18a47954e13bc76c897493c714fc5398535153e1504554857b0ad215dc1ca857107363b944f489e3097607240aa897520820ab450dc7c50715278e77289e90a522aa428886b313c6292c4fed6d70559278e25886b31dca27a42948a9b041e5aac84682ad14120d740b649df93be278c4f3c53f0a822a1a4f1c9530a6a277c50d89fd0e8a060c29f81551dc2435c54186d913c6279a50dc029003e009400b853f14f6138c4b749fd8a22083c29f852902aa29ec53b90d703b21ea439386b303561d5c50d91f91209277e4a985351c2615047708eef09c6277c76c898693bf15044a98e131dca278c4ac89fd02aa083cb5581d9055a06ac1a989de93c73b942bd802913c60b4cb6b82ad06ba262c0aa8a5293c7291c17284b113c53bbe2bd85690aee15c455e8ac11dca27bc1b089ae9dcb058436c90d69dc313a427089811db30554732c20f03b2394e0fc81949c330e5c1cc839b1f3e130c7c54a418db22902709ce531c2610dc70c4a4785c6291a730c397073639842618e649d973dcc2618f6a9c330e541cb839b1e96130c7a24e13872e0e6c70984c31c313b262fa83fc9ca70e5c1cc839b1e9e130c7ab4e4d9c9a5d3c1cb839b09ae0e64a6c81f90f36143c559974d130e1b940b28993061a210c45c81f50f2e39442a98abc9ca3081c2a09295159139364a9839707364a0cba694d909ae07d40fe83990f3e12040fc879b0a1e15ec014801f004a005c72884ef12f625cc29f81d924f625bc25882d31c9a2562728c9531c0a53641cb839b2506135c0fa81fd07321e7c24081f90f36143c5568a910af600a41cc853f03b249ec53d84b105a627bc726c40b1dfa0b947774e05a9b21e5c1cb839b290a135a4c9c397073653643cb974d2e9e4a0c4ae8a0f09de44045064953872a0e6c4c982d912a65d3c0ea8e050ef212ea702c57b0ad237e61ca839b0dc612ea619c6fd0e39242e75f82751c1d05b62889395149e242c420816d14df14d454f4a4f8e4e1eac3ab4a4b8af615a42bb857112ea2a6c55487271681278e1cb839b1e0e130c77c495393c6264c16c834d0a2215ec2b485770ae207540e7853f0a6a14a42a090d70d66254c5258aa912ea2a7c54d87a9211a1c9c5048757120a211c9058a1f06ce4e541564953869a15ec014801f0ad200942bb8571002e0b4c16a908d06ce25ec4c5896f13020ab44a98727041a45ba525c39707363b842618ee493c7264c16c85110af600a42b485770ae2075486b86b30ef21b8c4f184e3253614fc2948aad158229ec3938b41055a0d9c4d7864f05aa18ac7754a47872e0e6c72884c31c99278e4c982d90a2215ec01483990736278c16982d52e3646645548a9b0e4e2d041b382ac93c70e5476f834d253614fc2948a9f14e62a6c1038541155237f42218d749327075486b857b005215a43bc84b114961b8c52382d305aa0cccba789e91326130c527974f13d2130c1cb8e050dfa5d3c4f4839714a6256427184e713de278c91585312c7a09d413f864d1d95294e107908c949f0e541cb8f1693270e6c1ca8a4f1d92389413a8992949f1bf452989e32c7a15a42bb839b2456293c6fc864904ee3902529c39707360f847c64a4f8ad215dc1cd89e3245658f413a827f0c923b62525c2ed148f0e5476f8a4707c24c72523c3971dc104860208593086644240904a458dfa0c62520c15b097528f60d58342947316342fe880904591f6e2c987da94632b0428b8aac942b4a6c37149c78a7e12d24e0c0330b1a4c4a4cdc5fd086a18c24b2c2c106320c5c3cd96e2926f12ec3bc84b6911b1bf452248778b1621da2d7c65b0cb2271cba08a6e8a6730cc03d452b8f361e5438e42398b5e08e2290c51311190ab6156896514a600a400f8025002e14cc29096cd0a5600941ca854301aa4d22295c52b26e114ce1cb83992aa914864b28a530a42290429393708a43148451c8a4712ca294c15489c10a26102c4468a15241e0944afe452192ca562a156c2a9056a2594529801f002e00a401285212d9a190c15645218a4214cc523893704160aa44e083990736266c06191d32e721fcc129888b142a47ccba34533946225942998a52946325945299371148228c48e18a46946b082c082496592ca544452385110a2a5d0a290c521147125964b28a3d0a7e28d251ec9650c32544452387a90552270472980bd147a490449b4a3d92ca035451aca350c56266a518c3990a424a4c51c4965aa22291c4b28a4b072a0e5c8a48a3d1462293c953c5ef07f94906070912984163f4e92085489f430d647e94965aa22291c89485110552270432d8fa12bae25927d0d511148e44a428882a91382196c3d48fa10cfe238446e875302aa1acc86b51298cea544452387452396290428a9619072a0e647d592a7225159ce32d9114ac330aa44e0865b126e547e1059114aa231d14a8885392c31544629a951f148228d428b8745190e292c89486251f5551e629896729f430e641cd87292e9128f627084ef147a) (q (ReplayFast.packedGroup 6 0x264a50dc22304420db486f47898cd60a823aec215222d1d6e3ae87890eb50d1e3cd879706ca48dc1a34a0f86ce4e12506c017167a034490d4a098ce254d2501c0170da61e6cb1d940293df0d1c1a189e98c264f5a4f1c20d13bf19644c048678ab6219a4ecc36f03b9274e2d585870ba9273601f93a1074926a60fb81fb2429268e66b90431979176e00b873b0e7e176a4c9c22304421d041a54199802e07f407880f5033204a40ca4987922e24624c0c7b5224525ee2c783a492eb082c8eb4973ab6a374a4b4c7c10be21c6a4a0c65b128125861e091a3218925763ce878092b31f143e082b492af17d49fd4941845e0a32488c2492d9d231e37e831c90870d9c9fe4533806a14ca41fcf1d1c1120ee3cd87808fcf38442198e148bdf1f9c03d457b840a569a2bbc1ab2e6d15c630c912a8ad307f42404485842e0e6e1b490c687330d9c51e43979d5e0b7c76d439586ba4942174c53f09790ab6937879527f90aa6122824e82db1f2442740299122214c20595f922b500961b591b0802f0e541cd8017096e04dc1cd8017072a009425b974f02c244f4012839707364a0c00b857b00520e5416984b524921acc0b683970736009426b81f5002e53643cb85512e9a1e7c1cc81fd090225cc3cd850702ca1b94ba79283055a261c5078ab301d628ac10381a505720c34421883f260a20ec4ec82e9069e0aa2156c16d072e0e6c01284d703ea005ca6c87970aa25d343cf839903fa12044b9879b0a0e0594372928309de1ebc4ae897b12b2258439782b9285e20fc420883b118e0ba4330834f0552255a0b6c3970736009426b81f5002e53643cb855102ca5d3c941857b0ad215dc1ca8571157a283425a84b70d6604dc7f8816d15821b7c4f79249144a0ae4a17883f10760ba41aa89ae82db005c012974f0e8a44f204ad49d218d00960128017072a0e6c0aa84b6804b005c0128095153e470c94c913c812b005c04a89e3238644f204ac017239615ec2b48577072a15c41cd929913022ab425a84b71dca025427386b30da627bc15482ad14c22b044e987c504261c9c50d834d06ce07444d78a2504a606941988847120a05b43d38ab90bde5b3c2428a0c82db2ab45608727072a0e643ab875514621864b9e4095802e472c1ca8399073612d494d8ee50d661b4c4c08aad13de2b044c992770e4e0d7442b8b4111ba28c43aa93cd14f500961ca8397012a00940b68ec913bd05b600b839b072a12d4359857b0ad215dc2b8897509de2a9c36986d923962aa44f48a9b0a2a1ea43938a4b05520ab44e6821314360d341b387571352287c4828253249d02562bd85690aee15c426f84ed12e9009652d84e312d1005e4a08095004a005c0b684e309be25a20b6c017004a14d44a080951302139c5304017928214d401295412a86025400b8a03122227bc50482ad03ae074c4d185410a52435c5068ac11dde2ab4359816d05ba3982501c53512820094aa1801714060ab4504c1d72d55280e288904293cf5b5447449e3930213a455e49df89c2138c4c3497395222a2c4b949938f6e1eac560498b812e0ffa4a0c535128200961ca839707fe14fc00b802520352506504974d2e9e264c4b440958a6a005c0e681d303ae262c15489cd055a02f4288857b0ad215dc2b88a9f14362a9c4f1954309de25d442787c9032e2a8c04a940d1281262e00b898b13be074c2a085111dca14a486b89e90d66292a4efc5770ae215a42bd898b12ea2a9c2778a6e9317005c4c589df13c715ec2b481d30a8237e24efc535153e262c4f485110af600a44ef971b05a646d41a79249143d277e54f89e90a22278c55449a383a60734846498b8a6a2444a92954292a717d438f4911872a0e6c52040179222005c4c584310ad215dc2a0864e8b5f1acc38f401f8f6a1a0200bc53f0a6a24444a982b70052007c012801714f6138427184df150625bc52b90e514061bcc2d7874513cd16be1ca83970b5e4a9c53f45af94f62a1c3d485110b5e14a453b872702aa231486b89050d66268c3a9498b872a0e5c1cd89df1316294c21e8a671c49277e1cb839b13be386421b8e41098638ba533c4c31c3d294e1ca839707320e6c765498b888610d44c549df872a0e5c1cd8f8109863dba4c5c39707320e6c71584c31c6524464ef974f2e9a244429a8029003e009400b853f131625ba4c9ca6109de299a33cc6590cf1262e53d84ef150524464ef8953122238144ef4911872e53643cf83990736135c0fe848103f21e6c28786e52e9a5d3c28889111302261c4bd89730f5e1504205898b0e4e4ab442e88c90cc2255c81f82a892230e5c1cd84d703f253643cd89932e9e0adc288857b0ad20e5452984ef0a822b0448886e313de12ec15c81d5068e2892488c1f503f215ec2b485770ae249ec0b0837121ae26bc15686b30c562442529c39729b21e7c1cc839b09ae07f424081f90f36143cba78511157a2acc54b82070a8239442058ac9116222f444588a110be47c48d089d914560aa41a3836b24e92826ba78a0909da13c455e4a09ae9a5d3c4c084eb130d277e2bd85690aee15c44ef854114122a9c29a8a9f2a8613bc4ba81d521ae54943714a0994de254c4ef85410af615a42bb83950ae20e6c5048a530db212ec0ad89750e3e13b42fa8a5a94a70ab41ca839b13d214a452986b314e7075425d4a539536) (ReplayFast.packedGroup 6 0x47450a898d131e0d4c4db8659069a054c11180230af2087c11083231d2208dc4528efb08de10bc44987f92aba2424296928f054202f47e342379046208440c880b046e089c2c39062931b0c841bd8a4b054e263407187b70442293c8c995d91361293e07187b70416088c2b58579044246d492891931362144442e80bd11225744324877327be1d9c1bb89f11e0a071c0dd8a4f1aa6194c23781ff08120594a5781f109f22aba527c29b0f42453c4c184ef09c62b0c37d8aa09437285408e8a1b149e0d344aa82a7144d293e08e8a151436292c07187b7232602f415382230ad615e41108a271362574492486489497054c1538a9294371edc10581530446286c8da9251146228744c98a8d0a2a492454c4a3190b6239442e88910fee144432c96e1232e58448d5891528121a04222806f076e17142028a549437054c1a68955143a265c13d827d244d28568ac811d02a62a3c1538ab705460a945218947135a28541a6835112aa288a50ac2090cb25b8413f913886530ca4181c32b06020c0c81a49f3ae42471c34b49db8f56423a4eac56b0af20884b37864b2ba226b212bd66f04ad27460719296939f0ea41fe49cb817a464a4e4c16103b519ee33d911f273127161118221287526fe1a98996937b0824ad349bb933229441ac8a12937326941a88a1c931b26c45248351144d2556111822106860d140fd879d1aa524b62be856b1429247e10496108d2f250c4c9893287330d4cb1042578ad615e4110864b04ab57444d0415381ee19c46a9411d8d2e24b44dd8a4b03a206fc0a9898d04ae0ad41cc89d1138a275431485790ad6192c48f8223043e0884088911b0f2a50fc1a582d9137a379c7818ed51d4e3a1402a803304aa04749a5492d873227443de911b14951a5e4c689bb04ae15e42b5864b15150e660a989bf137627145258a1b0446087c9288859236a210428c851313b6273c1bb9249225a26e44de89cb09c61384a95839884af26ec4e28a1b02a626fc4e4825713a246d428885190a26276c4e7912d035a272c8a784e312a9095e4c689bb138a0acc49680c31392292c48f8223043e08843e389f30e8a28c43bb877b1bee37fc6f78e3f0aa21a2c2c8869705be07cc71d86c12cb616ac47789bd04ae22fa518c98d13922a2a4f9c9c91376263411089d7ac5257424e4c9bb056659ba4e1c6432ba126ee52789f3150e286c0a989bf0a860df442a884714c225548df89d11386190c5188223249226f452583771372286c10f84eb09be275c4e596fb225a26ec90589ce938746fc4e88a4f1392270c26f84eb139659244eb4a61949e298453b89c909da270a4e4c9d5149e286c0a989bf150e0df442d88e504464924548861915362724890821f2c4d2a6e32c9590952327cc4c68a8b8442574253bca4f0a8627cc321923113a213b45184a4f94ee27444ed8a4f139e264c4de872902a6292c1bc852d035a26fc3d58a1b150e0e0c42b88dd13e6453c0b0895509da270c1d484bf0d66458c3aa4a7793b6293c54589ce949f276c527851514ed293e4ed872702a626fc3d58a1b150e0e0c42b88dd10ba214c4f98a4b131a471c52786190c4e1acc4ea923113a22a4454d89bd06d606ac4dc943f21721e744eb96590a7e453c4e184ed12a92a6e4ed872713e645fc2048a978a7e118a548d23113a2292c0a987950f8250fc4eb84eb1386296e29f816129ed27ce52d89f314c3470c4e849f382a626fc06a892d14362a1c5258a5b06ee26e41be8855108e21743fb8223249226f40eb81bf03a202f4013821f251e27244f989cf241626ec71b89cb09be270c1d493f294b726340a989bf01aa24b405e8a871436276c53087ab211e21743fb8a8b13a24a3c4e48a9114b643fa548c15305692a2e5438a1b131a054c4df92310a3e27544e486272c212a1e0a989bf041a29de8df89d094c3276c4e7898d14c2189c4ea89cf02a626fc50d923113a214548da4a6182a626fc50d80d5238e14544e892310569292e5308a4b0ad615e453b80d515070acc3254a779436263411095d914ed29fe32c8a7b841a44e253bca1b1c2d29865258a1b131a054c15a892d14c2190c4e2966f14df030c70b4a61943626341108a6114cf576470b4a61931a054c4df89db0f5624b4847885d0fee0ad45259629246227443438a1b017a114c94789c908fa296e06d91929497286c4c68a4b14af09dc7b04a4b84423b0450dc98d02a626fc1a8835f06b626f44ed8a1b137128c689989c2873325544eb96fb13750bee2fa824e82a726341cc815306e226e20a9c39902a60bec4dd439982a626ec5188399137a088c52596f11371292e111856b0af2088417a82b11d621b7c13b86491e25054e111821f1c6e272c52289d702a613a44aa41538446087c0a990db1375054e52581531371294e3d386270ea9292e52596ab05f70e644de82b90562263417d82230af208847768eab27be09dc7754a4b94620bec1cc89bd0afa088c110815313720ae47768edd1d56428c5258eea82a7088c0a9837105e5292e13b898c94630d341118a31137229060b082f294630e644de835513190bee17d89b92c12276c35b89d7073226f4111856b0af2087c52289bb0572263415889d50c92189c77542fb8d66088c1b8816105f528ae1119416944b0ae4b6f830c943f056c17c4399844608841cc4993836e))))) (q (q (q (ReplayFast.packedGroup 6 0x28624afc223044226ec86f8997044608844dd90df12be46a45118a61144e1ecc084865b01aa05a46f8867f11d6217c5104a6192be03540b48223044226ec86f86431c3a265a4afc223044226ec86f8a610212088c11089bb21be0acc51382af1426196c50c8169041a44e4314899682d305a44dd895f01aa150c0f08a8b0c3248d2545c1691376257c2a192ab01aa2cf4111822121be2a7c4cb8a8b035a26ac39791a9135a1ecc79481090cb615f42b58579043e15cc90986e5063e265437589b513760934b00495f953e088c11089bb21be265c4af83231dc5257e54f89a10af215ac54586750c9605a410889bb12be2a7c11182211d5a0b6c4c785790ad62a2c33a864b1daa163410f8e8d1376470c4d6816901f615f401185732036371c9e184eb1047208c4da4a9f951619d4084856b0af208845538253153e192c8784a9f953e05a2553c169154e2a7e06a8a9e954f2a2c33a8223044226ec86f856b0af2192c50c8629044209cc76a4a8b82d2088c11089bb21be2a2c06a8aa7155204242b585790442289c325825321e12aa61598168954f05a4551c2b313612a2e0b48223044226ec86f82b315152a7e1108a9184f609cc6fb4a8b821208844d88a2704a609ec6fb4a778a8226ea4afc541121310c40f081df1f92420447c45ad9e520c5a0b4c95f0b5a29dc1a8834f15160694104810901c2088c10f898f1212208c4a789b30f620e1442e81f102ce05a44ca8e37134d2a2e4af8a77069e0d444dd8a4b0f7626ac87086df131d2a1e4dd87bb0c86414c4d54a77950e257c5148a4313320d544f089091046258c2778a4c9453470c4dd4975a46226b22d6ca8712be16b449a495f94960ac411182211376437c4af8a291426265c1ad882313b9257e11182211376437c53b895f150e284c4848974950f0ac45254a77844608844dd90df09de29868e18a22949726ecb048a1c9467030c314903092eb27741ad899686571ecc4ba411d81320472181c223043e1edc928885d10aa07c452588c4850f0424143892b01c20cac519899506061edc15889989467088c10f8e37134e0ac44cc87b724a228c442a8a331365288692882af1425287608489fd850a0ad24dfc65b0f66487c84b49bb821208844df89bb14fa26ec5488a8b137e04244fe8a61142629dc3d58a210a2226ec2b58579150e19249188a232122291c42e8855035a1fdc83492ab12662a7c7e390ff143a47ac13a928e953f042454dc0bd23292a1e4df810913fa29845098a770f5626ec1108e1d017a2a1a548ca7713fa298450987ab137626fc084822104fe37c43158a19150f03548ca8932944329844dd8a77137e27f45438a131442189c3158a27143248c48da8a22944326ec5108a8bac523d82510c9fd14c22a1c50989bb14ee3d7429c852d1446288410691c6950f26ec4df8109044229f61298ec0937729dc4df89fd044608841af8a3d137529de4df89fd044608845288a7706a229f253bc9bf0212088c1108a7704a629f651e8a2c94ef088475849ff93fe28c45144a558e4a1c9c394951a948b4944b10894694832154834885d01c20824862830703e12636197898d066126fe530899713fa26dc4df8223043e29044c78a552de229144ca4a4184462902530c223044228f24dfc223044228f44df4a558afa088c2b582d929fd293eacf8a43040e258a4dfc9bf1331292e3729514948f28b428a8a209473083cb074a338dd22312518c223043e2912512c98f1366079c4cb49fd8446290415889fd146228944f84a318afa088c2b58fc12dae1b8a512c109044608849fe8795068a277488c898e93fb5b5c2be82230ad627f448486e31f8227e250dc797142b07d41c549fdadae230c40c8abe9373088c10f90da931b09648614989842e431a4aac0230af210ac53e85130a322abca578ac4926328cc06189989213088c5234823844627f240cc98909de2b1a2d6c35112550c9e369871e864b1ecc32c910b251d08de263893e82a70ea4232411d843e0bea084ca15023a042415282a3044624d4153894902a624cc4c9895512860d348da8515249225320a9c153127a196449587b7041a088c10f8351236a494489c851110b2217442a86190c4e21044488847129a08dc4988e37127e1384271894b2df6249a11bc153127a08dc06d81ed03de354c3cc879d0f060ddc512892e846f11bc11b840906ee52bc497920b128508de111821f04423bc476083291d3104260848a15023a054c15382a3149228dc1928999149215ac2bc82210c92294411b95d0864b038c32c87b31332082c11083250c3218a48c48a33017a150c08287f3111611bc204914508ba0ea4517432581c619643d9820b0cfe489c47480c30fee22445198107281201bc1f483b7230628ba11bc6272db1042650a811d1436263411b820b0f6e054c8da92511462216c472885d0fee08844d2832701b6354c32991390d0218a48c485c514da02f4084806f06490c9e10587b7236a494451889a510b6239442e87f704424af408391c1017a01bc53691890cfa1714192c3f31952296211bc11d14360c8419280e3046d0c960a989b8846f047450a8a1b131a19641a783510f6e082c111821f0442247411b8e8d1d5a0c94193881903e2201481a914311d200e42d6869914722a6a40cc223043e05941808317132908de50d8351069e) (q (ReplayFast.packedGroup 6 0x280211cc7a902d20d340848223043e49448da919510ba215428c8515017a2244834823914da2a3450281ad290238dc4b884e3151108e608491f1233a47ac8868603110a1f7c11c43b982d20d340848a43151e1eacb10885d0fee22441e0919d043e088c5058e37153a0ee452f806f0be6093a512c169069a04245128a43151e1eac33091952c42217442a8857112241a446e91f123d6289c51189c5132626b43928aab04f2231491c84f91481289e0848253135928960848169069a1ea45129251236a465442e88550a32145405e87f7112241a41e0806f005e21c45368a8d035a52044b884ef09da2a5452c85f1195121c68f8919d23d644341f48603110a21f43f588712642138c8164a25841605a41a68109146e28945098993133228fc94a8d75116222dc8348fe323d609e49474a25944e28945264a278212198452a87a90dd623b441b95ab13312896190874502d2088c1bc816115652556111821f1c6e28c451d84e1149925264db8a25132920ce4eb894902122a4c3308ab702d2421456287a912aa29241b389b1144e1ca412991eb106a20cc45c88910f264fdc8ce86e5098e2abc1db927d1541255655b8a93210a2b143d48169069a042492891b5232a217428889550a2a02f44488aaf23e206b420485092902123cae5508582d20d34084837506de292451389b124a2094c9294a9f82d2088ca548c8693af0884842966f153e470c4eb4a9fa10a41fc49589a1134a266454f91c3136d2a7e0848169069a1eac8ca962110ba215c44888dd23e647c44d5843d0876264c54f8996a10b042414285392462087415a5083a23224ca840d11914453f8629681ad1fc141b62ca8648a0bb14b4067841f08bd414e034941aa0831464845503f836e473281ec7bf275140d661381daa0633b740ed49d9835627627f0c21121053f7e45e885f220514be10987bf06ea06b47ee852f23fd121e243932e9fa303d40154fc98a7a1e127cfc0d128953e3629481ad14713e2e247923f0a4e53e27c0c20b210d3dce26a91e50dfe0b4a541c0af0096113c06c859d0c122a0a09fc001001204fa147c661051d00a628b865900513dbe3d386252471207628e855103ea48fa2ecc5192e69175e40e82388aab17642aa85d69ed700c49aa4f578b7258b27a7c2490541126624c86a502693d2e29f81ad1212105c06b845e802f005cb8646d1802e1b427a2c01725b104a600b81289e2f005cb174f07802e5b0a781c0172d653bf600b967c8843005c2104efb802e5a9277cc0172d353bbe00b95189097005c4254ee5802e595a770c01720d93b7600b921a86ff005c1bf4edb802e57fa765c0172c9d3b2600b965482a3005c0a84ec1802e467a757c0172b713a6600b95e881a7005c0694e91802e4dfa746c01727490b1600b82c49cc3005ca3b4e51802e4882726c01729c9390e00b95449c83005c9434e33802e548a715c017281d020e00b80829c4b005ca104e1f802e4ac270ec0172539386600b90f89c2f005c8db4e15802e49a2709c0172079384600b8e429237005c48d4c27802e309a0a4c0170291382600b90ea9c0b005c86e4dff802e42120cdc017033537e600b905c9bef005c7f04df1802e3f7a328c0170ca1374e00b8fd08057005c015457f802e15fa6a9c5170cb218943d38727005224343a94d0f86ae482a5a0d38d01d52b2600b8fff0c265b0a563c9ad09d62672552c57d0ad615e42b98aa494e3251c4a584e1127d25be013801d004600544b784e314e12b0e29f9132958327b428a89ea957b00ec1d04ab98df64e0a559c6d905f12ab60848a2f14be496452e4aa98e1651624afc56712bd2a9e3d3922487331eac1cc4a9f8f565c8200fc65b003d2a2e0769728950f01acb7e4a7d8e6a3dd2374c6f70dd129dea1f816894df16f4b7343cf81ea0f3a19ac12f0669292e39a94ca9003083440048fb82ee23ea185c44d061528a637b963493eb0db4aea44258cd210924ddc017050a04248734975a7ba12fa080c20b0201257e2b7951c921314944fa4823ab865a7a374c56f29b918b62dd90f28b5b15e411085fb2ba114ee2c5862c850f04244ee8253131d05a6084895f050e094c11081691d810a1e00b853b02d226ec2be856b0af215cc14382b3238626b44d0966f056226648da85110a2607844d5912d02aa57a2143c53b0b5a24ac4af8a87034a25d410581690446087c1108ec11de20a1c74c45ad856614ee4af8169021215f42b585790ae6292c537853b14ee1ba44cc89b1132a196c3da8a29135a494442a88470b5a4aac0d689ab0e5e482c462898f0dd6208a2d6c6e9149626c40b48a6f133228a44d6925110ba22e4106856b0af2192c4d0908b0a2616b44d546e982d208840848a7d12bd14ee4dd85410af215ac525853b01aa192c4dd821f0446480c18c45ad93763f7429781ad0f0a12acb72453b949608444dd853b0a5e485a29dc9bb0446087c29d85430b5914ee111821f1c6e28c45258a6f0422257c0b489bb021215ac2bc82210c9638744cc89b1134e26cc4d589a10cb61ed4374872f1212231429d885524a226b2537c2af149528860d28d0e92bf0424142895f14420ad4b0489ba94430ac44dd8a2112be088411190df132e05a470e966f2462288c05e89330212284c530c7b72329288611182211376437c4cb895f126605a4321966f14de) (ReplayFast.packedGroup 6 0x13ac49c85f3130d0e66110816900ae0b6408e856b0afa0e4c37191c30ede428c1588667069a04241cc83c10f6e465405e86912ba217cc56389b287830ac44cc816904420f04ae843998ad615f437191c3148615ac2be86e302d2428c1a681090442470c55d89ad0f622a6cae84393823a0b642f887c100ae199c0b486910eee17c41588a770f364e0a18fc169069a29446ba8a3e823b0b64084828502d215f42b5811d063e1b8a08ec6d30239095e107914f02aa394a08ec257023a0e642bc816927be0e4c1e0c1d10781103e3d986808727015c0848027003a008c11080152ba2267c4d8892b135a26dc07084ed129e0e4c23384630966105c0cb89ab00de14547c043938a2212c47c0806f032d095e1cc857902d24f7c08482210da6095cb3789d52ba226c449589b70cb6082c2ec411d8992103c1c9811d0bea15e40b493df02120a1415a89592cde0e1c85a87210df625bc2eb84b30781175e01380230af2175c47c84ab1fb610b22ebc1db09f306b49f94393899217d42bc816927be0e4c02b440f899217d41cc857902d24f7c02b840f14f20e4e1d483fd07860e4a207c399156e251c36981090cb605a41a6840f157d132625883c0881f1894b128831148510360708f808783088c1dccee305ba39621ccc7c30a960b640b4877912590e4e02b8169004e1174233841703a24fca1c8c2b100ae1f0448c81692c5218641a683790a7e4504b1e8a5d14d24fc4517438f82d20d342be856b0af215cc4a389af05622afc5218a770f56276c39291c4863f0dd415a430783ee154a11bc10904a603841cc885520d20a2c32e865f0ca605a41a68847297e215c46e87290f5608242f986910c32492c3aa80c10b22220c98340a780b2144428a8c87128d016649a87ab02d20d341c1885711ba27cc85c8619129617c4348405782d20d3408482370cb60ee402c80a701c20c7c02b9625257a46d4928844510ba215442d87f720d223941e09097003e00bc2ff8279060d0c7e10580e10f66196c449888b23ce20dc3fc88b111be425c08381050a924b14340802f088a17fc183c5810d3a18d202bc23700b2029c30f83b9041604243d9865b224a502430191f30bae015c88a84f709f20c7a02bc1090c361034207839101c20c1c8828f81281a4fe4458802f00ae16042d488a10c6a4084469872b014a0e4c27d43078212186c27b84f90992082c08480e1076e1ecc084865b0446087c1c786811fde23a446f86e5098e4c148348165060e0a321c7c5810b520f9c7fe88d311b223543e887ef0faa4b7c2ea800109c20e3a30dc40f041603843d9865b212e5ce441a906911721fdc46f8549020e4b14340802f0b024cca2ebc3b9014e082c11b87b302120884902854909ee13e426480bd23120c7e1db81090cb6088c10f93250cfe484c47486e5098e4c140b28307860e0c7c26d8a068993082c08480e10f66196c94788050fe645142649069118a0a3418385d68c07029c11b80590c3e44941dc820b02121ecc32d861b106a23a484b92c50d02160437386030cc2220490288ab0a361522373c439087a5032330c7fb1fd6180a30fc61f02d1186e08481690c36187e54c8375146d186e10580e10fee04143d988b90a924494050843b0a36229c43796790c0626fa053c05902d22534053837512690c0e24784d6814f01644a6893d077204240b4834d24a2217444891f108120c0a02cc23707721ecc084865b02d20d3402c893d014e46d4928820d227214543a3885d10aa250c46288910dca46741db84c724fa24fa053c661126901661dc820b046e1ecc084805923ae038432d867f11d21fdc083802f11be41a444880bd02d20d346ba85d90e8a19d42b5857904421924ae8810910e2269202cc6270212196c10585d901c21ecc4d287df228e0424070865b041617643ef8835051a425c30d861f0c4e1ecc02c88930ff2041c0828055123a20ca02cc10901c2196c10585d90fbe20d414690970c36187c31387b3224a50241c880a700b21b9c1f58833251e50343f985150e8e231467c86ef0dda175a373c109106a425c89280a707225024070865b051a16ac30d861f041617643d98f8107ce14543a3860319f2232443e86e7119920ce4268169069a0424017882725be1ca43f688c9014a26323efc61b0c4e082c45c87f711224a540838105005e4494050900087730ee43ef823720fe20c60b48109157e0d9c84089ac8fbf05a41ba83b982120ee411b466182d204241b3908312550ee633a89fc846f08dc15888328473094c75b42379066275c0b4834d021208e449e8947126a19843db9251236a217442a8511112247c48ce84090606253428a8943035a264c2848933091e08dc961430382d204241b794af126624ac92c8942847305a4084823907720c0c55f8a8f06de288c4d682532bfa47ac2048831295e21249318aaa860704240708169069a08843db9195017a0c0c54c89a52382270c5364303821205a41a687b7232a494442e87f7078200bc42a9069112246d433091f1233a47ac886843b01420c0c27b887086070fa402b839100de05a41a6925110be21543db820b0212038447684c7205a21e4439800d10fe180c0d087dd060629040b281871fb2256a1dcc169069a042451b8a5106de284c4cc82532bfa47ac2048831295e21249308a3e847328941dc823912aa))) (q (ReplayFast.packedGroup 6 0x594a07fc16906e229440848253124a03841a68667285a2afc928885520d20a2411b924b01fe00cc02a811c846f02f4061831f15090596084825301c20a1c111821f03e2059411b8317142108de10f8221046e0c0474542878212094c0b4834d106a2134145878f236508de11182211d5508ce1198237021201644978169050a0dc415a42378e8a015c11b893b050e59bc1c94287846e24ec15889350f5605a41a68947148a1464106885711ba27cc315892a846f016449782b1126a015c333892b046e02f4918828712860c7e20b852d0c350a1e0b4894700b224bc084925906d624ca11bc2372462251a11bc92b056224d402b8169069a04243d49091041a215c41588dd046e0a1c4a587c10be2246430c828313e6094c28a8696850f13ac49c423780b224bc2f98237129654942778926846f01649fd892e84670c7c02c805702d20d34084823305620dc41b389f1131e27741438627144226fc4f5851f13d908ce18f805900ae28741cb838f02d208cc4c9836b158108ce288866702d20d3408482330992154c49189ad1486288c11b82090f560e0c89788552b622aaa2a9c667046613240b4874506f214542a98a3f1356291c49082372a4a1f044bc84ef1561154e20b88f721361e6cb1e952515491326288801d0ae6154c264423382d21d141bc8667069a15f42b585790ae60f7c30182090f560e0c42e85ad046626ba2d6c20902d20d341c1885d0fee0424070821f232a041c05e806f0b5a093a30dc47d03f607dc4e446038a2200742b98a430a2a28fc2a9c417035a142424783db08f10e3e50e8397063e1d1402c805702d204241108553132614b420b88f706f21c941c789991426094c768438f863e05a41a6822304121eac1c1912b10ae186446e84630eae186c1c74553821205a41a6855313321a744f08a55148628fc1b587a9142606948d985d7a44621322a9c169069a154c8da8aaa8aa708243d58169069a471c0b4834d021208848ca91b5017a46244d644c9804e00740118015133e2ab450b4397a4620c7a1c8c72506950e3e35982f8863f1d1402b966f071e0e4418f8a1d072758a42b580230af200543e389190be60ed4828942d08590e463a296292cde01640b482212ba20dc44c7438f8e8a0884b37962904a90c7e0b4834d063e26645218a55065b18ac10596ee863f05a41a681090f56465405383968467042407087f709da041c4a7806f2a0504763ec88132b6d029e28c91b480b308cc15882d904660cb40538169069a042402c892b13320384104919106f9016616c8233065a029c02c966f023a180c7074059872227143cd816906de0b64119832d00ae199c08e923107261a4430c838f02d20dbc11982d9065a015c333869100b218644c980a7041605a41a6810914c20c7a1c9c2330d16047411182212ba2186c782439182120b64119832d014e05a41a6837923860e441298933142629845114391823a175a196c7c90725029e11982b1017a08cc08e805702d2029c54f832d072243641b78919046604742be82230ad615e410f85730be217cc18c86e70c062b1c4da4391817a0884ae88f351e623cdc3a589b6865b05a40ea82231e09029e0538233023a0b640b486190d160cb4b148a7706f248c43cd8725067a264c1c8838f957e0e3c35b871915750e46119868b017a04741c88719149a13bca408962872308cc34586190a7e082c0b4834d06fa215c46e87b7017a08cc16c84c9156a1d5435b914f156225e427683908993082c0b4834d06fa217445c80bd023a4a5438c914f10310cb60b4834d02120dbc8e186430ef624c4104837d10aa211c1cb832d0992268450c926314e913260b4834d018626ac28991b4872f26b40618a78865b05a41b7810901c20d34110925110aa41a4423839713422864129828b0f1e13241964397835a02f42be856b0af215cc061912d229e3a62053c233023a0b640b481090446088449582b1126a0e4c053805906de470c321877b1266251c49d825324b2250c1cb8fdd08823b1c2548f0480b30b641198393126a05a44a6962914ee0de491887251326251c4a1820d00b10e4e3ca87bb14ed029e49a80a7040208342a98946814f24d449580570466199c08e82d902d20d341be8855108e0e4c4a68a7706f21c944c980a71285016602b82330cce145402c439382120a140b4836f1266498c4a187691ee9096670782df1bf908ce1c9811d02d2088c50e838910860dd41198eed0dce0b7430d8e5e846708cc30d82e7145508ce2b585790c9204742eb83930212088c10f8603132a265c48e89b70572096435a86b91bfa3a3c775823310124cf2373c22304423bb448589950572265a34ec20b237e290a32fc7a70c4a4b1232ec7ed25bd0e4e17f8393023a04242be82230ad615e410f8573044228c44da85d706320c5c129879b03f20d2c4ff4635849a1c7a30fc6fb0e39186e0e881688727186c0848285056a0b643858223043e0e4c71b90db129e13a44d3461b823a05a411182210c363bb448582dd03a2397a30dc109023a05a414282b50bae094c1c486b702d2210c1ba8a2c8c0704742eb8169044609d416f82e71bfa074451545d78446088475584c985be3afa1e0c24d22a90e66b20879528550e4e0b4837506ce252208ec11d05b2015c0b4857d0ad60e4c85186e323860e644a38a711296) (q (ReplayFast.packedGroup 6 0x328281bc049032d40b660090218f5e1e946d850198b2e1d8cb15473b86961cec55650138b2e5974371500dacba598c25d50018c164eec9f58ecb0ee61c727fec5952ca2580c3b987672c553fbe00883b481cf039c70a4feb8c4e35d27eec79f0f321c727bac7071c813dce39d873f1e2d3dae3d08abda06e2af27a5c6171df13c466f383ef1ef93c266e78eef87de3c6a75ac79b1d69297e52f96d09ddb1ddc2cd8ee18c0a1922763c0cb1dc133863098ce09d6b185c38044bda5de12f274cc12b13313a3e3a0946c9d172a84a5b4a8d83962a3272fc59b263e192272ec6450c7a1c0272ad65d247937f62bc856b0c9135de056836b04d134c63318f0725fd29b600c8a6c8e8714243a144d189a2242267ccf5707b61bfc7044ce1867609aa632c41b08f925be550972307b111d64b7847503fd24ae3e2892a9843414c1ed4be98422076a59dd0cd2cd92cde98c82d2966318e43dd863f0ece2b1e38087a095571e843838aaa950b2a1472e4ac58f7259d207fc1e301fd2b0609a802a957f181c55ec73b0afd2aee8fb87030afd2ade1e485c2956b4f6403d4ab3840e2b52558c6d1293d2abe8c7834b155b1cfc2bf4aab9eae41ca550cf5707b12a7e6e78f3307d63c92380c7050e0215fa54ec2850212098419c8df103fd1fee59d87fa95373bec54cceef0a192a5602593e4952715d416b4a8f9e0e527a546d34701b20604a994a898c221e82542c2dd1dd529de38487a094eb182c2bf4a7187521932536c0210301289692e81c703762892530c339016a4efa52fc33903fd297614281090ee618f432296630afd21ce4398d3494b31d9c3b987a094ab1ab43a1496f80d225ba528c20f03b10f8e7a48f5f07c63d42526c651284d292632787310afd291e765871a948b11f4b358dd894873c543888f10948318143b8864e947f02b44f78268942f285c3244a3b9caa372a51bd1ed062618142bf4a1994323d22517ceb91d6610cc75a4a2d83fe37dcb364a2b83f607dc0ee4a278f361e5438d49cd839a07040ff47eb83164b744e6886d00121fac7b54067a02207140338e12944b06040ff4a23841e225a50ec5a91415267e4cf8f6294333d742198f5487cb3d446eb83e51e91285e7658dfe942b37c4b994a138ed65972508c04b08b20362505c58522b9281ea9980d8911b17c43e090b5111a549a502d3830e3e166c7654a01824e00aa4ffc113021607fa4fec2110356076a4fcd3af05a205dc4e448d591aa3c1a4fbcdf1202527ce25384d693e30b24133802a93db12b417e49ebae5603aa4f2ceef0a1527868ee897893bb04ac0c049d7a5de0be24ead2f504492726463831d0b6617da4e2c5912715270e72c89b789663cda4d0c9a1217526d627a97192675031601c900d018926c632884d6935f182ca5640c5807203124d5c6952599269e37d94da816f3c1c47c40b3816e02cc80449a59e6e3cc43a58f3493434a8c9d8499f85ce398a4ccd1ed05a5265e4e48378932b139c6d349938ea2155a4c7cefb0a19176e2ed87a0930f244c89f907890ff21fc27584e519e9107e20f850892f331946278c4909c2312a0d9c1b3035e00aa4b8c4df198525be26989f6927f06340c7893f037241224adce1d022d2556108927082a305d41078151112e06440468edc929b056c4a5c6d905f908ce16083650465252627084ef17d11076247841c928f123c29292a292870ccc489493f80ae54cc70b493d93760a8249dc29127a524e608a81fe926b0cfc0ff49338b1e43da498c73706d21e02497c5f526f524b6328815f284924ae37e871a924f084c0d5836703b1248e4918c4d188a1894628492585ce48aa491d46f1ac218ac6c3442b885610a4308850a92433b740ff491d8df61c82484d66328ad23e6765871c91b3414c1ec48d58c1e2b22469c21f0ebe1dac31e90cd0afd220e2c283a491031a949b0487f99ae1384669487d901a1f5499a487980664c2a439cd3109c62eba438c4572861212627080ea906f09fc22192b890670fbc9884831804209ba40cc3e70e8d20264348abc8ff72b8456e84e115c91fb66628cc70a2a33323efc3f126391f66117824e8faf21bc44a937c8f1709341ff47698b6a0f723a3c4c30d821f5c969472b8d165a82377c6d90e391bb66c18603179d050601f814121420e82373c5e30afd1b06261902c8d3b3084611851518511a5e27584e11aed157e172827d044e204440788f311ae1b042af90888cff0a9492a461b8042127a301c4e309da35da2d6d35b0b26469c80c45718cb21ecc892905f0cfd154e0718659233513260b08f08872f2cdc28a8b308727350428a8d48871f4fd45ea434780b233a218fc5750ace192a180c7e91ed50a2e0079342851315c434842878a32410a11bc1ad12120ecc7a54233868e548418d87951429068e3469692833f18ec320857e82cb18f43228eca823b03c407a8e1681ff3dcc0bc84d680b33384671851719f9015e02c81690466015c4a68377125d015e119805900ae05a407f89f9023a0dd44f0411d823a1edc8e189ec823b05a41a6962110aa211c4c7810901c205a41a6836f13ba498c4f591bb2382279207fc16906ee08cc0b480ff04120dc452840ff846605a407f836b145903fe11989b700b20424070805702d2094c0b281a3034a067c55a837114a2287407f87f31fc641a442d828b0f16) (ReplayFast.packedGroup 6 0x2ef29aac3c5083215fa0e7c1f926a9070e0e781c303fd4cee3dd933b0d2151b61818bc4a8b31c7c25396c4955f06bc557545784463b72a25c2e326b9510e0e581bf03fd50fe9fb92189d6b1e7c75a50f58ac643d2a1ac2d52a025052a18c4cf07f94dce9b9864ca85f2adc6fc53cd8f3650aa78ec7c32d9d38c60d6942e907f3c7441f8e31279950be2948be8a7a34f44a17949116c950be27284f116b9396e72d82dd1dd150b62cd86050ebe1922a10cb09159e138c582541b9a0a2e3c2718cf6a3c7161c8f18228a82f183421353b399ae2e0c2718cd289ff12ec25f943509fe4ecaa07d55727ef04bc09581fea7eb4adc35283b8a7e30b7c78043bf877e510a0cdc19b0e3d2a26a80965c8c1b18345444a8f8c1a19b454753eb89464d229b2ce2b2d3d3e264e9858726c938b671684371f114e967bd93a51f31408e8118c60a7cb28a470892a6a7bb450c6af53d9824e5622995c7751cbd46de2b1932aa27744ec8db53d198922d5c2748c4ea79b3c747014deb808237aa523c7b9148d4ea63dc8780a74b10dc71d53a1a9aa25d2971d14325c62f5a6f5c039007a37aa90dc6d50f09408e1d4921a877f408c1df52a78f724a9a9c5c5670c914dfeb4a845ea6fb38ac23f45018a0a140422f53738b361dac302864aa6e31e5c88053618e022eda323c5750c8d173e9e880ea874b16142e783a4a6ab07d40ec47eb87de1faa4f8c22113e1234e32288d2833307dc0cc5333840a4cca087c0a9021d212e0b4884a9fef16f47fb407987d601e2526d50514993dbe28b8f6e9e9f19c47a742c58e0e0b124afc57512bd4a76356929ca0431eb4810441d8e7a107220fc1b5083d24c63df8930833f4d2c0cf43f987f25aa29a9c1792aa529be0348a6ea6970acc02b53438122022404b805700554cee31f86390566015c2bf496792ce55f2999c65b2b9d050e1af8142821f006408742ad86ce0ab2413c279104d20f613f883c810705a4041532fae2a3cd2992d38520f14c863679318a5b30acc02b92d8a6330be497784baa62702c405a9008885f118421793058a4a119a18dc31b29da37da97fc1691c2e2942850d0a1043e0c5a147d06911160a3c8f882510812185a4c7d3111e35143e28784a5131d3b0618b831d04461c025dbd4ed1d812ece28784a1131d14865db8b9d17722dac2908bb294cb3cd478d843f1e61259e532956112fa13ac4b341e783ce2f6a1a1c6d10e39051e0a38194858f0b1c1a1449d859e127416852f59772139c6a552e389ce364296fc49924794b7632884d8a5b3381484450d7a92a435c5d752d3840e2ec2096c4b7025a4fca957c7a9255d47de6f18f7907e23ea28a1d14309be13b45e95143a2862f02704c63f0f7638246fc91f6a1cf1eec10f90e695772aec3d04c17985a305a92cd25916a94b367659600a5630be41b682d6a54f3b2c523875f0f414a7619b82d0a50f1d346f452778196034401552398b2a193a4aac95506f148d68f28c61a46a48e46308b60a4eb0f142104c61a472139c63052698f3a1e0a92ecb670a322d6292ccb6706a62d4a929c14b02ba00aa927c21101aa045a920d2ab01aa2cf291cd23509be13b45ae523796321dfa7a5c79b1e95055e0ab8147005548d65ab8c4b09c631225f7d06512f12aa6554959517dd48967f2822ca30b54e48c248499846212460f5185a30a3812911c1bf13fd48867ab8c2093fb27f41bc5191880a46440c9521f889a4d4a90dcb5918a6138c62a4d318cca34c290bc16903be07840228edc9bf709ec1398dfaa42b0d0415e51ff83f202ec6fb4a0d82d228340ee51f9ab7e09cca5251f3996632bc65a92931961479e31f86390d1a1a2c7658a470ebe068a761c349035e26641a24e1b9d8609d470d51dd895a0ff26eec54103c1039607292e281cf03541089593167a045c6ee80e6a3af2cf45f451cd85a650f28e5cd3f1a85471e76982751c750cf619e81ad213947161c78bd6a38309d476851bb880a5532069c0d32b2520b683a882d233700641ee4d5b9ab6466c6b151b7acc259a42bf51b18e06170a843c179210d469e2bf8ab78e062ada8d1d5eb1e61468675982751c05467e2ce92e8a33713846af45db9d96176a8ccc6d32c7146563dd86910f3a572203bc03300ed4646034817507b9295e52b8eb0a31f1e5c9b940798b0e01e28c4c1ab1a3901e60198078a2ff0bb49f74e3d9c7a09ec7b0506ba3d641ac8485037a06e3aba8b1c44f2861310e2c98c42a2bb0ea4098515b8ca237dc8755149879600aa8a3c11313fe414c53751459d7a09cc789514389c6356a8a0cdf10056048c0ca513da06612bc23151338c2609aa891c27d04fe3802890c0eb170a13bc671511b8b3e0ed288bc26914da5b42885cf131c02110c7855109978a5534b358e36a1ff21b41d24fef84d609a42b28feea1f31a5c6c150f39abe46d469650f182ea1c22875c5b30e11439e12190e29a5309ac134856d2a2d34766948d3b06b23472694c35f06a234a2871c6390c7e37e456350e18ece181c32750df8df606026aecd5d191e357c69692591a414376164837883cf2f745d081e7172d436e12297232a4d35565dc95991aa9435e2758bbca18707f423e50b9899a12da850c7010635426e38090e2a11f115425c50898c2e15fa843c49309ad42162ca8ee0a1070ea425d50818b2a192a839cb771936)))) (q (q (ReplayFast.packedGroup 6 0xb6c7274b839706335ab3cc78f22293d66109884a97072e0c7a6c4ef01d510de7a684371eb159be32d8c829e8f3d1c55d4b7389c213bc5b956618a6212fab2dc1f7252159668b090052601595e0fd81f703b159562738d929bb70fb41f98dda9bcb3dec1f78de4ac9f3fc40f184b68cef1d3c33b5021a0421ea43d98db48ce719cc3d04fd181e23f42b26d2cb0ab158ee031847e9eff3ec47bf83f11bd158d623f80f12c9925763cc895cac5f4fdcb76562d8f32170a41dc79710755276a4e84d8837b07240de81fe8ce743343395629817619420f5c5ab03d5587e5c18c7b19b24ccc65e56199bf21e02b08c6ad24dd50be6638c83171a4ccc6824f878b2616442c38f869e8f1e74a174441887611047a3511fa23e569ab07c17509b257fe3cb949cabf3016468455eb835a1422aebc1e1217a4ef288fd11f0cf952763cd879f157541667ab857e933f52744cf46118c224162ae9c1c5140d56ce1b296aa9063184c1a088312dd948de3dd923686ff0dfc0aa95b2a33b30248ce8c38ab67065c1bf449ba4da126c2bf4d919b3213946c8556f81c247f23bfcdf90efd550e82981ff016200aa8bbc70122ed4f6e6f890caa64309dc7245319a7b6203a97ac0d7019e37c2617cd1d186a30bc1a98c50a33710948cd43a78e960e9a1bfd23306fd2ac600d80f927ed198e15980570cc619945584a8d81b2006454652b188fa4b8c07a83da9e7b3cf47a1874f1e75243e3d5890ea45b4f4c22f4dd582fa48b229dc5ff1ba90e9e29d83a6a54b0b94791522d81ea55ba8ffc519255d45ceae98f3ea2a70c6418b870103fa18248ff514583fa47fa886c1f71dca076a4eec3c9157e2aea49ac9dd126942960a681b920a600aa505c4971fb5219e1d188671415403e15980571ed61e6c937453ba01e14ea812d3311e353be6ad98f2094af451413e8a5686ff0dfc714c68b049d2ed63bd915286ff0dfc127487390e64bd427684df17691bfe5f88bff09c2301223ad543177e0d645ce441d9a8e350c2778bb086ff17c42f98bc5291617c42f98bc50d1e0acc02b8f0908ea421c1bf95d72aa605844f590250d1e1a2429f8467202626640e88fc086ff17c42f98bc508ea421c78482b3056235544008aa90bce1a3c34482a700ae10744f5835b06fa215483486ff06fe2aec2ba82d3150a55d471495ff2aa538a678484310a7a11749e9841912e638a4ad98bc316da4a9488646ff93d6404c95b441d8be217cc5e28475210e0acc1588d55100217742f3868f0d120a9c20e86fe973f4ac417e46ff85b23c2415882a70566015c7b5927d09aa4c645cf84a314ca57aa20ec2d91e12015c3cd8ef90dfe583c16c8f0906d6107237fc2d91e120bccb7690a52bf21bfc99750a58a7e117437fd3d324dd11d678485f10be62aa41588d55178a17742f3868f0d120a9c159805708ea575c0b089eb06b6554c37f8f6b214a40961bf9024a14b0de429f917314ad1bfe3cd84cd0dfe409629e922d03a21e0a37fd013096a074c0ea8e3c88eb0acc2f882b10be635545548bc50bba179c347868900ae11d44f5835b0dfe3dac812837906fe4292812d6652ae91bfe37f84cd096e12ec2a086e288eb3c2415985f1056217cc6aa8801178a17742f3868f0d120a9c02b82d908ea3dac99090250afe0bcc20e960fabf257fe53281d72be11076218841d2bd62e7a23ac2d91e12133425b853f2bf257c499781c1039a11d446c55f9978257ae9988dccabd31b2c36d857ea04b0b5c97797089bab1634812822c9b7b37541738dbcabb33b7c16f8f22a64f0bd499382fcabaf57c40e98a64abab1b3c24884baab9707f4b7f5351a6a25afaae4cf351e62570e2228e06ab733c9c79a84391e613f967f28228a65f4cbc78d55b5887a3c9aad8cdcf2b5b062c72c559f8eea1932accc7bd0c9956563de877b0a950f56b3583d4ab234fdc169558da6223c2aa76d4ed1dc51f2610b87c907152b261108ac8ab1717fc41e5589871233843d050af83ee42baabec5b51841099613282a0aaf750cc2bf54278e020c721ead48b07aa509c2de831caac34db4a7382a094df0c645378316aabb19c407b82a0aaab14fc0b084beaaa756346af4e299c5209dc85b5545a27a1182a48c2632921550e1af83511759286e26a8a1b09ad55063d08f570e1154d63808318aa5b129422f55238b0a162c79f55218c4e3012a8ec60f0c263ffa800c221200151c65e58627179d4bf6a388d44853b0e241c38ce125fa544c14e87a1062a297a72bc4cf13fd1b0e9fb82d68d7b36cc2748da68ab31b0c2ac86bc9b9b395c6e6551b8812111aa8cd64320bf417ca04551790b62394a6a551585ca3c32676d63719d954461d4922caa0b261c25a5501815a53fe14a952c93cf279c33e54f99d6e53de13b8f34a9db0b7c79b54e59c5642624aac31112a953762559004a9b3440c42b88dd02852e2626f84ed17115356313867ca99704bc1a450d7a7ee0b526aad0d71aa94f764ba93dca347468c78d54bf9332078c09384b8a953338c6728f8116014b8e715847892eb0f7c97144ff92ea13fa9c5c57527154b06960961f19b95276172957aa92b010c123893ca61f161c2d5930ea92326ec3c45123ab5a38ea71ed1231c793ede2c88fb691e30cec1bc48a9915223c2597cad91666138c59754818a62119aa3bc76b0ebe2b1aa37cbb509c2) (q (ReplayFast.packedGroup 6 0x2e0463c82072ce55e0e60d8b4f09ce307abc0d2f91b3e189c6cd40e98ca203a2353c4cd0b7a1a9c384414782de051abbfcf5707b55df61598f77054a4f5aa50d4a105f95dee1b282d6aef31b54322833eaeef087c035802aaeeb09dc76b570d82d25c32339c6050ee61d9c52c82990ce50cfe0b48df9275102d605a833f26ee435a26ed5ff09b9024e04991549abb35746225773ab824b54a414cf799ee03aa6e4cde905be3722bb8c6cb26f95dbea6193baaa8f4584150955d2a8d5db615293d2a85b1e6c3ca942caed74e1ca24870321650aa62b785670bee0aa2bb4d161049d2a4e1998a9329595d762c1975caecf33248218d04aecb4a8c85d826f0e7a141a4b8c9711979586632693292c3156be326831f26da56bab16c59d26d929deb168a769f6f08acadb8fb6aebb1c4435d4a77a9e6580c53b4da39afe368c2728dae956720045594b1b90025d741018b1aaec707f409a8fd0aec34f4cae8575f921252ac24f56d9adb203aabaec80115662ee273dc43f086a39eabadc02109264b72ba7d3cb266903fe8f280feae8317d42035595ab2a45d2b16d329063e539c3848a58abf30f0c971439398e2144c6354347872614641a34ab384162aca30dc61b085944ae1af912aa68300249a055d38092574a84dc60520b13d9e05480f89ecb140424f47058e0a5b027a9c00f00365d3a779ccfb09c63422582cb0501d5016602c95f89aa3426c8bb4d4f9f8e5d025a3c7972c592d0e3d287528203038c0804ac19dba2b0259fcd4f0a2e350a1a3c3930a26354202cc34700b2144c6814b338056128c09a4397872e2cfc5a38b32872f2d0c1cb4b478a2e2d1a582cb0909c22c1274dd5792a2a03aa40ccef31eca3d4c7b388191d352d0e28c85131685426e51b909aa6274c4c70b47698ed20ffabaccecb0e42177c05b4a058d162812b73ce4b23da3f02a71d62909ad4d2e3f4800900f52a461248a90a4b7595cb6f51e18bc657a22f2c58723c217522edc5e50bb5157e3a6855e8aa71e9c2a951e9abfe538a68fd25b133d2abe0138aae846f4d2c11b457786e215da616cd1f18594536067914ca34f1c0cb73502186ce47a27a7c5452041282e2948a0a84cb03bc1324aa381ee3d3a14fc60f053d28061118a0094eb088453a498380ae0acc4c14a6380ae0acc531498d9546015a3c6c78d13193a2e1ef8e8a99f31e5c67c49f98d4a27e2287cefb0a1d2fbe5f78aa8948b0f7c5224f4b8f3e3d2a5d9cefb1765176e3e085daa1c71eec8714a0d842228324f0c9e1155140663b79018945b087c5164a37844628da2afc5890abd3c0e2cd8f02a2bb45745e24a77a71625143e68a76917f195432b88be8827028420944918922469ababd34307fd5d4e19183a92ea55d56ba78c64aea70c8c21883df2a2a4092725ce4b133d2afe55f926eae9f0f1c852562983f207f4b14574d92ba53caba4cc6507b9275601c89d4ae8f4cc47a45743a8aa07f49324d1f86b60d541b08d1eae835b7c0a6c15f029a00aaa65c2d329960b42b9ec1dd034e06b424f56118c1643baa7ec127119e58441674df584f637cc13984331be9530e30594fd05790c8ea61816106455cde26981feae6b4d1c90782d6906320c43d054c385fa0c8a8f9c0c31c0d392e4678fc09c37182c15e94c32b2253f26eec2d305a204bc85f4a91848e101a533c23b056928be5488a66853f0a7ca61454f85360ad2191ce1b02aa19346ee8e1b00924d1c18f9451241e4ef40e9895d2652015c191859d1bf21e043df8fc101d65cf415a43239bba386c02494512d020c7c3268e4b2c120714024854f241e4ef406c80a9295e074c4ae9735096a44845178a07099e12048f98ee306463c32b9ac0d912ba4d1c12f82b5294624f2725cddd1c36012418f864d28a2483c9de8fc09c3737743268e1b04265cd450881a90a82077270dc2b51bba386c72580eb0c9a4924b2393472e6e167402594e72e7b24f4b9cc2492af15cde32697358a8212fa70dcddd268e0c7c32682d5241e4db4a2893d50b2a02441274ddd9bba055470d5733ae6a03aa70dc64d2c125cca6fdcdfb1c355cce32691c32e655cd65a784ef18455cce15a8ddd063e1934b958fc71e52257441d9455119e49247e091212e660a84ab090bb0b3a20fab99c14d02be015c11e829100565b7c304864b0b3a468ab95c5410c995ca611d948a9bbb377432654a3848e528a5fcc51317f15c8e0479721810e00aab8cc09922a95c56abc80eaab5f56bc16b5515aa2a3cdab86cabf0691017e124805f04893a360b987011d1945168a28316ae130924a45570184860c72b7ec4012de34c0412756efa7ee0b3aa49d49309a95b9e1e484d4adcb2e1465f8c7d26663392b71c6590cb62dc2b70c3c50cda11e2b6fc1a901755b6667184e119bd5b5623e847b0cda0f6ab67ccff198a2e2c9998c80ad9b3eb43888fa8aa634a74a988b3aad8738ac23e56b3a8d6076aa42c4d509ae1e5ca4256a9807a00e46f656a5acd63fd4b2c56a1966a351c6cd891f1b194e869ec93a0ad37071c0dd9048ad2710c43ed548980265222852cfd108fd41ce1108c6527612fae5f584eb09da2f6a632c02b1fa2319264ec4b52ada127a64dc1c521492dce8398c9b16e62dea64dd07319363272356c6ad069133de2708cf6acfb11cc1ff55758ebe1dacb15556daada12fa727d57505c6) (ReplayFast.packedGroup 6 0x24c02b8a5125025c8c85648d5a4ae482a0d3cc2d0e762352055c20f0126015c0ee81e1215a02ac0d380432e4123566668c2906a232ea39dc745182e0d641af8caa8bb7083c0aa819502aa065c46a89ff02aa07f439d820f211a06ac049824b0a563f742ed834b0542256474c45db811a055439d852b17660d9c7ee89ff03fa083c04980571be22a7413385db05692ece04980571cca2ecc93748d58e7605541b582fc8e7727fc0aa820f0126015c0ca81970e7649e402192f528a23dccb19473b82aa083c0ca908d03fa503c4ff81ab0126015c2f0859711aa1cea4ffc155032e02341078155032a423438f90b503fa27fc64d93830df2024c02b8df104ce3c1a64dc155032e02340aa820f032a065c846871f216a07f44ff8c9b1cca249c0498a9d0569326e04980571767010c97a945093ff06acb1989fe9497024c02b8c271d5d098613082b4853f11e414f847a941b0a4412749ffa81e0d2a400c2952bc919ce0fc8a5e836f5cdc3d041b5836e06d440040d38ce615044c580d312ba20ec0b484d1012e0acc9468f8b1952566c9c4936d2b1e0ebcb14975b1c3a136c05d91489317034c04b82b30ece1dccad082a51952566c202831f213619cc38396f08ce7025c0698ca92b365684159831f29ca5e7c20244d193160ea415984d1063e1674325857929ca06fc0698773012e0acc1278673228e10124c5c0d32b1d13460698541012e1344654898a89a3044c2a0810b01a625740b4809705661e54152925513fe292c18f8a0d080e10141d78a8724de1342506c169012e2eccb4f825f078e283463cc04919352ece04b8a77a1d21012525c0d32b2d27fe0698097049d262e0b480970566566cb0c457d944e2182268d3f70d862004188953281a7034c26887730f7a1efc3ca87970b2a150430c82b3063e41149b6898b0afa0fd425f84b50372143472b8c9c8afb186426887950f721efc3b987bd05660c7c822859526da49bc15294af13fe47942be49ff81265454ace8b409317025c59e959304920a9428690bf063a15f69938c7889a316542a08097056644d412480d3063e4204822936d0af2181cb0c84d10bea181459e9593055e14342be83f5075e262ca7184b914ee5f0c18b498b8952475a2bec98b096a133464e44d18b2a0acc06994e7210218142a085792c320c7ca729045265215f4268809707fe2ed40dc914689a3044c08581bf176613444ff457d8566034c84085410b2a15e4b0c81d10971034e04b80e70492034c1d485410ae604240b4828501aa117c1d48541012e0acc8c184b520b629642fa86a681a70ea42a0809701a6088c2be8e372e0e07e4ac9845314963272b83c223062d034e31e8595012e034ca1354e58566539263ccd1f18f124d60b491172f9a06cc49a9706a3df05a40d991eea54f5c4495357b78c125edabedd2b720495f6601c8f88afaf267c07557d59ae2274abe9c2f309660bd2bd8d7b1043556d679a95b51c0d5f460b082f8af9f237ca054fa18cb6189c7d042658afe384413257cd94da54a2619c7c518654aee3da86eb257626f28bcc1fd2ba6281c0219178af9752dca2495c0ac6b58d49c457c9abfe1352be3ca490f02193a524c60714915f160fb81fd03292c8e5958b2309c22c9abe1c1270446071c4ad57c1801201c43fe57bf80420044130893caf7b2a1c8b057bb85b21f7abdcc06107ee026abdbc59d089a192a43ec58728820fac43e57b58dfa500abd9c77b2f63115432656f788aa467a49cc1b9038a4122086c10d12714a0e55d977e893b244c941849ca6135bdc4de5089aa2a093c2b782430b824c9c6ec8b829b4337e484449498a2625246d09308af5f1eec348477f82d21ee42f085eb0efd5eb60828a3516355cf6a6996b3aeb64522400c02b04820b5a1c2c801070955eeb9e84b6a5cf1db43b0965d2af51c4e3d887129fcb16347f24e7d8e6e4b9a73dd6b303c139be11f82a09cd739f473d8e6f087239aabd5c23d05695ea615a97a7852e093abd2c77d2f4a1ccc3988f16af4b289c3be52f780724bdcbca57a3ac120ad2bd0c04503295e7e874824eaf3b09d475d579b82ba013abccc2b5268e24f2a43c7bb0b2e1d7c31c8685142655ea914c1e3254648a2183d487060d437eb3a90de94831f045208690af2f09340cb576989620872205c40b22495cc6124837ea4131e9c3129642860f0f0c48b830708fd00a60149208a90f0f0c3cc879f290d59363049730a93350c425a47698ed2101a9bbc2cf05a200849bb401fa74e007a969d2d31a8608145eb52d3841a4b4a1a1c7b902ca18f41a14eff902223cc35f92c90d2a3bfa7bcd64d13893dc67be8f7108723de27cbc43f1f2d49a63cc9268a5ab4b54bb44f458bd23d1240ec15f03b6012c25b45518a3a123c40e85510f365262bcac0390451240e0198902aec7598c55d849eadcb14f449856cf8a860782b1dd3012c76091297ec1fb2ec547a61e691e89aaf4bf43158d56ac3f024c159961e98f3024c1598c792dca50bc28996ce98ab2d642768c54af270134bc848758b3a21d2309c61304d95e462cc83b4af1f196c89c54e58c961824a72578d880a3feabc5c0ad17215e266eb83f31ebd5e1eb0193bb2e1903a61e580e8af0b1dcc3b3863d15755d9ebb084628b7316e482d56739f6609fc71f4d578c52355a63cc2b32ece024c159942f2086))) (q (ReplayFast.packedGroup 6 0x122c9e24e61946239828a4c777229109960118264991f1654acd499b8b1a323a339c1fb0ce5200630788008b17162c4cd524f8b0a5592746c9b91d193f3e009975a8c27184c7e7524b808e5ee258dc24d2e610b1e1b496dc835f06bc1634ab396361514559521fa8a20af615982bc90cf160443351f39c564ac24fcc59713f141ce8399366a3d70884aa14ec784223b1a1d3c43f074d47062da93508e33166ca3b451f8cce179c3484237835a14a453188f7082e147c11b879b0f2a1e74af596e91afe123c8608d7309021c6410784e317951c666b98a63235e55f47f980cf27c2138425587191b0943060fb91af1fa13a6695c8e0287ab0f548f24e618dfa390270dc1552e5d1b9e2f686e68cff1914b15943306850af615e96b12d220af633f82bd1cc24eea15ece991c36093430590c1054a0af4a56871f2af253b41b580eaa353522c5e250c19c363a64860824d1d371c7c74d50c18b3a19fc74c95549cc30a9486082bc9c3719fc30590ef249d19fe33f82212352398470d51a98c160a941354e1b9d3219fc18f93290c9a043408a8111049a1c7c04b919f01260a9412393d3235252dcbe592f3099e4264a4594eb1c361dec25a467f9d32024c305908126da566c2ce95c10cfe1c7c15293d323535614aa95147ac8e5782154c2a905a53a668a3809727da166c049860b04424db487793bb0da646a43ba875f0ed6452453a8f5726fa0a94110826d22a23a642539183af922f128a4ca130d4a0a54a615147a7da166c3058221228e17ec3af876b286615fc35282a52985451e8a3859b27764db450990d4a28f4fb42cd93bb26da0a54bb786a521ab234c1274fa18f4e3e82866c4d909ae16f41ec50bf841e40c2856c59d243d38e68e08e38a1371f04bac440f820e40ac20750358dae17a438f4f7baeea3eca520c033007a37022b9c3f31bbd0f460ec866d08f216d42e0824e83b319b423c83d12dc24264520847d01e215cc0ec95730086385c4fb4e358b0e164c7bd41d98cda11e41e896e1213211f407881f703f616f42b9856d0ac6076452c8e150c9d2906336847d01e207f40fb847907a24264b708a411c6a55ca520c66d08f20f4423e81f703fa03c45208e35832a15cc70b4a41adc2158c336909908f20f4423e81f701e238d497490510b8216d42b681fd0ae6509c0a4806f01b616f42b7921d29124a4481a851114824fec16983b9295140d62b981f703f640d26ced09b0f6a1eac6ce509b9a8a1e9c6a44e358ae61184023909a829319b423c96e1079a11f40fb80f11c6a15cc0a48bc483b34bfc90e81d8a137052404d508985fa42160ab921ca0b74ba40239479013538d6336909908fa3fd40fb8e3520fe0ad27a3ca2b08b6595a78ac53f14553a2e2cd86489c6f42d4b8886169abf010c08896809a430be4a3f92ee8cc313d421c8660991f10f413f92f69213083cb974765808659fa248c3cd2d8909d634582b300ae190c3dd86390c7e124413a83b525d2003c153868712121d9456387652a4e093a484c643092218fc13a83b5054e1a1c00792e9206624243dd868b049e439c86d81e084eb150413a48aba152453a404d0cd2c7509d6484849123461a2c40482a704ea1f6c78d42759c0e5704a5b80610f7609ec13a8f0d1d6e1d9c83a8e8a9013468c78d8643188a0acc58f8619054e0ac46478d2d01c208248e18d5f2206215483488471e2a483c71b8d21115620249254f15991e094483a91eb1ab138de3a2920f1a42094c931851b1d711246484863f0c721eec321868b0566015c53697590d0e470c78a837f013238dc3bd8777234612d424881309c6f0acc8e1863900ae18fc3dd97590c86150471b8ab7234604c278ac687054e1a2c12390e72df93776517945e951b0ddc17b4a6d94da0a9c3438a8d21ce4c02546c68b260529b6345824f0c721a2c15980570c7e4b344848099238618fc31c87bb0d160acc02b86871e8e517c3fd91f322b92426343890925ca377448486390d160acc02b863f259a190c2a0828b0f76074402481551c6e514404d920f054e4b94159864323860a2c3dd868b049e090ca93875f2111242631c868b0566015c31f86430a820a2c9a387bb151a5c646ee81d1029a0714ae98e3701523c5448484b5234e51dc53649098f7650c44844ddd8566190c2a0828b268e18fc31c87bb00ae12fcb8e84b72bd23c54bb14a8d8566190c2a087bb152a2a0c02580a9295e3774503905b12122a340aa80ab0eee12e282dc5410c7e18e415980571c1257fc8d38a5909525cfa546c6430566012c6ee8a07152a02b490786390d16015c31f92cd238615043dd8a8d14da38dcb9f94770ade05849de8fc1168137761598a95015a190c54194af0c721a2c02b863f259a470c2a093470f7607d40e281cb041e38dc2b790d5093e12e4a3b86df1bba0ee45a04a8d8566190c02b8b3115193c563dd82b300ae1cd4a5790cd1dfa0dfa74cd3b1015a117a72bc1fb03ee076a71bc2b300ae57a432197c69c3b402c51b948a9be34584aae96232a8d137632884dc97f30d54510417b82f60c5a23ac47524b10e3e1c7851917f114ce1f7858b0a65336e0e98784995712ccab34c9b8a321f6a616c3df26211cb679e8f151e1e1d2c78942bf8e5a0afc66d4c178afe090c8bb4bb38b36521caba46858f321e7c3429084953b081400f49ff841e) (q (ReplayFast.packedGroup 6 0x456a5c1c6df04ea59343bb87751706456e0aa9080970709d42cd86d326524db4907879f0eee1dac3ba91c3243e48e45c180130092012ca0a83ff1c9e27aa5c1c2750b364db436991c30eea1ddc994921f0ed64ff43cf82750b364db434f86d324724ca490787770eea470c8ad824923764d1c5339557153e10147df8b82a37709248e18211054a032c0858a2d237610140dc948713d5456e0b4824f27c60844065810b240e00ac8ad806ca7c70ad413280d8a473044412380432c125e6290fc69f02d207847e396df0956057c0a689b10e122f140448e42a3b30acc02b8e04a39b5a7c7cb4e11850a042470850cf852a544a840d0cf2e7e403e515957c9ea35694a3784e309de35327a4c76f0ec61e82731d53f1a6937be27a8dee99b70ddc17e4cd38e6e4f8a668c7b92f49064ea12820f0326076c0fd957c98ab1cdca624a738d1629ca59fc05d243929ce7bb9080935b487c18f9734933b05cca61494f98aa311230dc99d129e13b44d6450583a2336a213cb3f056642b4304923907fa018430d8819265a015c0488a73084e0f74a4c8cd10a0a13340d14cd1a3b22792539d0ad0c1248e41fe8819265a4cfc1e18a732ada26a2539c4231939186e3048819267e42b491c83fd0c1214a453993890786186a59fd0ad0c1248e42034af1868e2cfa4d4d34325e520662cd96b6874b0934a5b412195e2024c5b0403f8566015c34591e7007e4e0c1598057140a18ec9a395970c120a2c30586fd2e221f0436c899905621b6437d86f7216a576c24f929b0dfa1be4b8891cd2876069c1d2970510324b940904819aa12101425982471032521c02c43a584be11f423c8c79135100fe9c186fb0566015c502863b2b2e1824145860b0df25c442cd87c1095a075c0e996d7201e1b640d3803f080e542412f901a807f398c9c186fd0df61be437b90b50f821c2c15980570cea47ccbbf97cb1e92521c7a88f5f007e334c66883bb0749576e2949166ab2f1a2c38f52018b6a269cb5f51b783a205a463c4e25a36e1ddcacb81691c4946de90091b72b1d565e5d9875f1ffd563e71285972ca2563c2bf544b84fa512a82cc59b0ed618f482c45518aa21e5cacb559ba7be15e43688f76ab2f1e54558488387da220aac7c6071ffd516ea2d97b6a80757fc93e448b8b22122a74ec4d125c9372e6e58e9ca1e309ac96696d10ada15d40b990f0a6e719349b99402ab1338f49df8a2eaa0f2c6481350cb83560d9c0ee4f97a3160ad24ffc9bd2a0e5022055c1550155023e104961a810f083c04990cb010e023c5038f96835329440d489fea32735646968d65163e311407187ab06be464a734ce6907ce39c2abec09300ae023404294c2aa2f545c4ed5575881211b281bc043206d559e2e294d4aacb3c5c85a543582ea083ca6197a120c9505e05981289f3f414c9bd42f78422494c7cf82f727ee00aa9cfc7a10e6a505a963c62722292ece3bb81691765429e16e90a6a3bf0a6415a4fb7a05e3eda872c2b51cdf19bc7374eabae860ad2723caff19a232f49cf8cd89bdf5be42ab41d983b24bccb9d4dcb9bde110c7534ab1a47e123caed4aad9e1620cc6e5496996ca17345b149119c8e0b747554683a86a0084558460f84061a0a125d6fb21ca183c48893b9258e092c0cb460f8c1e244648896ab12d1183e87282cb12225bec04980570dae4b1c2db8aad0afe183c8ef824b21514b1e48896ab2df61bf4049938314cd2ab62db8aad1ffd244696387c512225bea963c5db258e5c6c1bc55538bb60de2963c1732aa6085c9635553929a439417689698dfa5bec049896914cd551e078814c824304847ae4abd8f362af2aa1c2a318f954a613194d68dbb0adcb7541eb8b0e07aa366c6cd0dba15faa72c7210bd602da0f3c1e717094506a949140a987083c49054a9832e02348a05487a56e4b841dc401782e6005a83bc6fb247d3fbe00982c906352fae5f59552952712b42f984b30be2321c83b92eb1526065c5544a938be6166483b83b500264bac2568c87094e12cc2f8868b054e065c5e290051c7a57445498fef07720dac4f55077895a1a2c2318c87094e17cc25982b300ae17c42cc9487155225e4b07974b083241dc0cb5487895a1a2c231868b054e5d829aad3552d853e6e76e96f49f2f083c42546d18b2a1c5c38a85e10c0a1b447704f5ba60240148744f558eea1a2c29f864c9de33e5c7cd84331f5504867788f5b1e9204847aa429fa3164f4c14f5479a2c24d4cbbb5345889e59fa8f4c277262137ee13b93449beb47a4b6a47e79c3a4c0238cc7191d1510de6fd8df5086e1f9aa3bce25293d3e2601983f31f11498e2c882e724c5516e13a90aca7c30214046802a999716146655351840a5e3a1c6c27f0b260104114881310d60e329a5c2a12aba579a990c2eb28d54c0e0ea84b4a5ff3f4423d4441abfe4b72005c00b027510f621e901c886f110421b52f7a6423a12966d5132b114ac655486fb18c14a365bf8b6904a62d3a940c65b0519486ebbc921a9f5340cc17e4fa58b5217548f188cb0002516a2eac5a907ce17523c1c57f1bf218143c14e3b9c763e9422284ad1f513e9671d84451f623e9474184af1f513e962228e671f5212847d2527985da4eba931c03d138a1ff49a58812930f03fc4c35259ae264014169525792724872245c81111e6204c01e82e70d2a) (ReplayFast.packedGroup 6 0x3a163a58f5c9cdb11e423e91c126a63f42712c5992a9245a42fb400b8fde1ffc222800a8e87129c3a14ded83f644325d5d42b071d110e6028b7b22322eaa207c20b081d0c066f68e6d08863a12004c7fd1026002418046479c4a1b2c32351418b821674304914123761c049805285a85a19243b587a0a4eb4db4934c27526dd495e92b97bb27d1495e3bb86870d1a5eec72a50cb8426432a86bc333280e02b42ba8a150396435a920cf4921e948e699f923ca43f28bc15e8e3ca37711342ce97b71492068a8a0c2a72f6d381615980570d9e1b84702417782ee564a897c7b921b21c72895c1bf167941362958541275139762a08cd180ae334241dc0570c8639745338bb6886f480c21b883a8bd31d843b687a082ef488c0bb92768bbf1a7cba94421a09a44ac2f485df084144ae2038405075a49d26cad4132bc62faa6c7c65b054a2dba629cc531b2a4e5c6c750a784ea4614849c44f04ea5eba7a2c5630aca3d12824cf7321692cee85a8b3a9fdf3b2c3b84f719cfa0d7c3c791389cfb189c8954e53a8160d8484992849b2307cc7294cd5842e423258dc711007a0b9c4e2930b1022157447992f08ddf1e643cf86ee8f07306c66e862719b117c606b80cf0be11a3e63d8c1b15fe32b466a8a2119b117ce25a96631939018e0318f668be33fbc01545dd81ae033c2ee45e786d656022eec5bd07a63f3c015444f96361a3c6c885e70bba17cc34585f10566015c81984a9009a48c45e28783089e39f47a580ad18f226c23c1c68f0be636442f885e7206648c434582a715523dc4aa2417b82f6486454d849e89b711fc0fe84da89cb1394278965489cb2f6c2728bd28d1f36442f887830be61a3c7ecd23317d51a3e3478d910be61a2c2f89231054e2c6c5548a971ee3112cbb34e7d8566015ca6d92dd0836536c26c81fd2d451a3e6c887830bce17cc34585f1054e2c6c344868f1ff6113c4389231155219d47938f3129f2396479a85fd1b264b6c13e8f371cfa3c341b590129b2716344e2874b2631364658d824d0bce17cc6c882b300ae093470c477d895e12cc3be4d91a066065a6adcd5b1b22137c2758d929707004400c80b30135063e0c791408f07179c2f984310f0640cc58d47839ee248cc21885f10be609341248b1b0d121a3c3c181972f222f14009948b1706368417e4b83970627aa733ce591e6e381c79a8e671e5d3dc621885e70be63fec58d4e6f8316429a728c93f24ad36fe0198dbe9b430be41b596ec957b0acc02b8379157a50f26a7cde90e96379a6a6c3130f41352e93781a699e355cc0df81cb20912e0e4cc8f0495273bc47b8450f8a1e4e3a49bd0cf282a008450a93f68e0b1c1435282ed28d61de43bb80f909660dbc16a812b24462fa2444c311049d1c163bc82ed06de55aa31bcd4b2a7e353228fc24f054e549a130c70504c903e6352826106ee0dbc9dc891305aa03e428f9347089e24da28fc26106de03e485d86a506ee0b5401082d127721de431b83751cf607dc28f8f4906260a8415a8783049a5eba3c1c24f15260dfa28fc6a504465114a11859f1c5503e6352826106ee0dbc16882d502ee006c010876f06ea2224a218b831e920c743c182990a9e147c07c4b8384c20dbc352837705aa008416881771112510c50a82230db63ad250ac29304d1251eada915c9113381c79a899b1e4d1e0e35282231e920c7470291de84c31b6c13087bb0a8239f43c1960525c11e0e2a082610f7639f49dc973f0d4a088c90197010f0509862a092031112251c0f08ff12772057c9078f8f04c228024a3cb8301ae033c15a8947089e2854149829124061b4c8e186a504461b7c25384b3152a5cfc96e8cf12afa0c74a4482d299e33f645e24a15856a49a43528223241e4ee45158e6f1b41251eb028cf11706117415a80d7019e49a436991c30d4a088c6a780eb241e39f414990d1142a39449d889472719394606782231ca133c65c1845d056a49a435282d91a9e483c868926908ba0b646a7920f052639f4067822319e23946897918b2d4e41e463c84b69a9f1a949dc90bb05a228ac9324cf185b2117406b80cf2406483c73e93b119e237dca2a4b83a4061a945c1920f058e51440098049056a5cfcb02945505a52e0e90186a527725cfc5c180ad28a209a40098291063a0b5a5c1d26924061a94b048eab2e691a7e34f875f0ed610dc3bb87750b361e840d194e7255605a472892408d3f1d7c3b584370eee068c34f875f0ed610dc3d0877702d2387a34fd3fd056910de34f877702d2166c3af87750da6470c21b863d1cba4164aff90eb170611641fe8bc509a6083cabd4b838d3e1b4c3bb8169086e39742cd863d2bfe43ac3af905908621dd48e181e109a605548ae83fc89a705545e2443784ea1a7c3bb81690b361dd436991c326da483c5c185bd2d2a46ec26981e11f8e5b7c2598d4f086e0f2cac492b0886f517c21b81309a9f07840b48d4e89a71b7c2694f7782163b1a269d1c30da61ddc13a859b26da46ec26997331a473c341398eb689a71e7c3bb81690d3e16f4b4a87750b361b4c8dd91c304ea4db4907857f2472348c26984b3145611f41fa875f2f3e1c1ca658e4e89a705a48e1960909a62d04a2f8f5106b6286409844d3899a134c1e584b7029a032cae94d23a5ca3ddc95889eb17d62864ae083551a46349a8ddc7770eea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65cad892b7170a0dcc5cf89f514ce589c59f417b863e1674a73864d01a64ca4b95817b09662a3452c962d12a60cd438481d1009a5edcb048057056a299c49e812722890cd6b1680d30c9a4ca42ce817b09665cac546895303a20d34254804d2f6e0c7c02b86192bf2538c1fa95792c125a820bdc77501a6015c2ce97b729ce0c7c3268619161a0d343bb8a5912a605ecafc8707066a2114ad89609167d0cd618f859d049a0fdcabc92b7268a03ac84383352b5d05ee069864d26521674a738b0d0eee29644a9972b2f6e0c7c02b87091706091c0488089153612e483c817a97070c7c2ce94e70c9a2c3452c93290eee254c3848fb90c9a1ddc4a9877502612c36b95859d26521934069869f151b0cfc19146afabda3b12069c59d2f6e539c84c8a8d161a0abc30c80d301263f5c96995b117b22f445d886592b9d034e54684b301a61abc59e4b3f97b22f445d88a7f17ad034e2ce80d320652a3604b919e94970084056893c92830acc02b90a692731b7c0b08a8c837339641718f12828b033c4fb820f0372051452548f98086074449c8a3e84d7182ca23826a8f87038410487b52c42007c42a85c520d22504127466d8412080c5dd466989621b5c2f5c8fd25da20fa212c7cf1d1e10b20c6c7c30bd63ffc47c4165808200e4711411d87ea480200ec01d006600e46dd40b98f7205943d0402d831a2cfa00ec01d012e015cb5485f50112254c25983fd078a3c1c212814c803b5aa4016811d049a03b405c801d00c211ea05cc02d2d52047412682af0172088411181690e3e42d40dd84b10da60d2c08a8996817300b4b54811d049a1c7cb8890b5096612c4255909913ca19a415e86150172441a334d6a9005a0474126871f09561b1c25880ed08f612cc85a971127f65c7cb0082af1132024c15981150246374c6329217084a5abca1e88fd07f349649ee411d80ae0fe407a811d01350fe602b866900c2026c1fc931301661b5c748466980ae11fc3cf87990cd219b4a7243f98e3e015c7ee847d08fe2e0c030971f07f204a4859809aa9af167c35291d8a9a7074402b804313ee33c2a65c0af08a6074454194cb056609d402b932d2de5532e22986090c9615ac9948a8303a202bcb7950bf8c1242fc3274ac98f4242d4564871c976f1bf45db54c78d8e38ac7ff4ded856a37b415053cda79a531aa62cefb2855530e29f92e88a73085429c81dca9531ca415c8357065d528606d96ee951f3bd487e447b88f62a3c23f505b810a02ca748d46f1d2211f4b6a94fb1c5540deb58905a9d5f5dac9254a3f82d202b40dc81c5140200ac51f8293024526ae17e8a430e3e5f5a49fc9ab13891f2610b81691db240dc75794a11db224fc76c821702d25f146c881952952225c05688c30f925aac4bc898902d24bd432694f8a943230c0cb90672d56134a81bc011206d52663268e3c9d5f00640428eae9ccb065c0b48e65008627daa37c11d2f895156ae18f34927f024c49f54458b6a17daa19c47d2b9647ca7cbc7770c8a015c7cb90c703ee5dc2a11c5790ad6192a70bd65d11a532e665c8882816702cc70b53e3842e3354be2940ea7630084bdf82d4a72f16542fb50e38d0e438a9c7c5f52f69486e2f0921aa6ff5164201457d8da615f29a2cf0505f203aa822c45320894c662598e58a617520c81245518376071c0ff451d8a3a154297dc56d0aca17da832c20f20c940ae0ba91da8c1f335c5848c831a1234145c680e11fd240ac30752f1a13e50ca958d4330bed29f63dc8a7ca5572fc426f8bfe93fb27f40f0525f9802361403a8b48a4a7494c0ed51bbaf6e573423c442b8a1614243ce80af2d3e10aa8b4c68d0c0a193a8b1c7a1066e505289ac4f51cf144760e58a06a17f09d43254fa3807a09f417192fa9d3b02e4bb293669d2b08448184e41a5d2158c979453b84ee14ea086d425008e018485f8edd021a492a438c2eb119d1dd69198e4110e246f474a91ad0eea1c7c35f4e958a621932736c64d2c064e2c9bf4e619cc21dec73692330c9939b62988e61990e56523bac7bd0eea152a720c8710566025c7eb97b1080d21c643896b110e214c43458871235a165432493bb20fe15340fb8dd1856a09243c4487190e2152c43891350d1617d435f48718d16566240fd0e9099a3d6a35fc64d2b3e1dec19145f7889e17da357c2b30d5d03360b082fd02c20334065810b0096510c0eb836b09720be41118df725dd1abe74e864c8b133a5479d95bb1ba103360b082fd089e012c1b881d7019a07442cc85e304920be41d484b90d5e4f8a2afc44f056915660259344819b458c066844f1c4a15647ee90988ab303348b1844f1c4a012c02b8fdd1cd90336227855f0b323fec2ac86bf009621c4126879b0f2a0334720858920fe00649bd80211dea0584a50881f2a99162622785890bed390602b879b009607441b582f90972390497740cd8566024c066911d0bee16d44b346bf8ab2157c12685991ff6458c438804b089e497cb1585f70f2e16d41c4858929a606fc0e8850d2a9e0be22c4c0cd015a02a487245598b12093479b92e50b32458c43885e102c21c2c02582d905f21564a6b852b0c2e02b47308d208b131e643cf8599089e1c74a74455994823cd42ac88f5102a56da2acc5890ab21afc3a586951f4544360d584c88abf4b9479b85991ff610c479a855f1e19) (ReplayFast.packedGroup 6 0x4a3a0f3c7350a4e40f2076c5192ab1032e3d49582813f027c5ee82f7176208c406582f7176245648da8bd68197032c12882f7176245645eb81e717b2027c5ee87a70a220e3c07684690cb218cc8b395eb227e1c942478ba117a60d4c928885d10aa224442388c50662131c0f6847081db027c5ee81e717b2139417b8bb1013e2f74118915903ce2f440768ad9013e2f745eb838f0a22032c17b8bb117b21e9c4b692512c4a215c42d878f0cae195446e88e50eaa19f435987110b0617145ed8a270732459c4ba8253017a42ec2f38b850d6a2302129c2f7176245645eb925110ae20ac065825105062d62076c2f7176245645eb809f17ba094c928885b11ca215c46e838f035a144496981e717b21e9c4b591390cfa1e3c2e287550d661c445ed839927ba025c21040cba2b20bdc9698bb103ce2f6406580ed0b8e177c2488d8f2271177e2e380ed22b20bdc9698bd703ce2f646c791148b8f456417b8bb117ae027c5ee8ad90b8e08c489345c7a2b2079c56c80ed01960bdc5d88bd717b2027c5ee87a709224944b12885710b61e3c46e88e50eaa19f435987110b8a1c7c5ed4491813e2f7428882f717620d341ae9581170903b60f38bd9013e13945ee40cb83ce2f6404f8bdd09ca456417b92d31762079c5ec80cb17a219641299138819702f48ac82f725a62ec45eb809f17ba079c5ec896b09222dbc1958ad90422034406580ed16b20d7c41494bd1742215c93888dd1bee499c5ea93851d1e0dac0eb922889230a940f3809f2aba08bc05e82f7176245645eb8bdd17b22b645ac8a6706be276c53d8b97257a21643c881ef10820c3a17bc2f716b245645eb809f17ba079c5ec82af15b2189c32d89bf2232547c1288ba1141e0e3a17bc2a316dd094e04f823117b9027e8e18bd7013e2f0417b84eb17b64f743dc861e813f0bdc129809e85ef1b7c8e186d317ae58245ed81e709d62f045d88b8509c22f4c5ac835b24a2215442382530d3e0ad407c972924922e5c5d0912d24162f5204fc46d03ce027c5d8837505ed027e0f391c315b22f642368bdb0f5a0f7c1bd838510aa04c404f8847225a2dbc5ea82f7069a0ddc1b78b851742482c81c86dd172d0bde2ef918c84a70bdc129873706de49bc15e918c85ef0bdc8e18bd703ce2f642368bdb0f5a25ac106910309c2217442f8bd31172224436586db225a2f542488bd10cb2278c845870f054a23b45b784f723e112461e1936484a7094c17bc2af1761094e5d091c308da2f6c4b5825306ee53ac17b849106a22d6217bc211012e03b483e8f5301a2032c76e82f689232f5c0f38bd917a2278c2e28a4284a7470c5eb910310be2e840f38bd908da2f6c3d68b85069e094c5e8865913c61c3c09888ed225a1cbc5ea42538422025c5d083df20fa2d641528b6f04e2094c7588dc51d7e07449318e5888db1b4c4a941e7856205ae9198bd71762440c42e88b908da1edc1598ad90412124409885c70a9225ac288838f19ce123c8d392a302d6079c1d686e10969171e9198bd7176225ac8218511214d1246236844f12d634c4248960114521be499d449192d611b49198bd71762440c698844f17ba1244288838f0e3e12540d6896b08da34c43e0844f0d224cb478144918f82215c46e8bb1089e1a4430c8b590e3e0d7c359875a88db48cc5eb844f17620acc56c896b1fb2440c821885d22861444448968b0df61b5cb00816b071e123c93e95eb09220edc204846d17a108c61af8b5882d753141c7409f8cb62ec41048bdb013e0bfc2e38980813f196c0708bb104122f6c3d8896d172e26f492395cf252e023c95d885d10aa027c3008279005e41a4862823100f617bc3f2816b014a07c22e3c65b01c21ec42e389bd252e023c42a802f20d2431402a8ab5247513963138b5888f751bca1a4335a30a5eba00ac0150bea4fec00a85f5066a1f1400a907f123a1c7cb8784b3108a11ec5c28cdf09c6338a23dc843290d0cd619a84b3002a211419a84a701a61394b88968d216a0cd425980151cb23cbc38395b10316025c1fb84ad00ae5164792929923322cbc26191cb1b3a4a5c4e880db08f6362a383d0b5064e12b494c8f311fb64712272c5f500290fe62538f2e866b254c00ad159002a5e4c9758599066a0fe43ca87170f72065cad892b717ae2ec45c28fa9069a46d45d593dc87f30054bc992eb09ca129c36c86c707f21c1a446ce2b07a250ca383c1972b620ee45c243f9832e0fe2272c01525d65e4c0cb84e4866b0054bc880132f2616643e283350db21bbc17c8fa9186647b4bbd4335802a4bacbc987c5032e0cd4272c61f27b90cd63e28197089e0924ad88b850772210c4fc40158e3e167c25984a725664ba41da84ad0022005494d819727ba24b4b7f417b82c256c2069c0d3056605ec2ce8a6d0c9e181ca2d82b10d1618643ba8335095212cc25785072af21c7c62c8b351b32365c6cf8d4704160d7c6ba433582f61dd4069868d0b3a29b4327860526de0a9c1ef868b0cea211419a824707ee139401f86fb2bda408a272cfcd1e663c9474985872e9d0cd64228405049e56c4980881f00d622346ca8bda82f7034c34686870d1616749749033076a003c1539093049e193c99682450c0e59d470e81972b6213945e040d38b3a1864b1680d30c9a0c7cb95817b25d240cc1da8ffb238607840098777069a)) (q (ReplayFast.packedGroup 6 0x36762f080b70e2a1c5c1e08b611b2b295c71e95011591363eb71939a9b171c549504d4f87d23c92344c7150e2e1a245644d31ab62027a67cc6eb0e2523fe17793ee8d8b1b147088dfe8e271c4c47f934e99c716349124cd397c2318c5fe4cd1978a2faca01845d279e119a665c463095a118263ac16900963e6a639c5ad1e15318e32c8c6298db1964830916498cf12ac17943bf9e363c941df8e9298cb196c631c7ad0d01315ea3d86251b562fc42778da6987f510c4e6878498633f7438e852b017243620d4c155035106469f08190985714647f34c258f5214647e9499581ea551c72b46ed8dda4aac301899498431a7c3264b0d8b56332a534d51b1fe9289e2ce90fa8ef70184bbf47338d3e2572398d1f908b228ba331c59907ea51122bed6090af918e66f482e71b92233c6e0457d8c7215f402b86630ade0d0c18f46638da61c7c31c86d30a82015c33193a906ee1dec2be97a328ee462c3dc8cd3158a59942e2824d29da373c79283e91c8d198e39987311e2e289a31cc6d31cb9139e5c684e719e915f602b844f0afa198c31c968c8afb015c586868b0d0e29a42be46398c7e18e47f74bd19a9e378a5c2c53f03b6457ca774aaba5e642a46104a6d8f8a2e12323c68b0c8d1b2622e95b11482027c73590571de200247be40b7889e02dc364808300ae3d543688a6d15561a7c3268e8b02c258c4067926d096e2f4483c82f297a32f4426696b2955702dc364844f0eee3a2c2cb82f10da250b47aa84b70eea020c342844f277617d412683ff06e21f346e882b51dc22aac3534a6d8d92113c05b8f550da2020c02b86df1cd91b4622786c9016e1b7c53846c9816e113c3688a6d2c064e5c364958e94db29b40b440b7984a29b42278c250da22a3c38b87150c0a05a42f08597016d1b462278bb30eee05a43684c25889e17d434f8e5e982f078c489948b26491b061f490030d8100262c6818b001256da5eecf4b1d6a43aa3fec1190ff9103e0718659081d2d661718f0c94d318fc31c8ecb14b129461d48b588cd719ac7ee866f1e0d1ac637b86b08f6334ec6288a690f622f741a69189184a2f3c51c815522b2305c2888a511b0601bc7f3808d028a359260bc15522b25ae487c4bdd982e01bc6128bdd179d305e60b8bcf184b48cc5ed4c179a761ec4a668d831a76588442e87f7020646d405e8c118a22095a5eecbdd299a360a5eed0650d2d2f6e2778d8297af15942ba860925c52f56b65935d256a39c25e0d29923862a3a39cc7390e7a55925b7d69b24392bce3e29640943f1634ae344d185324c02041ca1f0106134434f8a1e92db3adc139898e8107287c4b68541010525b64b68a1f812e0acc6fe80e70c991a6e159869a8ef71dec3dc87671eae0844b2492f3225630823bdc36f00ae1ee43b38f570ef6187c5b783db2f4600649df8df0931b16d49cb494d8b664e5a377d2cb2679051e2588e58820f051c639929b18da041c5b18bc109c6318a0a3cbc118c6041c2748b62820f45644a68217020e30944c68c7304961f14ad986ef0db2051cb768a1e931b31b45e084e118c5041e6368bc118c62f5c4a681550126065c037898d116e3f8c5798c6d0416041c07082a3182126364c6894d02aa1f14125809315e631b41058bd50a7e315c0658c750da64ada5eacaf318da082c5ea86d323a231d25ecd35526f926360aa894d042e06543e2824b18da26342888bd50da631d428c891b18ad2f5616c8fdd297e3c124a6cc6d1782318c5eb8bd518da253461f925110b221045e08c63049630aca9585db18612f566368c2502aa2f0463184e118e6065c4ecc24d27f525360aa8bd5187e27644a68c2493b30d3c1ae820f186231d42a089d8929b0d346368bc118c625345ebc4e118e52f561a68155032e02643e44bc197822d8c5e9c20f1c352f4684383a92ead2f068ac8c6d17a231cc0c18bc097a345646368bd109da31325e8c5f5123a1becb008c7522b231b43ca87c5285630fc633851520852f062a2946497631beca7a4bab870e0ad25d0c3a923752e7e600952116c9094e97c8252972f1c247704b859d961c825c1cae315ce2b2c5698fa11599042614281091c3e3d225b7c6d323ce33425acc5252d592cfe04c804302aa024c02b8145256612da25ec2ed09792cbe96d8a56961b1b4c8138edb2a0d1f8e90587e31edd2b662b6919a957f520c1ff93b28cef00cc33b42e983c6233c1744ab5835a40aa54dc52924a52a362ba90eb0c1929f625681e094f71dac70b456b8ad63d12536c68b2b35292e2c68dfa937326e460b47a781261e9a14ec291053928a60088a4a942b0fdc72049f58da629f2058c0b11429278e382917e81f31a7c07c4801808236fa339c1f30ce51a263448800816b07ec05a4027804e3f3a4c1c0570126260a4c5d6632ebd06d611181b492eb16149c0496d8eee262a4a4c54512911aae3558f648f43437c3d040e9801e03a24b5c79f292524b67aa91dc91db1e6c67c48c180ae4212414d03521351e9e0fb91788eb7165c973475587be5f2a383c6452f091b761ef97728c0336a46d145e782d22afa2efd0352eb1171e16c8e4a816b07cc05a44e5a992267a248c9990626458a210c38906ea213c421941505aa1a1c2b394f286a711f43ce916686635974b4a42f7a5e645841bf41df83be077412f968284a75e0462c4231a21e) (q (ReplayFast.packedGroup 6 0x42c06884b7099e2a947f9417b80460f040b4842f0c42456412680b7049205ec15782a50216044c06881e907be0ffc63c83c7003650fc9fb8ec7126a0bcc51e81a714ae56321e3cc7924ee03a40349053139a13e20f4c01f0b2e17dcbbe85b50c8d05ee310824d085e05a4011844f003e165c0bd81e9078e4bec2fb8ef5151e5a742da92e302c228ac78a9686878f05a433041e982f64564310842f078207a43348bff078e0ffca418bc8878f02dc0b48023003e0f042cb85b518f217dc1e38499013e189479a466982d218840bd84db03d2456400f83c10ff605a431084db085e008c00f83c10b2e17143448c050d8a16d463c85f7078e1264334809e8d8b0ffca418bcc89b7113c00f85970d8a0ffc97d94e92bfe136a362c5b5078617da344c4e122b205a45e28bf107fe0f1c63c8499282619a63128519222512660b480d70a7e3c5476e802b2e7e12645ec41e98c4205ec8ac844f003e0f045fd947b003e0f042278c0109d65a145e5417ba2b2188421780bd089e007c1e085c5049a02dc0bd866907fe0edc0f48bfb18062f8c571902d01c64a3c1059129184a1fcc288809f111655d422e41e983d22f84570905f19a507a63448ae515ce2b6c32c8c6320c623a40f488912736176423585112972027a344c32517ce3cd43138b5a8cd3113c00f83c10b2e17142fb85b529062f2c5e18bc9064a2b5a0bdc24d089e007c334817b151d19a6310824d085e05a4011866187fe31e4ad84647803e0f0405b8a57049a0ffc55446218046007c253866302d210bc02589b1089e0f048ac915d016e11867928f351e5e130c62b442f88c24564227842f049a007c1e0862107fe52645544621816e007c2cb85b50bee0f7c71e898e88c312cc53e442f885e02dc218907f2976007c1e08663094e286c8ae442f803e165c21788ff29dd10be21783a909661882217c0b7089e007ca4084670f9a12c431082f308c2008c00f931f20260934b3e842e8c43113c00f82f3151d153652b93d71c79008e8ac83c1089e007c34480ad015e191c256802328f645742538eb7016e3cd47978f3104723c9c31086250cc1008e05780ad0a9a008c00f8597094e533c26a80b717b9191e34480af0cd209342a686c507fe10c4323932e8d1319a42a68023003e0f0434484310d8a45741d487148e2f1cd4b5e47158b2e4bec25397c88d8b0f04126854d0046007c2cb83ff25f62f1405b97c909463342344c54d049a373c6a7868907fe191c24d4689849a373c1e084b3095a396405b818b2b92027a334c54d00460084008844f003e165c85292ff2a9638ac057824d016e0f7c1ff8dcf096639646db93f500123cd22a6c597003e16d433185f707be02dc24dc98f04733cd4a7c827f015a381a100ca57131d036602580d882ef152c2a687972ad1007e227801f049a56c424d8177020e178405b87150e2e57440e88d9482ef1b642fa820109622f042f0817700ae1c5c38a94e50c1a08042cb85f50936092405b83c104723b943c442398d8e0ad411c8c610cd25b5a11cc4ab00ae536c26c8e2b218505de24d8177049a007c6c582a5055e17143448239069a4a6c6078a9d18791a2605b868882ef02dc24d81770d13080452b866983a2574224dc5e10e2a1c5c110951d29c905de36c8545078217d4126801f1b160abc12487150b2e126c1bc81ab0cd228c40bb46698bc217d438a87170cd2186ca7246698f9e3fc4ad8449b849a007c6c5823982d21b641578239034e41249374239947612cc5564201803e048612695b0803f165c1e085f50bc2048410082af0b8a093415282390a8a02dc3698211003e2efc4b18b5516d62ebc3139119173a3dcc0d58fff1bce21cc1f4941d1f22531c9bd401f8da6083400f8b671b3a0d6c9d6401f841a007c9cd91b50cb60d7c5a6401f841a08442888519013e4ffc06a801f069a42f423a423993062f2c5dd81070da6300c1af91b50a32145426f809f17ea126c5f6420180ae178438a871704021834a7242018242015c11c86890db21b141008745049217d405b83c10b2e1f0c4fc866884030f042e28739273a4fe432d8b8704022da239cc7450a324b3c04f873929611f0e10580b70782165c2e28f731ffe531c329866b1b1e17642888515013e44fc5ef8463017a0c92362c1210d121b643a285f5016e0f042cb8ad7159e137c3348add2e124d4caab46898db2015c09085e1049217d405b87150e2e0f042cb85c50da62b9c5c9820b29ca5474306866913f23dcc421926f1ffe2efc1a6866b1b3919a67df83b909660744aa28669013d08e638a83c104724a84601423987821c5434482a316f22d8cb6b836717524b3411c468982421ea41e08ae30bc202dc5dd86c50d122f8c0718b6306be272cae846c5856a08062f087150e2e2a8c3388ac882430f04100929b17f61c549508bff02420a8c5bb8b6122320d9c5d341218b2e0f0438a820125364a841a685e1049a171436283c117f60a945bb865b01f604845dc834d0b8a2ffc313867a82ef3e3c0bb89c88d8b2fec5dc87b512fa2b843e1962116ee216c36288e516c253545ff401f8f560e0c42d88e5003e3fa432c8b709b3b300c00f8b7c840336742f080b70e2a1c5c1e082011b2a2d8a100c8c302d2178405b87150e2e0f042cb8d9516aa08047ff8dff209211d478642018b8a194c4c082012521) (ReplayFast.packedGroup 6 0x13410f84af095210ec03585c1075a136c0aa8461093225dc24444db9df6279224cd15d095e3cc44a48dad1b65122687483ad0b8201ac257821f009a07440e39211029a3f4456c8551144a15fc18a83111955118625791bc8877055425484af09661044123834d04921c7c8de8405179a36045e2820709aa135c3cd918f21b207e46c28d890a1635ec7f58c4e8823091c25781610952092425980b70e3e049c208945b2d4a03fc0aa842fa37a2f12208c4a90b3a087c026840522825ddc1d4927503a206ec05d82971fa23d6a08ec4b30e3d008e78d8e93023a10bc3888411095212bc0e88f2f1e62381c79a8695004510be259801d2af210bc2578fac885f12cc208843b023a10bc7c48de888770744b39442f8966104408e801d085e3e747d981d12ce638fc22297d907be0f9c7c980610e3e31644d983b120b640dc554442f9f66266c0e88e3e882304742d584b3003a12bc38f9579049e516c25481d12bd610447d68f9d1f4e38fc27a843b18d2365c48583a9057a5844530900916dd10462ce842f10de22547978f311e4e381c34a84f5014210ec6cb841109120ea423484c109864e1c792442f8b06232c47785d10cea3cbc7988f271c0e1a5440396992eb9047600e8f3280471bbc9e3401d80460b6417882eb019a093479b842f0cc61c2c254811d003a164477f822a885f373c21780330b2208ac40888f30b224b24771442f9d26373c7718d4f1e4a00cc983859110164aa43e8945c8047055401142239d263cbc77187471e49008e0e8824d0046007c25784a904465744217866308c246f4a2f4461a90a03fca769732885f093400f804d12a63f7494c8c6126a65bfc30f893d2b262562111c24d0046007c25485990446254c2f0852b227a434485d83330d61088e00f84af0952198c11194ed066603fc8de90bb128d088e331829f0446268423142239d3a4564ada91208047007c22785990782565411194ed004629d4b16900107523bd2011c44f2f6601340dd84a92f6e14241e0861900465edc331939716820ea4a1194e28047071c227804d037617141a689531fba14ac908893d069610bc15787c506ea1a3c011861f171110be15a943d285e587cb248b888447113c1e08599009a088c09397c308420ad44dd956107524e5c2be80651ba21922216cef3172510ae25787848853379c9438dd6845b163411643c79da61c4476b4341ad1a535c9ba433b86820cec17a43c18b6616c452c9602871f0b4c4cc87c127150d96b358ff52f790d6e892888f220909c697e96c284cf3a44a378b9104e2099c6fa4319895e396212ac2490631084629f8256840352dc126948283d3495491641478e221c7c63b413584fe2a1208bc587278221e2074c2fd05f20d9497740b78e3e55e4a7680ea80db1ee461840658c1628149dd40239a0a59bc307401f80ca58240328023003e113c1e0806d054a3f5c05b92fb1766406413680d194ae2aa205bc0b700da019406880d52a210346068806d049a373c05b80651fae0a94011801f089e09241e086b30b8a44b42a080e9044215e40b48a4f085a1dbc3b196db2abe3d243728117031639643be81d114ca095208bc9630e262612074c0e9029a3ddc8eb40d180ca1b7c0368fd7054a113c00f83c10b8a51ec5528f5116822dcc32d80d10262517c1ad86290cf5034612680e680db034408b80b700da11740a38615026a05ee1ef94f9131d051e09a85e300ca015caf4413580ae0934036801f0b2e17dc2da92fb022e019406891ad086202dc1e08bc509b63342036c3c100ca03448d68ab300ae09340118597003e09241d484b307664bec9b0806c822f019429e80d1849a0f040688dcf022e027c0c58146822f015c126859700ca03443b0801f0eda4ac425683ff07be1de405b8023089e4cbc08b875b0c2a080208bca090b71034605b824d01a2007c97d80652d1e015c01183c11b9e045c53283ff013e04c41e5818b029a396208bc01f0492198c2598e59031600c42538f2f1e4a1b0474940d187820194b478ab3016e015c126801f01a2299433184b323c2553403640d1803e0f048f08bea80db007c2cb85f70b6a0f0435985c52b62373c6a78bcd175e33e45ca406582f6007c2cb844f078201942fb8a8f0b6616d48ac837106d61f34978927d17890196126801f0b2e05ec4f18023049201940688663094e0ebc25684b3284a395c8eb806d00ae2b02068c065096612b41d483af003e129c3319159016e0f7c0bd8023089e0f040df8a950856092407d82af054a208c3e68a8921fa0b640688dcf1cb216240c5838f12f9034600f84a70cc6008c1e089b122ba113c00f83c108c101968ac80b707be05ec227801f0782165c1ff824901a2015c03281d703a206fc0e584b72156414c26480250d460b643e696270dce1da436484cd0c190196068805707fe02dc0bd801f0b2e278c0118ac300ca04d40278116826b1544034814c822f113c1e08597022e17ac698411780ae45640bd8023089e007c1e081c30a5219446fb8d3120a210b498f8a8d06e21f32032c1fb03fa01940a6804f1666395a068d159016e05ec00f859713c6008c22783c1055e0a9410887cd01a22b0cab89593167a045c54490fd02c25e6c72b8e31094610a409a905112b62a0453c84ef013d034610883ff22b205ec011801f0782488c0eb81d1037e)))) (q (q (ReplayFast.packedGroup 6 0x15c4148e5503d2078c4e3426ba3da0acc02b8379066e2b1c17441e987520f441bf8091011218ec32082b300ae20a434686870c86395415882a7086254d4135857f07ea07a455e43f5a3de0fd2135c3fb0c76190415980570d1620a415883d12a6a1a3434386431caa0ea415384310b861e6c273826b1d860fd2273c68707f61a2c1e885c30f360ea415882a70c8650f40f4c53f03d10fee31d86410566015c345882905620f44a9a83a906fe01bc34686870c86395415383df086219d43ba83fb0ade168c55b8f5716822dcc3fd84f528be3d442e38fc32bb203843d5916b11e225d4bce43fb8122022431d86410566015c414868d0d0e190c72a83a905620a9c218857f07ea47bc4ee882d15790fd61bc81a72dce31ca1e8c63b0c820acc02b868b10521a3434386431caa0ea415882a707be10c412384012dfa0d942e08701105a28dc7b58abd034e3f04ba343658b821a1c34682a70fcd0c5e1b2831725ca064c1e88541049a475a1e8c317032615f418b92e5032654f44a68a590ee2078218bc19304e20be433b861901060c5c1b283f507f621142fa8ba12ea60d34ad88b8f159e2e1c48f837517010d9613882f9016d064e0c9831784e20be434580b6832709c417c859d128a19349dd845508b2064c0f082af2879064e538864d08b211542ce93bb128a0c2c13882f90cee0c5c10e81e1069a459c86583651c72554427381930c9a115410e82a307a1139e5878b090a2a2c1a1e8c64d08b216749dd84551c720f446828cfd196a288464143d189da4b3a1b2cc2303265cb2138c0e7021a1a7c538410d81ce0ea415386870d1a5974073868b0106015c2ce84a7075e09d4a2d82710c9e18140868222862f50f40f04223880a207c127410d81ce129c1ef83f7048e088a073c10d0eee42b4073868d0d0e597434582b300ae12b4972859d190e0c5c31d819f140a0f4425383651d5e091c8d883b584ae2f121b2c2b300ae065c127836523050c5e07384ad190e043418b8777215a1a2c34686870b3a467c1da932d21c21b640cb824f001e11e4884851e862f1a34343965d0d161ddc15980570b3a428c03290b50cd1043625692e503c1039e34f859d27760c2c00f84a701ce015c25692e5021a1934a798e5f07660c5c15a8ded052e08f4a1296df15810c5ebe991590b3a015c185938b0c9a0ecc13884312c064eec9728389070e3b8418b88d929c61c24846915c862f0e1c02b81f91b220a8c273824f062e492ca71870889cf13548ae410d8b3a0c2c00f84a701ce015c25686d90d8e42d4446867725320c2c283859d27764b94b0181e1134e50f41c386612f0638e4aa88b8909cd039e04984ad25ca086c33d94610db237f432680e7284a04344f98bc48cf71a7c25692e5055e27f233bc3b909663f04013c39d004d19a6158943c88f3585c23c8ff5150d047608e860e8cc31984422811d0cc319840268047032d1986330860f2f2d198604980570e3e167c25983b5032b246c0ca46478b2224fa31cc591143d188615985412c06193454594488c2b3ccc1f38f248c1f0e74063460da57e568a2fbc27d0e9a338a2f5c39d296e4ae22dccf1b2be24ae22d8c5b1003e414483d80c48b6716b478d45b19e364144a9180c581f6381c79a8f2704fe03122ccd679255d165eaec83ef1b9116269d3867c8af318a44f3451b8db25552285c5e10e3d13e688c8ba689eb1bfc94486bc89ab596426a900509ae1c0c0fc966c89b73c7437e801f253d05e600d81792199126600c80210f4112264dd892088e757dc21dceef085709346e744119e360d6c063842b0966020c1d4895308220c8a13dc5811ff23f9208ec5f50239087e10f80c706b63c6c21d827b0966118679e8e851ec510ee3a284b307521934208c68b02c23a6a13dcf6109663cf210fc4af1e35051e2ff8ecc818f0d6c78d80a18966031c0508431206612bc2ce872c8143028425780c71e1a1d3c79840a1895e031c2598f631e7a4b940698e3f089a3e740508f632a2a09ec4ea40c7895e12cc02681470b3a4b941da84a90862113410f8f631f5a38fc7d38f9d09ea146c45388ad0fae1fc4002827b018d087e0a3804d0b3a0ed42268431095212cc10f95791e623ccc7978f270b061a5427a86bb1152146a10fc4a90966093410f8f0c828f3c3425981471f661e140b0951504fa30a21edc27d0821051e2598785028e3ccc12684a9043f54541ed4147843e12cc2e28147049e295c47c8e3c88230b94aef425394ae514471e421f8966094ca8a821f27910f6e6e78f371e5e19dc7984027804e008a129c70b04a50d6e01180271e35094e1299578804f12ccb9c821f048e009c0aa93c907be094c259804d05b253b425484af0376049c21781c7200a03fc7de835b0b825a941ec97770ace106c1da435b90e218e41f993f11f61094e2cc85b70bed087e25982490e3d052e093814b016d009e21d806b095212cc02680270e3e17d4a3c937b2f22106cb5240278876170403584a9095e12cc208821f009a094cb5283db07b211cc4d28d8921b23e2c01392dd20e6097cae88c4e84a710ec331815508c212a425784b30822091c02683ad07521224802930106b60a9c1298f3486b7401498083c3043e01ac2e084db066a436496e84d901de07e41528a0d03a202ec35795d10812041c57a8c6918ba31bc289835a8913) (q (ReplayFast.packedGroup 6 0x38d4343837f21ce43fc40a935b07720b64ac392b680f33c6c6dc8f331c0e02ec33a8dcf1e4a21f403c80c31439052640687d5266a3c920a0c3df02634c7478d40bb84ea02ec0a482b303d21a1c0c9819903464cb434580570d1a04c4b2b96a3066205aa098c1990d1a02ec0a482b303d21a1c0c981a322f605043ba868b00ae067c2b2859b140a04c20d1c25f289904c61598057008a3b740aa8a150262068c0a684230be5068e0e4927b1d35067e0a4819322f60acc02b81e90282193c56c814c833305240c9814103d202ec34582b3191e101c32790ad15b25a8c5089657095e3f1a0c9c14903d24cb40a0868b21d20f74030824e828305241598057079205043438e08828305243458ab903d202ec0a0816124723a6a0a0c149108a1a2c05d81410b3605ae17e8e9a828305240f4933f23b20acc02b83c914924dbc0c9924b07860f2c05d80911dba0a9c0cc81410d1a068c0db84cd039a12da0a0c14907960acc02b8edd0176064c92581e9078605ac9c4868b15721dd41ef81cf24b600ac08c970b25be0b647868e592b0a05046f98ec483333d9cb2b419382d605240f48c8f24d20a9c05d814903d21dd41e182b10792323c2f3819301a6067c3458ab90332129c7ad824e833f56c423a4193a2fa05220b5c149079207a41598057091e21140b58c8f149250aa0b5d24b0a5212da0a4c0bb0566015c343868d054e05ac8b081930c8618ec502814906fe0bdc03093870ef615bc83a81d90836114420b909f193a395446081af27e505261598057032618ec502864302d61a1c8569393033e05249c3419f82d64584714419382d645843458193233e093a0c9c16b05ee09d4996416b81761a2c1598057157205aca458e2900c2064c2b386410b3648cc17485c71db2513c84489ea832705ac71480610566064c0aa921c832702ec0b58e2900c21a2c55c82a705620acc0c9819f2466099c1748f0d2bee3b6455482752342584c98e42e980ae55cc3d3943484cf1a1c15980570c1641d4694936f2bfe1c8a0cfc0bb02d638a40c980bb0d1a1a1c1598057201a067c2ee94ee83274b94a77919e82d71a2c55c82a70d1a02ec15882b300ae170412383652602596487186410b3a166c0bf95c102d612942a595d302aa468c5f5416b85fa58544d5410fa70e0f5c986837e817709d40c9810f01220fdc0f4868b0566015c213933f04ce05ac55c948b01763fdca1882e92c520a9c67081a285d3075c144c1d1096d02ee0c9810f012207a4159911d02d6043c0f48427032602441fb82b300ae0a240f981f7061a02ec17496b2861b07dc0b58193021e0fdc1538ce103460ba62a881c321710a260878775032602640f4868b02d62ae421383f72b0a0f0c04880610566015c76e81ff051247ac357428985660a9ca55416b84ce043c0f4932d084e064c048809907ee1dd4030834d0d160acc02b861907ba3fd4b5182b120ea07dc0fe8fd11566281c13581312c7a42d4372958502d6472c68b93fb132a282c1be943d0a22314c42c82b709c621041868d1882635614098426b91f6437490c4267848e064a087c193048e064c030970305d20acc02b82a704d6043c144859d25ca516c925804704ce3aba174c2b300ae23b452c428984d6043c3458ab9054e1a340c9970305620184159805705124cb44b7910108f655cc90e944f097612dcb798e550a520dacafb95851ab90a26135810f0d1a064c03082b300ae190431d949d2c1e07e40fa91af013509ae345868d03260184bbf938725e61d9c85a81d9265a357c228854b0769064e15381930d16093c8b082892cb1064e647819306ca38a20ccd5b12af22ff429080a71809064e647868b080e093c1ce81e9217e0acc02b85c100d643a4aad8ff526022cc43468a3706b6064a087c68b049e09d40cc932d0ada0acc0878459144e095c925410f899a09d40cc82b107a60f3499682b30346043cab9944f04d614049f5410f84ea066499683d3099e0acc02b82e90252043ca0b952c85d3015cbe294348333522c26684cf0d164e0c1598057049e0184b8194490d1a0a9c15881a320ea598c302819f0afe467c40c833d03325224a279573243a44046d08379253a2fac212958483330664abe4289acd6199c2668a59054e0d940d193012f7a0cdc673909c84d709ac3ce87950f3618ec321868b051241741749163016d0ba61b5816114aa0be2144c26b03d20a241e7853f0f3a1e549a482e90be50f3e32181e904d60a243a0852d0a0250a41bc42e98a7e0acc02b83cf029a12fa144c2b300ae33c406b81cb037e0dfc7de802a84d707a4159948906fe0084009879d0f2a1e6c31d86430c82015caaa837924623dac87685c1178a124c26e41e98c860ea434582a7056209ac17483d1079217041bf868d1eae42d4037877503d20d34343861905662acc3928b730ff613d47a880e10f560a24487916b0a221acc05e956d0d5612d20f4c64307be0ea434582b104d607a417483d10d1a3d5c1e490b50eea0b6421884f528be3d441af974687a30ea434583fc85d31a34343863b0c820acc02b857f23da09ac0f4965d2fa109ae1d482a70d1a1a1c345863b0c820acc02b809906fe1004b7e85c11aa107a631d86410566015c414868d0d0e190c72a83a905620a9c1e881e904d60ba45639215182e271a174c6430c760ea4343868d0566) (ReplayFast.packedGroup 6 0xdac98f80b6862b0bdc2c382b30cea2904adb930f1016204c4068ea11c8a370c44a886b0faa21dc2e98f1b0aba036422b84311d4a364c9a68ea9094e3a8a14fc2d9263e13920a4c8f9049d019e2e2827f007e4b6c8c793d72a025a34473856516320acc02b8247062a0cf41a9829f00c6019c17b85870cea290419881492b6d0d4e03585f126010cc616c8330867b4f5c2b2856d25b602b406c945105163c6c0248245266253c4198d2b727de0ee218ac27f007e02b49e982b308620364997427f85ee17142c386751c0e06bc0ef827f1e365e54407880d11ae1f5421e83150072174c10f855b0c624f4c73c82671bbd0c569e986750b0e0bdc703827f2f2a203c46b843d035e15ca186c2ed27550bde01f8f3484eb0e74703803f0cea3cd472c8199043e00e2133c1af026e56c401f85871c0e066409b890327225f0495b9455095a3cc201cce07267a20343ea880f11ae00e413d8e3b0aad07a62cf89e283bf113c1ce81af007e381cae088371e6906be22781ae839348ac78d41af807e381c0cc81af07be072406396a91c0e18541ef82b31e36091c063803f0cea492c0c18f331e6a3964749858726d216ac409880d0faa17440058f31095a55e20e4c1af007e07240ecc3ed224507260d787db007e0e7470383ed2d9106be01f86751c0e06bc0e481d9073a164cb649357101a1f5440b82471b9507660e481af007e19d47038f1b1e66515401c93691e62203425681cf8faa55e42aa41c9807e06de0cc8e06835f00fc1538e07036e066401f8675035e3ebc41e85fd27a63e620d7c58700724da4407880d11ae1f5440b85d30ab618c40d741b7807e19d470395d1007206dc76a8ed30b0e4da498a883c836f06dcac58fae836f161cbca880f101a235c3ea9017102e06be1238ea6833309fc79a4193807e19d479a853b1d6d05b601f864c82d305b429681ad02d2476ca15848f03ea1e6c20f91af149a49f20b4c52d22b2388493681ad178a05a436986d70326084c0ed84b308ce00fc324416982d24c141ce8199018e3f820ccc52d1c4245645e28169260a0ec424a926d00ae142c2bf41698a5a38848ac8bc502da1254936852b0e3e282c8a89167089a146c27f815f033205a478b4199978a1c7cb5f8199049a2afcbe194ec833315f42fd41938a5a49b40c984a70956119ca77803f27bd064e2968e2122b221cc5e286d30dda1b6435995a925463f6c9608725121e186498284b306f253ba0b6c52d082e57ac1a9845f0952395a0b2c1ad20ee455c0fa91ae82972ebc56b8bcb178651c448f410d86d6259207ac35f014d02ee11d942680f3015c5e2944f0ca244ea01fc68b00f200fc05d86672e761a3407a81e92c6a059485696ba81eb00fc05d866708fe03d407881f703f60acc02b973b021a114c70a410d8d1a01e401f80bb2e76199cb1a8165021a052a0b2c0bb23160acc02b8bd70cce18fc39a8ac71011052e01f80bb2e76199cb1a868d00f211fc07a80f103ee07ec06d918b0566015c5eb864f215a4cb42cd8f1b056258ec0c9933102ca052ca658a9a8297199c23f80f12e76052c17a85031a99059660d8cdd15fe47f465e414b8cce11fc0fb81fb0566077a03cc0bb007e5cec234807908621134a5b83be80f309d401f81650176199c23f80f103ee07ec159805717ae5cec03c864f215a166c1bf814b184d059605d86672e760acc54181a306fd043605d973b215a52da03cc03f01765cec333963508fe14a472b403f81760acc02b807903321a2c0d7859b021a1c2c01f91e700ca05941fe84b3048e3cccb548e9f2bda478a0b2c10d007e1a2c159805723ce06bc2cd8065017606643858ab9140a18ec304807925d205b40b286751e36471c65c855482db059478d8c47188a312471693a50776478a086c275035e166c34580bb0566015c0db81e907fa1dd499f932d26de48e425984ad021a29244f18f0d03c249bc9a382d7108a05b48f284f51ea20d7ca2f41b7833201e403782b303920ac40e781b70f622cb20e7c68d220106de03c8199035e1a343438e55056201bc0e482b3039e2c9c6258d35036e35a20e7c0570c32073c5768b1506be13bc1068d75236a2b5c5928511156a2c8a0e7c1610f4a073c27789d1188e2f0c615820f032a35620e7c4e10c6e24246aa41c98566313c6b68b2b039236220d7c68b033255e438f8275035e073c6c441af84ea1a2cabc819900f202ec159867503d20ff43ba80d3048e0ac41539719035e13047998f251d264f2c2aa41af8e3e55e40d741cf85661a2c38f81992af22cac6b68c4f00f201bc0e4c1b7056234e20dbc20913b644c448a41af89ea3d443fd945f23aa47f20cfd1530c1654d20ccc68b0176185203cc079089e02ec54f407980f206640f482b10d1a0e740638455089a18ec321844f0566015c30c95b1032e28142a58bcf175e2d5c5e68bc915660d7cabc8d75094e57ac5e34199889e01e405d82b301a60ac41538875080a56c40cb8275179e2b5c5b68baf2ade2d5a03cc68b1e360dfc15980570d1a1a1c03c84310c8618ec99882d90326281472a419385b24adca769515024e124203cc0bb08020a9c158837f056601e405e93230516064cae981d303a209d49969193048a286418a83112c2a45a42cd82f4832701e4159837f27aa0a2c34682a70326436c4b68f0c83273c6c0208079007e))) (q (ReplayFast.packedGroup 6 0x24cba085f5080a0e7412790b52e224c041ad8ac52b622eec5fd8c03014e32a404f403583be0acc08382a501f63cd410f8dcf006a0f7c1168f1b09360664a7c81cd29fe381c9e9856d04fa4264089810b265e3c34621867314be3a4cb36817f294508b601a83df0566041c0ef821f1b9e3cd415280fb073a066411c94f9039a381c134856d04fa044c085804b1e1a0ccc1ad8673077228b4add8e92806b0acc08381df043e00d479a82a5033208e4a7c81cd1c0e09a4bbe856d04fa044c085804b049e28b419c8f0c843f04440db40359e36077c1598107054a373c01a8199047253e470394ff27a65df484c932f1e665704127966b143a3c920efc2b3020e020c15e8eb72bda09cc0d181111e1a3c6c6e78ffd2996075c79995c11e4e3cc492b843303a25f6a0e7d5ef1e69073611c826d29f1056689f8613226605620e4c2090b1106be17f82348347020c972418f976e4c7a09cc049147d046602b802d00cd043ea4a95d08207058417e82f906d612f2080d5d128bd039610b90f081b30ccc49b4067808a063a01cd5d127a1000e2278f33054e0bdc2e2803f0cea019c00181df2ba23c6c06c80c7043e0f7c01c40d98006077c2e28f1b035e03646e083f304e903660018e0705ee0364222803f0b0e019cae881df2f2a3c6c0d780e51bc612846f084ad091637a2072c0d907e6000c0ef82671e3503660018e07007e161c03395d12f2a20343ea880f11ae06bc17b8675107a405c2ad8dc707e6174a001c0e501b2000c78d9357102621ac6ed928a81cb03640018f1b056603943cc81012d26068a080c0e50f761f1c3d180bd01b201bc0018f1b0cea4d5c40687d505ee203c46b858b0566040c0878c0f182a2ba464d8100821f0bdc2e28587056619d4afe95fb1496205c21883df296e0a2c1749386820730345778c5b18be038464d912881cb171406c806f00063c6c33a9357101a1f54158803f0b0e0acc34889190ca603946068c3915de258440b83df2e0652da072c5c5007e1a4433286531232000c78d867501b24d5c40687d5249e0bdc40788d70b1601bc05e8587056611ac44987f902062ba4afd8755102d0366033803f29f1000e072806705ee00fc2c3839d0006295c13b835b1c920364a5984a71d9d03661ce803f0b8a295c1ad82f704ee39242cf82dd1d5a0d044f14003856600fc2e28b190ab203942569167190e043c1ce80e50b3e12b4159855900ce0bdc2e285870cea000c10f8a410452203c40688d70faa129c08c843101b24accbc680a907be5a8c40b8f5b1d4210e47524119a03a292c7664003895a0acc2ac82f70cea04642538002823312b4159855908620364054894118d65a8c638929318bd000e2ab88db102a4da4a2080031bbe378c6f78de0821f039425680670b8a043c09c85c5007e463c9c18118827300fc15980570669046612382b105661564256803f163206fc2cf89e30696129c1bc8e050d9e2cfc34892d924962d1a087c5c5007e161c0878227101e235c07284ad190e0bdc58c86751e1a46542538fdb1e621d441c98992821f03940878f0d05c64c62087c59f073a171401f918f06b64e0c4f183b881cb019c17b8587056619d408780e50ab2046413b8139032754540a3c1d1256d04e62e28227039e203208cc2f7007e161c33a8ed71d9a17f408c8a571e1a59dc172933911b504661ce82f70cea0d6c0eb819281cb0394087806705ee00fc33a8f1b0082046452b827703ae04e208ccf1b05ee00fc15992b9086210d43b28a9303a60462072c10f00ce0bdc33a80e5028e29040e48f1b23d204e20e4c5c5028e290401f950705ee161c58c82b30cea15640c982770bfe08a47f2880b101a3cf42308bd110421f540df89c1102e174c2aa850d0862169406c809d2d9a321c158825d15e23db41cb41939c923b5c7688ecd0bfa10e46c9414785ee00fc2c382b30cea064c78d821f06b615647868a57039217f40a341c99fca18bc01988db1bd2205417296ca8327010417b803f0cea04e413b85ff1fca074423041399dae3b4421f874b10cd03960e98067007e03940eb8a5681cb075c0878067133e03940e441199e3653044928f9c81cb0bdc2e28a41133e08b440687d51016208401f8587056619d42ac845701b20a2c98793350ba6155413d809d015207342ad85a30b4e0f1c52184290e9a1e943a4825d2d463a1c7c9818b01ca0f648c88b5a821f0f7c033810f073a031c15985590b8a4adc158811903ae396401e803f2b72064a08cc03f1632295c17e8f0d246e30a4937873a821f0a7c2e294b707be0bdc08794a50bfe09fa087cf1b0082171401f85a105ee0acc02b867500865c0c03082472ae64d6c0c188130ffe055476e810f203600ac21881190a7604e4724410f841e02a4067825f112e043a14fcf1b07e21714a5b83df0566373c030957302aa4ada13fcf1b00820bdc2e286751efe0e9c2fb91f703ae56fa033c5c5007e463c159827f00ce0a7c12395c125b602b42e2805701b20d4c54f429f8b8a09fc01f80ad2a025a3496d918f27ae239c2ba85650bf20bdc33a8149053e0c54371824f203635dc218933704fa3c3218ac5c504fe4b6c9eb803f231e239ca80968d02920a7ca3f971480cf171413f803f015a4b6c8c793d72a025a3447385f927a60bdc33a806702920a7c18a901b08624cdc13e8f0d0666) (q (ReplayFast.packedGroup 6 0x22c049815516523134865820b1a4a1cbc8ad834d06ea45bc6c3408b810245645e5808b2dae51a2045c08106ea361c0458c4c812f020404b96091b0d025e5318c4d0102084c04581550329022e8ac8bcb0102022c66c964528d1022e5e591591afe02042778d850f8a022c4218d24811702048ac8d7f179601dc6bc851506c213bc6c287270426069404580972366031204bc5150e4e1ea442389050eae1acc619408b80ee35e40d2832105b245646bf820700fa344c9058167057221340f894a11dcd020604080230afa4564a34860117a62f2a041d24906de03e43c24081a2b235fc03b8d791b0e145469b8c4d06be46d203ec02300ee35e42a08d870e4e45646bf87a90a222ca4105853f1ac2020489b84fd1ad610247fa8c9101c201f2040d1591afe082c0f6807d984a030c0834077a2b2025c6bf808b1b0e1ea4041807d1a6e01dc1058d610196146445988dd01020d9c69289230eb1025e6bf807d1a6e01dc11b8d6b01020d9c6268d25012e4a3c3f990692b5603161518c90812f02f40b4408b80fa14bc69b4083869a020603e8d371afe3e345e596d728cd01f603e80811b0e0d7c083408180fa0d346bf85270e6a21846c284ef1f1a2f2a03ec07701f601f46c3912d0afa180203ec07d1afe029c11b8d6080fb01dc6bf820b0f6e0e0c42e87f71ad64a3c05e807d1b0e029c0b48d6080fb01dc6bf820b0f6e0e0c42e87f71ad62454037928f017a46d428880fb115644b42be8bc480ef008c594405383561d72028c01f049d00d64f188c72aad008e0118dcf00a200d402983f31e65014e0118dcf00a200d41f780231b9e014401a83df04923a4c02a801f01f6031c95b95b100ed01462c385930b1a16447998f1b1e6a1b4479b403580a23a4c124805300a200d4799405380a63c3413e82731e6a0af475b405380a23a4c15780830226042c0e8807d00a64adc1dc870512aa503a029c0231b9e020c0e8803301f6014a03ec0231b9e020c0e8803301f60b64029c22b10261fa4ad8807c80a3008c6e780fb045e4f0cade824f0106007c0c940359d2600d4157870b0046373c159810701f6523401993690b0e241c79291e31016204c9c8800700a2014c2ad85a510421fbc43582a526021bf40408eb704ba0a3441a906911222154238857b187230d41e188991876138c61e40818046373c07d82bd12763cd4793887726c63c6c703804b024a4b6c05681b6806b0abc74980231b9e1714159810701f60a94a468587120e4e4402980350af6215483492811826302c2778c0f043655e42568a90806b31046048c350cb60a3441a889109d213bc8ce8c3b060e30f2011c24d006a1c7c04581110102008c25980c88047022c2cd806f0046044406a8035012e093415994b72e3e031422f86092bba4a12062c08b012e0acc2a094f30c41022e03780230222035401a8097049a05fc665808b08ce52dcb8f95dd0bd20354088817f011600d42338115055e12c436c8b848117025c06a811102fe332c06281230102022c22584b31d2905fe31a80348247024c11095d10c35035606a8035012e09340378023024652da06ac2b3049a00d404b971f26e6044406a8097049a00d4af88123a5d2167c38f40d5806a00542d8976d012e0314ae88093129d031644c8035822200d4091806f055e008c06a8fd7010617342e582a501260acc07d89691882304c102865b1c0e573c30c927f018a4c5c9e98eb68247093479940d5812e024c0418aa88193011c04b83172dee515c5f4402382460e746e78047012e031c08a81110102212c1a68dcf012e048c15782a5073a031c08896a91c0e0934011809301f6020c7998e5901aa4da430c88130fde032479884a1095a399a091c1231b9d020e0418e068247044470381230107020c0cc4123812e0abc1528123069a0444011809301aa18642dc4123812e04440118093054a0abc90f8b57181630d42dc8619266503565ab8c0b26a230d2035c2d92661008e1598107004604440358083857a57b2035c2b3020e087c011c2b3020e008c15e95ed006a0acc035801f1fba008c04180930346411484c80d51796520cb5f96490d35035601181a31e3608b4159810b022656c4091802303463c6c01a806b003e3f7404188991afe138c6b9931d2e12592416c838f29d901ae0118083006a0accad0824f0e3e0734ad884b3064e12c432680d51cd9008e1598107054a00d4011921f14ae153408580ad25b65e2c0bf97410bea1014111804b049e4c0403581b793e20c6a0bfc2b3020e008c52b82a5243e042cbc589e92a02153401a8899055e05fc127871f045e59ac0e68a9f192234dc6bf8d6b040a1edc147924482ff0acc083802314ae0944152921f02165e2c4f4803511320abc00f877f2a2a05fcad880a1018e077c0db8d3683bf0acc2768f111b6218ac2d641b783be0d7c6c3417f81260acc5dd8b7917f62f8c8358c02804700d444c82b3055e024c1a6817f036e007c295802317962eec5fd972709be46d49288bed0a22217437d8ab12c925432011c0350566007c2958249069a226415795b10046077c116c3ef1b9d077e69b8d7f040a46d492884e30a2221746b9963911721bec5588d87252a35e20dbc17f0566041c01a824f0e3e0734ad881d1036d073615982a501262f2cae08a9f094e59620bfc34d006a226415982af054a) (ReplayFast.packedGroup 6 0x108c0948f47007e166c32493bb27161b8cb6b8437856a091c3c4416b884609340b54423807e0934094802d008a164c050815506fe147c02d8061037a17c438f842308fe51b49a444238f3e259a191cf1b1d3617ac030851a863f091caae82b484bf04a421894b72fb5066e127815d807e1482094c16d007e4ca40ae849f0c7e13342b285950336381cabc812908e610da094c4cd0b2a18fcabc815d007e4ca42b2819b093e18642d183fd076e04a441f8d9904be366c3d995191b1a58247fa82b48253133464780990b2a127c1fe803f265215940cd85a3063e0574094863323461aba094c061007e168c31f8323093e0f0c25a8bb5193a108c09444cd8c7e13344a9857c899b0574703803f0c96182499484dd29ce0c7c24f863f0aaa2a4419185a314b2155c12683ff096a2ed426686a7193a143c7dd932114dd155e0ae849f007e192c304863f1c0e15542d1883f26da55e4af68c588aab00fc325860929ce4ca418f8a732af210dca5b87552b824e4c7fa847d048e522c15a81f7218e0da41b982d1016d10de6b18c4f018608da0aec63f0c825824145803f06ee336c17a815d0272074c2ab895d086e1552320c03f2c120ad414583970c7e19040e8813903a601244ae8e9b049224f2320c63f256e190438f97148c83582401f86190b8a09340cb95b1091a2e3c88f8b80893f18fc01f839d2c5a05b4320841115060e5c2a0831f241e5824a5784b9056a127c18b8cdb2e520b42320c5410c7e0e7420884b9007e58b490781e106ee244c18b463f807e3082081c53f020518ee4d782a3275518de28a8d0a884b191421246358e5a267c0e98e3c82b34f4c0ac45838f8a04521c0c6a10e7e0aca08ec197023a100a09ec6b3049a0e0401e8137256e4b947db871f01d60bf440987ff0b22060c09e4381849a55e2002c005256e3cdc3238f2e800b4adc7438e811d0639fc2c193c511de23d444a8815205e4d6400296a91e360e042ac91348c6331046378c77014e3162317c2a32ecd04461718f0e81ab2ddc5f98bf9174d015e02b81108047008c06a409780ae008c04b40838046020a08cc0230231059602b81648c43008c87240bb80ae02ea03cc02300f1019e02b80668297008c0a5406580ae019230dc0571581122602b848884a7008c129461580ae5cf20cdc0570335184e02b866a8323015c0c845fd80ae29b22fbc02328e501b602b806c8afb008c2be45f180ae39b22f4c02316dd177e0118b828bbb015c38c45d380ae1b322e8c0231755051602b81448173015c05c45cb8046534a2e1c0572e91063602b818c8b83015c824455980461562059c057016516e602b92528b63008c6e845ab80463e5a2afc0230abd1696011925e8b47008c35f4593804639422c8c02319e1143e02b850e80c7008c03140f9804603e22c5c023107515fe0118e46805b008c016457b8046477a2b9c0571339157602b94348ab7015c82c4557804626b22aac0231d55005e02b80168a9f008c341454b80ae4f6a29dc05717b1149e02b90c08a47015c33f444180ae11020d9c057036514860118a66833f015c0cf451f8046487228dc02300ae4222281c057254d14060118b2289ff008cbd444fd80465eb20abc05702ad13d6011924a89cf015c94144dd80ae2922267c057148d126e01197aa870b008c1c2449380ae1c1a1a1c057068512360118ab28917008c582447b8046262a0a6c057029911d6011854e88e3015c7ba446b80ae177a230c0571531115e02b975488a3015ca9a444f80465d4a191c0230645112e0119488887f015c7e8443d80ae57fa21cc05725e90a2e011828a886b015c8bb443380ae47ca214c0571361109e0119420884b015c9f2441f80ae2aea202c0230ff5100602b903082a3015c0a843fb80ae27da1fac057142d0f8602b892087af008ca2843d380ae280a094c05702510f4602b8f16879f015c78343cd80ae3c0a1e5c0571df90f2602b8efa878f008c24643bf80ae5a521ddc0571dc90ed602b9666874f015c76e439780464d1a1c9c0571d910e3e01196268707015c726437f8046513a1bec0571c3d0d9602b8ff286a7015c8ab434b80ae37e21a0c0571bed0ad601182b4867b008c5714339804624a219ac02315f50cc60118b0e8637008c57e431580462bfa17fc02316110bde0118ace8137008c04d402b80ae00aa174c02315d50b960118aca85bf008c58942bd80462c4215cc02315a50ace02b857e8563008c57b42af80462ce2153c02315b50a960118ae6853f008c5a2428f80462c52146c023165909fe0118ad684f7008c592427580462c7a139c0231641099e0118b2684bf008c59a425d80462c0a11cc023161508de0118b2a846b008c566422d80462be2111c023160108860118ae0843f008c56e421b80462b420f8c02315c9077e0118b4a839b008c5a441b780462b520d1c023163906660118b16832b008c583419380462b7a02bc02300ad05fe173864682d30d9c7e2884282cf0b9c7914125878649f2091c71d022b007c39041139cd20f841f68e74822350b48a49058821710d41f692b881f7000c03b40d5856a432c96d40c99e860b7c77540c5842a06b429193a2812f083c48d853f229e3864a9994d2812736245ed8bce8117082c8ac8d348103030c612407d8f8a1bec968906680ef020403e91591afe01dc6bc80971ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x6c11f81270256019c08c803501d2065c010801303c600fc14c80570aea159c9c591ed07ea11043de8bc480af01b400d823f0232015c322863d0565015e00d806d052e4fdc10a806705a2006c036829705460a64124802126d6049c0958119006a03a40f1809522c2136492c87970f3648f4761944300ad02560cb803f23162a7cad8961502962d5a00dc06700da046400d803f012900d600d803f006a025615a8245263615bc0599602806b091c124823f05320a5c04a803508b2101a04ac12b191e00849b5812f03c60b34b86853b038629dc26c92590f2e0254a5f41198252034e8e1816c80db004c03680d30862597c08c40d3824e04ac03680e900ce078c08c80d308aa014425c4119824e04ac03680e9049e007c9ec40e9800a0864225406d824e019c0f1803f0eea04a40368953003e50b4b8880b914e202d629f84b680db019c03680958eea04a401f83a92656593a036c7750252049c03381e32105019e0338775025201b405a8095023203a40098021025604cc093812f176e4b7c8414119807e092418982472e1e323cac38ee10712113a074c067007e01b4074859b1866108422740e980ce00fc3ba806d016a0b54094809527760ab204ac6450c7a0acc1218ec103ea04ac04a40b580da00fcb04938a816714f4469893080db019c3ba8129016601b404c8fca816700fc15a85210b361a940288e1101224ec42ee858b031d01b601f87750a42522c15a812912a6113c036938b06f218ec1358337016616741d594f3127902ce29f93a102be32741dd855122a20d02036c129086214f41b7891322ba12d2033c06d02da470c033406d80ce41fc298815d02ed019e002806d0166019c30593d52c8e435c12782cb0b2a54541e889b913d502ce02b806d800a04a42cd801f0d4a43549f7970f0335019e002812900ce01b400f80510d4a5c3c469923c80db0014033903b186601b412782412a9a4b54156960c80db019c619800520762634aa64067800a04a4229845b08b200fc15a85212e520144a824057825200fc02b871f0a163f742ca824906860fd40328067118e30cc0fe85b080cf00fc02b81290a160d0c9c581e3119e423c25d4057800a04a401f80570c16019c9bb833300da283477a906d119e5b3a036c60b007e09b400c80210551019e02b80b50c1643bc00280672c12084c2fd888903fd019e3058005025200fc15a8521141a16547fe89c920da14f47944057800a00fc02b8fcb00ce0ad4b948bc480cf00fcb04938b00ce0ab49de4067807e58249c58213025214fc73d4057800a00fc02b96090546580c9c59397166e093a02bc129007e0ad402b859504923ff4a7482a129fa3d1a02bc1e3000a04a401f824f0af600d4907938b119e14fc25c4035807e47ec168966527161dccb67400580ae001403385e90b22091c225803f025201b42cd93e927da4f7c936853f1cae509421b8035070e160c07386fb025901b603382470896001401f806d049a4e2c38f80b323520b4a059c24d000a02da033c057025205546c88096800b0b641268057025210c4002957905da0bc407385b2800b00fc03696032716015c002859b27da0bb41df94f300ce11e4aae80b280cf015c00282f105da039c78d8041007e01b4b01824d1c6a4f7c2fc834d025210c430c875500ee0e8c431886f27f6362411b8d811ada313c68585150ae2104c913400585b200fc0369603049a015c0948431000a031c1ce824701d2019c3aa902480cf00b48c580f72aba0184033851e81d300fc059c371056900161268057025202cc08c8005007e03a4690831e823300fc126871f268a0b0412380bb86e20e3a059c03f00da580c126871f0252512400280b307aa02ec5e240b3849a02cc02d97c50bee097a002c00508aa12ea05dd7c502e655f2059c03f00da09340748d21086e19242ce825e80db015c094803f0c8a14f431e87770ee61d9c29180b32af201b41b6815505f23a34977800480db00fc02b877302521d9c29187772af214f403680eb256e183c02b8129016614f405d85cb04ad02ee05d80b3007e015c3b981290ece148c3bb863d0c8a00640aa825f154219c427340bb825202cc01f80570ece0ad47f687730a461ddc2e8839b0c8a18f41238435017647ec05b40bb825214f402b8777007e0ad40598fed0ee61d9c29180ba8167015c01f80b3056a0dcc2f4877302521d9c291853d0eee02ee03692b72e2902ce02b837f0166091c01f877302521d9c291853d0eee01b4aae80bb2bce483c1bb8bc5093a02da05dc05702521ddc29e806d09262f12059c36f277d015e094803f02d6108c15a824d048e02cc7fa841b2aba462c03080570a363a6a059c12902d600fc21182b5048e14f405d808502320c8c2c980a10166117a191c53d2f8a0784150837d2a15046605d8085025205ac31e853d21de046484040bb807e04a40b58645084618f415a853d08620dfc19193bf08e600b42c980a10a3e02ec9a48061207e0e9416c902488e70c8c225812902d65b3c126816b02521164b3d869f04bd0c8e225803f0846091c12682b5025205ac29e843106460784399949486470dfc22580450b26028449e8a2f06fa0c8a211d60902d700fc0b5859b29e64eec211960302523d1c2f3847305e6091c23f82a1056911fe01f938b0f92213c10987970d8655fc7c7883888e7) (q (ReplayFast.packedGroup 6 0x10f4b0482b501220bf202bc013025218f400d8645087a00fcb0482b5012214f420f87812d823844338857b012a1ba402b4095ac12004c094803f056a1914708801b012a0baca70409582520ea400995d5003502463b5875f2d82174a00dc01b002501de88c82b880d7300c1ac8ba880cb0dc4ace401b803602540358065025200fc05d83a90122323ca79894501ce02cc03b812881cf323c1d4814f02c6115c0738953193a04b422d838905d62a441ff819f2a81039e00f8a7700a102460b0812901760ea40488077a74201da048c0bb007e04a4032806b2c06022404883a90b3653cc073802127e6115c1ee892c81cf01ac01f859b277602ec745812900ca025400d96032a4a09349fd824707524d0c47d87090c0a0e241799079096e116c6ee40bb800a540c04a8371012a01ac05d96d70e5502ee9fd8bc4803701ac00d4095807e0ad405d809505b2019409484310b661b641ce8455016e031caa740bb92ae0256035803f0f9a02ec04a938b2c06007c2cd942d1c224eec7708709047623ec932826126865e9a05dc06b007e1f3416c81290862001405d91612716580c290870902963b8205dc06b007e580c02b4095817600fc035960327161f3404a94a30a4216745cb4095807e01acb01938b0f9a04a40738095277e043447d87091dc21674081410da686093c342893d0756035cbcd4095817600fc03596032716025413240e7817600fc035960327161f3408687091dc202562ce8094817700fc035960327161f3409480f70ce2462c29d847d0b2a106c05d838f2aba093c19d89a911f6550205dc12901ee01ac01f938b0a761674548406b825214f431e8645002601ac05d803f1c661a7c2278bc481771b5490d84ce812b1654a84406580ca02ec096809500ca02ec09480e7075200fcb01938b003e50b41e69151036204be9a1840681cf004c36f8735007e4ea422740bb80ca0254094806b075202ec3c583fc81770ea45488013007e580c07389450e82165405d935e81cf0ea401f960301ce1654647935f0122022420b846081cf00fc097406b86ee004a032c12900d600fc03283c11ffa0d0c93685fa80cb01ac2ca801f012a00fcba680e72dae17841fa83c9067e01943048d070b61039e00f8005025210c44c6801305b20bf4050930a80d700fc073806b0026079c9c5960302ae1f245e24157812a1f141c581f3079a1c7a035c0e700d60dcc009406b825200fc04a81570c124e2c303850d2d2e125c002824f00d60ecc0da80b680d70014127916100d6004a0abc013007e0014324859d049e4584035c12908623c6ca5b806a81cf00140948431007e039c00982d9049e4584936864902971674985412fa4da1922073c12901ce1cd401f82b5000a0254218824f22c215ec11f8a5d0026141c16c844d2615039e01f82b5000a025409480e70e2e18f4212824f093615ec53d801305fa055c5e240e7807e4e2cb018013007e0ad41278a0d0a424e14993942d077e141c9778c66812b1494094407785f2004a033c38922c500d621885b2803b2d6472c4013802600d40338095025210c403b83df049204bc073801d062d04be03b8035025b254c01f844e81d300d400994ec80ef019c03b898d0026025409480b7000a10c401a948301cf53b48124077802601dc05bc39d018e0c5a03bc035016e1f1430f80670b2a142c07382b30c12025403b8fdd000a02e68e09482816f019c2ca80350a16039c1598609012a04a403b803f0a563f7405c93bb000a004c2d882b5287a352c7fa80f3016e24bc1f240e7807e025401a852b02523f7405c938a80ef00fc04a80350a5604a47ee80b9271600d4295809502523f7405c801301ce0a8ca76803f00ee019c2ca8095277617140098619062a337466b8c1b18f644648898cad1d1e5542073c0670b2a00d428582b30c120254094803f0a563f7405c93bb0026171415a943d1fea3f042bf409580ce00d404a40b781420c5a04ac03f0eea092483f82b5012a46fc53940958a563f740c6860b2cb61e22036c1bb2cd9019e01a8013016d00d6009803500da007c1fe803501ce019c83f8095007e02243bb93df27d20e2477686fb15b2166c00993ed2c0604a404894f30b862abc0a6806d07be007cb8784311e36521c99840e7802600d403680b3803e101a01ac06720fe025401f93e907123bb437d93df0c121ddc2cd94f3070e04a401a82a3016614fc936845f08f60a22059c609007e4e2cb018432812b019c83f801f0252166c009803f012a001405987bf0c7a431c0fa82a32142039c5098a890b56134412740e78b36019c83f8129016618f486381f5012a007c281875f0f920acc2ad9669178902ce0598067007e1f1472f40b3a7fa019a04ac01300da019c83f803f0252007c2cd80951cbe580c9c587c5123a0e2c0fb853b2a110256033907f007e04a400f942d0d96156c1fe40678d3e019a036c4b304e1019e01f8e5f003e42d4009859b007e4eeca1e943b034e3c3201ac0130966039a009c03f00ce004c169938b238600d4033801305a61aa4aab82cf007e04a4036857b271629641248e9a80db00fcb72938a806b019c00982d30ace15d42b79557007e00d47ee83f4806b00d4094806700260b4c2b7955703c600fc9c5853d2302015e0029397049d00d6033801305a600fc8e1938a803700fc9c5401380da) (ReplayFast.packedGroup 6 0x35c06786148007000c035419b8006066a011c00300450eee00185de876b000c5cf41078006041a1d9c0030cd90ebe00197808757000c2d243a5800638921d1c0030f050e6e00191cc8727000c4b4438f8006153a1c5c0030a410dce00184fe86db000c24d435780063bd21a5c00319ed0d1e0018600868b000c23a4343800625aa1a0c0031e9d0cfe001941a867b000c1c7433b8006346a19bc00328f50c8e001953a863f000c3e6431b80060cf218cc003196d0c5e0018ba88617000c642430780062de2178c00319dd0b560018be285a3000c60042cf80062fea11cc00304710b360018b8e8597000c68242c580062fb2160c00317350ad60018ca2839b000c0e642ad80063432154c00317e90a660018dae852f000c5dd42898006366a138c00319c909ae0018c0284cb000c6da4261800633fa118c34b0c2e0aca09fc0031a121894682411182fa510a018c13f00f500266e780310222002210ec3f301cd08662d68f8484233c7c79f88371c15077627881dd1ade470c2778d6883bb0d7c31382052b4e215c46e85890e22050a05bc0b702d904f6b35952f054104ee22d91bc823f0d3408f4137869a0bbc2c9834523f2347208fc215043a14dc8c481dc81cf3c6c01ecdcf033209347998581027600f41ad80c71e1a0f7c1fb827d1e4a16a408f80e70bca130ca8a84ab1e5d047e09b8f330e22270a01ecf270422266c7038e59049a3ccc01e8f3716360f7c09e403d9336381c72c803d049a3ccc2c080ef095a047c798947d04563e8ca7c82d90772435c78642119cb2093479985810e1655e42cf84ad1e623e8c78689e31dc60ee4a0c413b849a3ccc2c082111e6e086472c803d04c208c408fc13b023e0fe2130d33d0ab2381a09dc24d1e66204c40687ff0faa04ec2ea818309ea3c92118ce590b3e1c2c11883b905c60982118c70b0b3e5064771823104c3278c786423185c652cc1fc4219849a26dc108cf330b021c441088f310e9608641ad83db1e1908663598e59256e3de2108c4a11e5e05fc18c41fd85ce39620ccc0ef1e69049602583d6806f00dc9db405380a60de203fcaab0b6a16f43904015800608446a18d450f66066400a820b083a34fc2fa807f024a15247c088bd03da07f2092c6fb2c0200546a18511068e2ac424783990e7a469c1e7407f813e01bc0c58c371a8634fc37d80150bea58046a48d450332355c09287f903fa07b410c84fd076e02f420196c500fe0ebc25084a903ea05f420042198df6350c3d98015000a0664a8c8d3d078653d420184a91ced04966a187b30332005410588bd11d64a54b218d41024a34f2108d719002b0664696801500de01d48aa809e802b000c69682110362001461b8d571bce09347d7801507da3c6a108cd431a5a13ac6a341fd813e07f464681991a86082c20e8d3f09da1bec696821101c634f41e1878724fa4d9caae85f5048e4dfa108c80329be3442052c0a50cb907f614282b483cf004c0018cc903ce333413582112536331c0fe8cbf0c4a14647d541fd84224a6c66381e703fa2e0410c87ed02ca099210cc2112536331c0f38ccd063607f45c082030462000c6648659258e3062108c23108d2000c0758261043246fc108421984d609840fe8b8122021e5410c8fda84d708c423480030a7e14a4108426183fa2e042778cc683cf07f45c080132386150466381e71e9a0f4c8cc4231998208c494d8243198e098433881fd170258fc132c4e3198509860fe8b81197a13b494d8cc684bf0acc16584508487000c15a4231998203ac11881fd170213bc2748cc7060e330a118c0eb197a13c45c081fda2b207f210cc48f09d2330a108ccbf063633246628cc10816222c46f821124123332108c31b198a332465f8cc10816222c45894012386331a0fec1fd2e3232f20feccc707be0554107972f12e107ce05e821083cf32f466381b1038713ac07541b5846250220d8c3df0af9067e369904c8337283415a418f8fea15220c6c3570fc505e63d48c2a82ef03cc61f414581ae05120b9c1551cc905ae0aa83fa81170824045416381e65b4a0aec0f318a9055e0798504829f03cc8c6414b81e63f22096c0f32ce104a61768012810703cc041403f807e50b2074c2d901d1043683f800481e7470c00240ef807e00148e1917481a7001422c80d281cf0f9c7d2400b806e002a043c155010d02ee16c9486816f46fc002409583f6149a048c6710cde1d5202bc4391399006e3ba800580ae004c00d8129007e00141b581ab294e5e1c2ce859b0205001602b803f2716004c00d8129000a0ad410983710a7e0584abf92072c62033c23882d705e50016094853f0252006c0098057012a001401f809129e6192430481610752296cb8b845f1522525402840918b36006c2ce81290176004a002c12900ae025404882970532004c00d80b7000a166c05dd72902050016002805700260b640948431007e19241248609148a409205bc03f27160e7422c830b016e031c7fa81e106e20574977817905ad025601f93bb0b3a451a048c00500ae0244342824e8123006ca45801302520a840fd81f701e603bc1c985b91e8e116406b839301de03cc0fe83b5097a186a02bc013003604a401f863d0c8a10f4b0482c500ae1e543ce834b0ece058449c8f151062188202bc01302c2015c01f8773002604a431e801b0c8a))) (q (ReplayFast.packedGroup 6 0xc64394820b22de09c429681ad000a453c16684ed158603ea131c07f041604241a683672c12080418c82f104c20ab439481a501c61ea494a85151aea22c489482792499080603f820119e618dc67542018cb208c447482012816340a118c07f0f66082c00288b90fee22442a4928f122a5024892851100b202f41f4840902a65542100c0e30cb201fc3d9820b109a23a4a0596430d0227ec65d86230c3a069439791872072232413c86990b4e06d440285610e1e131c18286f4833b5b64815912082871c2c43f906513d504261a6807f03ce050c075810906f246d40ce920d2e3205d443f419d81d601fc27785cf2d6a4b3a084c14301d60d3403f81e724a22154423885d1172090c100836f01d60d3403f800501e652bcb8c819d09de173c5c58b7f06fa042436586db230e1c0c1288230833b52bc075807f000a13bc2e782cd05ee2e2c2a0940121b244840358152828706740d8834d00fe079c928885b11ca215c46e8243051a098cb94814308590a3603f82ad059a029c276827101f60ea41464263869a01fc0f3925110b6239442b88dd0286098c006414382861accab3871e801b0034165c4ed1725098e1a6807f03ce090c30983790b8246d42fa89530d660b2ca6c943d085a098c1488ab7079d0b2e288922903c63fc402c83a9096d06c6aa997190af90676236857c827f0d6441240a5a18a015401780a4823b1504041407f80fe06c40aa8b8d05f60a8c03f813f05ba079c0ce85f5023a1c7cb87930100a1067616580eb0f5a0bfc64180e10cb605545c68203061e08bc18484e918ca33d447188df11d6522c4209069194e425c37594971006094419488c5056e06741c88cb4861f0b2c07587ad05ba079c17f8c8301c2587461182cb0c4e582468443098b8a01fc3ec42dd82aa2e341bd82fa827f0bfc03f8dcf19ae01d40aa8b8c80ff01bc04480e7073a0c2409f807f0bd22e34b6b82dc827f04fc184c08901d6080643f8bd313d504fe1658005036201bc04480e719ae0fb410083271e7e342409f86272769080612681b19cb2373c0cb818b171901fe1468cd700fe079c0d8830905fe0b2c0f389bd10ae2374684871f0d66050c611407f99ae1f1403e821700fe0802184c2ff0596171466b81b11a12545c611428d8bea0224203411d8e3e0a34044811d08062e340c5931885f70b741ef81e703060b2c17f8c2304860a1417d8ca7137a2164420830901d62d046d284e919da526c4ff430985fe0b2c4de885711ba17d44a983270d66050c68442fb84860b74146838b2e5201bc0c182fb16810b760f382cb05fe080c66b84f101d606c46848c232a2e189c1af85c522721e3c15dc5af121d0a360448dce8343123c83b81f90a11061eb1f89170ad60e0a0bdc54301e6389a0b7c33522320ba20a6c9d70971052e0b68faa8113006c79a806f01ce0f7c945886d102a022472c944b26220e3498e827705b20b747038ee31e1a435c75b40999e0a0b642729378811301bc073809900360f7c044838d262205340e88e068133026403780e700360f7c945886310ca21bc44a87d502960224988801f048e3cfc74b89d309563ce403780e7073a12c479d8a65029a074470695d108ce3a7404f8f2b09d226d20a6ca571c7a02b40a6414b87be006c03780e7251621943ea8247049a3a5cbea8f3e825f039ca9190f71cb104b611083bb054a14540c940f3ac1204b42a080f2825b15040ab812f029641bc907817b025a0e5c838900702dd052e1ef84310a86052c0bd81d10ab25f6a079c17b003e03cc2ac9689080d03ce0bd855907be10c407992b91e3503ce0bd843101e6156407c815707be295c0e883b9204905ee0ab812f01e60f7c0c3817b158603e43698157238603cc259906f03c2076cae88377041e0ee4b99418782ae04bc07983df02f60e74561812d01e64364a028157238641bc9cf95d108221ee40ed820f256e5cca0bdc0f311fa3c6cae892b882af504404190ba825f055c09782432c6e55741238177a38603cc8aa89530201055e09782432c6e470c07986d301f2150492490bb067a091c4558100825f04bc2f681770ab203cc2d0412f8ab2090c338839b078a05dc0ab812f02e243444af816e82ef156407c924915220cf2097c24301ee05dc0fa80af0ab205bc9fb812e82e32a8c121416fa49242ec079855902f50456730800481fb075c70340db8096152a05fc2a50c4e0c6a049c0730c4e03ea039c00d22b2360a038c0bf01ba023a006c09302de2f3c301800d0df61f1408a861e801b314407d828d1a7600342a280052612039c05e80c3073a52ec6b2400d81f60a34105816f179e34ec628910310ba1fdc049860310aa41a40b88d150792325442c8841030e062c038807300de1c2c2a28a6b1cb2184c00684fd251e036c06e8d6f02c2337407e822f061e0c243c886f105762604ae787d30b02233207ec2a11baa05840a69615015a5efc1bc8e00801b05bc5e7828d1a76062c72c820b18a2440c049860310aa061c038807314d6030c05f80fd1aca1f740b28d7d0342003443683a1018d0f268e9924704f24cca0b8c28d01f6522cb94822f2c9632520b7c093051a03ec8aa806f02de103464a85db054634ec61791b482df14448aa80930a8a0014107920d04ae0514330816f02e20f2c5498d64812736242a2869717a6024a1e0c6fb00d7) (q (ReplayFast.packedGroup 6 0x1f4b99805903ce00341748097005e021a03ec05903ce003403f80a500fa307cb8c84df1835025e02c81e7001a025cb04869c812f025c055800d279a212204bc0ab00b2079c006807f2e8a5aacb8c8c290d3a06b404b8519183902ae02c81e700fe00345a780ab2e8a02ca055c00d2e65021e1518c0680b302ac288800d010e5ccc5a7807f000a0164059cc290d3a146460e816509c6307a055d04300fd021e03f9043010e0296075800d00fe212427581752a6e306a043c51106f6003400280590d3a554c7c640598da644ba017c0590cb601fc1059105281a103445888b7273a4454472858100b2196c83490c500aa425c2ff8847005e0034ba287c500fe1ecc4c88c290cbe209c05293fd25860d343c64059820e003603f8109001a021c0f38059030613bc075819f055a0d7c05391b504e20cfc28a816504c1016600682cd00b204240554059810e079c0068239021201fc138805901d6067c2ed82ad034e029a02ccfdf00b1021e006807f010e03ac27584ef069603ec68082cc815714fc8ad408782125b5a02cc7af04161524288915a801b02ac0378087021200340cf80590c5200144f591211f920ea405940ab810e0424006819f01d60164314807f000a27ac9c684ef22423f2417b801f0416273c17b83b70786228c5c3408780b218a40a1800d010e333c08485410155050e0aa8109001a067c07585432e7e050c084800d0a8602aa043c07f021205e4006c05902b201fc04383a302a6003410784df2e5e33ea0a9c1550595021e0ac80592a1e042429f8087015601fc5c9842d09de061c075408780b2543c0ac853f021233cc0a980bd010e07847c681ad02be0d4c216415382b20cc402c950f0a7e042403f8005251e1fcc44580ab224a2e4c216840909de054c1e080ea810f05641988cf30462217402c807f017a0a0492882012042079a02cc109010e14440b780ab033a05645c9808702de144403f8109000a13bc21680eb0df6016437d8165247e123c55881a11e5253d4308405980b20ea40358466833b04240cf80870a2205bc03f8547033a079c12195cf0cb202ac075807f09de4e34b1b8b86833b021c2888109033e03ac03f84ef000a0a8c4c482c705ee2da494689be82df021c2888109000a05bc0cf8785240603ac288887f13d642cc0ba84ab0287403c0a14179833e070a0b7c08702b201cc288807f0212456c165408782b201fc3d9810902f2082c8829205010e05bc0cf8c8900e60a8c0f39127034e176c165416f810e01fc0bc820b0f66441490280eb09d631ec15189a2810f01fc0bc9105117a217c10587b3240a021c88181e702de550a0bcc08702b2001419882230a7a3eaa043c07f02b205e40848331033e03ac27583150212056403f81790662067c075843109de122c17b8175010d065607994ae82f31ecc882951f2226030c7f388b111661e3c32c86570caa44a4450888703da037406f8033088e11241f88585032213ec20a817911090646243887b082905e640a95f482b301fc3d9862702b206441058195033a441488988b3240a221caa180c302f21f7c224419d8e8a042403f85110a3201640d696d70339065603f81910416056431387450212079c1af95171a16589405385c50a2201643c7915b035a0674487809f0d66138c1cc8cde83230564313807f044614640c881e7041a3dc20c8c07f021205640c882f722b65aac075848b09d606540e081a9062906568fa87a71445064603f8159044614643138183040e13bc21385790b3203ac2e286b315e505660ac816f87be10c41d4902482b3189c08480051ec20d7c0f381592dae27aa0acc1090c4e00147b0835f03ce0d6403f81550246144428a8a39219606b46594123800a14fc7d5410982de08e403f81092c120ab41a6836706321ca419682710f520974091838705460c2c0ac82610a2a175c93041598a5a056204ac8f70f3a14b40d69171082e46bcb74809482df04240b781912c120cc20c8c16f00fe1ecc12e812302120e1c1a680052c120d9c65d82a31912196c0708a21234a48145198d03017a152467481ad0a22105c16e81da82df01fc1a6816f1a161464288825d0c4e35d40918109070e0654151815504ae02f41958c7d1902105c21c80cf2dd206420cac10906ce01fc1a6816f1a161464288825d0c4e35d40918387032a098c88c8c7d1902056647b8417035a05643ce85092dd246bc8a68095812a0d942404263995e32cc5bf88f7082e06b43ce96e9235e13b422b8cac832b0a8c084416f84ba01fc1a686271aea048c084819506ce05bc19a82b10e5219c407b916f1faa088a12ec10900fe082c11c960906ce0cc40b782a30561048e0848389069a01fc091823904ba1ecc32c960906ce0cc419a940b0e52237c47088c511ba294c35986e50e1a1c74075412384c60424b04836704f2048c6798cb122320a8c63f412380fe09e43d981ad02120d9cb04820b07120d3432c80e314660a3405e82f119d232bc685940b0e5214444728793033a1b9409142f181c601fc3d981ad021258241c48387000a14b48a781db05ba10242b88c6d0b8a189c03f8b93085a13bc48e80ea85bb14242548464851b09e408483672c1201fc1058553197646941518c8884f304241b3807f06320bc413c80bd251e1fcc83495ab05460c2a13cc34d00fe0424b0482ad06ce) (ReplayFast.packedGroup 6 0x172406f807b0bde211c3f282bf117d01de014843102da18a479a405980761eb401486290002016403b91c300fa2eb403f82a316f901fe962882f239101f604b807780b200945ff87bf00ee492407c815c80ef01640128bff0a5e00a400082a301aa46e400640598052009402c88d100ee0a8c5bb4077800244644808ba711be473c50740598052009402c8bf30f960a8c5ba911910862e9202cc4310e8a05b401d80290c52000406180250a2e0a8c02c8077029603f47b04077869a230a02cc7270f5a18a45bb865b223242549098ba706c21bac0068233173100ee0148025000200ec1a6807700fa01640438bb917fe1ed4b10857d06ee0dbc369885500fe06549c78ba7108e2fcc9058b98810f009403e929b00b101f6012807d22b22ff203ed29b00020094014803b00ee0d34314848d177244e4a8b878f0b8a0aea03bc2a306ea0d9c83f8bff09f22dda01dc029004a00ec15196d700b21d14221809717f900ee0148629086200ec00680770e8a0d840b68f6080ef009403b403b804a00ec03bc059033e4a6c5ff4059980a470c5fe403b805218a4012800100762ff45de820906be49cc0628bf6807710c43a2816d005218a47b08029004a0d7c94d8bb8805300948ac8b60804b00a40008025018600ec1518b67050e2d5201dc001004a030c2a28005041600ec5aa90430a2611145af911f032a27d41c98b5680770a8c014c001004a030c4a8820b0f662d3432d85d916ce090c1ba852f16be144c3f0818f16a5009601285450c52001479a40258002082c218802516ce497431280cb154e22d44598b4d1136221c2248447081200a41ef803b08d21e1c1db83c316ba30942cc85d903de037406f858f0f22195c32a84cb208e00cc0c8403b8002082c0128b67019622dc47286250f66590c5ad40298862009492e8b670c4a000410580cb1166221c2238409089222c44458aa7169a15140028b571c0e3fd4145883916b64154a0483eb0cf10096012857d16ae13ac5b240258f6600040ca80f316be144ca069129169a038c7fa8b5a800300941518087004a1f1403e8001032a0b94152831b046a210c03b402580fa00040ca82e5017e0a94012800d06c245641108005063606dc8488a7f10ba0a9c45c8a5100b2027a000c08700fa0c6c8ac82210f660094006819300020a94369819f0f7205741a68375057206dc9c7838511aa086a000c745000202fc17240018002064c05286b3010e01f43939159044214540148c3304361f1418d87b3043e1bcc01d80a70a7e0ea42f940a78e4e45641108515005202943598087004a0034619821b0f8a0c6c04f818d10860ae201dc653242500a68ac8221004a00340db848d06ba45b2000c08700fa00940068193014a1ae435a91590442145438583df000a0ce418d84c109e6227444f87d1117e21a4053802908d22ec41e180ff015625ec499800100760ef47178f9503a639da055c6b3015612842528ef705c239ca055ce8909523e0a053c3df086214fc1d4839f1f0500a615391590442064c18d87b30052027a052d159044214540529159024502968ac82210a2a1c9c95781e506361ecc3a9890d10a642c424192ad08122414043807d013e354c1538bb1043e1314462865b1fea08d2043c07d0636456411087b3004a00340f880a5054a1adc055809f0c4a146404381930e4e354c8ff8b43054e07944868853255a42c4204840509060f0ca7a84d70f3e15a2043d1590442029415280ab013e146418d8625014e009400681f10d6e01f41ef8005092a14a47da86e3075a3e0c98880871ca502ae8ac840522b2088429f80a70426029415280050156064c28a82e5017e3cea055c53f035a123c40e8352814f009400681f1014a0a9435b9159044206dc1ca84e1272a217410f8193117206b4294805923b6027c0fa91af06a502968ac840522b207c4b04848d036e4d3c42a8847004a00342a0808305720d3c896819320720adc80583c680fb029403e9609054901f603e915904fe088405380a511c2237405581e522b209fc18d8221000a151c26f821f0166027c3128fab0a52064c7b7834d2dad02ce9a986fb11be211c474885304260094006853f02ca064c8588483200a136410d81f902fa52a48d782b90056033c81040aba2b209fc110831b09d6137c0f8821f00fa23a445c92952082064c0b2809e80fb029418d82e5120201f2052c1b70156029415240ab84fe4564110857d014f13ac0f840a5a2b209fc1108025001a0d7427580a7236a07c426f809f0a2a087c0b28192812f0d9c46140258636025c01281b705ca029415280bf06be02ac39287270e52064c15c88f706d60a9c53f81612d8e0882055c025036e0b9405282a506be02fc1218097063602ac110848d14fe39f415385152296064a055d1bf012d029604b86df02c500961b882a31186025c8dc821302c214fc2648025035a04b204bd15905ca027c110809706ee0dc415280f5036d025e00280972c0e0a9204bc1610636027c11087b305ca18a407a81b7042659140f884eb04fe025c1ac82b9046606ac8658927043614a41cb828b0dd6064c82787272426196432d82a7046a1e1c07b83c3030249c204bc221063603d40db8519000a18a47b4852903264254043c65b00fb0a8c11a4059863608842469040801b4564006402fa16a007c295400d801a)))) (q (q (ReplayFast.packedGroup 6 0x744ae89513226609a424c96d0815700342f4844b011e4ebc54240a7801a03bc1258155011e4b84542408f83fa3d0a03fc0a7011e144407780831a4e00ec11b80fb00fe14bc1518d7b1442324a03fc0a7011e144407780831a4e00ec03f80fb1b021ecc11b8d392ca621548aa8847178a44b46bd94f7230d01fe053823701f603bc037807f0c52358cb048d3901ce4c241ce80bd297501fe053808f0a22360403780fb0f6608dc077801b0106349c03f803b19260a8c69c81c926123a5c07380c301822c32053c0930331027e00d824e811f360411b820b01f61ecc882920519260a8c8218d3880f756c403e401b8036470c05b807b00360a4404740878ac615b42db85bb0b7e17f4920401b8036021c148824306ce0a7200dc01b000a38f2043c00500f7006cae8406384ee244200dc06300f6007c123801b0522066c03892da80f7001409d863e8037018c00f80872b8a006c12381d11cb225cc3f58ef88037006c03893e700f6006a01fc2f31c9e003200dc2430522018c0438247014e007c00291c30c7e3c3422d801b0e6200fc08f81371a95021e0698087013e029e121829114ad027e04380d300e20a8c597408781a6021c09294f8810f06fc0438063003e027c21880a700e20e241c3907f1f7a02ac123819701665c3c0f4900b22b902ce25682452a4e15b42b787630e8502ae15180a781a6090c14894f8810f12cc031c06300d6017c12182911a45018e123824900c6090c1b68373052207440eb9443014a04ac043402b81ae033c0154087897e03bc0cb839d009600ac067807d216e09dc7a18e5922e6087458d4063813e0a8c0538063010e11dc02f80a506e2075c4c384b8810f017c052808703ae04cc25c40a780be02941c3838900e20a8c0df81ff062218b4b1740a585f23c14006409f81de24eca7c40978716072ca07408fa0fe090a043c38906e200342488f0480fb009404f405f82aa0584b0481d12dae230c086807105464b6c02f807b821a295a02fd2db03a201ec02f808901a101eeb06945e80bf003468f84b300a243d402f80d080ef4adc006407186ce00a615181ab10861e541a493d70f2e05a4b6b802900e202b41198f8f0592003498f8139013101c60d588430f2a0d2415193d70aea15942b681692dae00a4109966d00e201240a488ff119e0f5c066810280e306ac4218795069202b4865806b095a128c02880b5203501ae4cf82fd0019016607c92488053470c00283690e6e150440d4023804a027c29f8003000200a402c80bd054601ac105802316b62dc419591a50c4e2e8c0418be6804701ac1518025013e14fc1558059017a0014001800101c61964913928f036a0c943f983e7111611bc204845d073a0ea40638b570126008c038406b8546009404f853f055600a4002800316c22ddc5f0806b08ba0e741d480c721962e9cb04911917fd01ae0018b770cb62d840008409224a582444597cf17fd00a602c82a300510166012809f0556001429f8213158640849088467073a031ca778371001a4adc93c83b88053009404f82ab000a084c0018001017a033c04a802916c22d345af940d0a2a2d9cba2817b155100a61098025013e033c04a82ab000a14fc001802900f611749e9806b03560d9c86589ef0aee5b5c02c91b701fe134a035c0bd000201ac105960900ed01ee05e8025013e0aac002853f000600041ce83a9018e432c011806b041601c403bcb7d234a2eb2038c37514ad01ae002800116ee2fcc5ff8ba700762882014c213004a027c0678095017a0aac002853f0006189c014807716ee2fcc038806b08ba5b5c1d483a517fa40545e4407780020cac28a8b7480e3009404f841904260254155800500062ddc5f9854d00d700041a6836714422e9a02cc2ab000a49ac29f8213240e115c3cc93fc8053000c3138025013e0aac0914003804a027c083915900520aa429f8001059e082c02c826b0f52145494a88b1116622f442388dd10be276c14b806b1eba09ac1b08003221a0032035c727069a0d9c1b88757062e003435986b7034a04fc68782d1056e0b0437e825512550166012809f020e456401482a90a7e00140418317007601641ba824306ee069439782cf052e494442a8847065e0adc006920b05825c6cb75833680b345640028025013e14fc167819f24060b4427082c500b20ea4079806b2ea1016616884eb01f500ee1a683552c0a0032014c029004a456404f81ad059e00149358ac306a603ec26f82c4805345641678029052e1edc1218025013e000405e914b05aa038c0474029a2b2009404f8029059e06b493680d706a60b1419b84df0f8a11ac07d4029804a027c2929159000a18bc0834025804a00ec1358029059e001402c8513055227d48968195068d0166012803b04d600a416790432c120a5a01dc001004a00a4167820b020e030c06585190c56309445980e101c6221c1838a6905a900a683f8215004a4a6c1688107238609ac31580010186090c1d98297297a0d7c939885910ba215c15488410fee20ac0d6922f05060b54128867101ee5574932851d03fe08bc19d957705810096012802900760164038811d22b218a4000848d17722ffca8b835f22721e3c388890e80e300a402c803b0f5a18a400080c3004a01dc8e1897f091a2ee45d38071261226f4ae7911f011e0d4401988550b9a) (q (ReplayFast.packedGroup 6 0x3c0778a4304fa35c200bc0ef1c7a003c1268d230526007c03580170e160d5c024813900ae0f5c72188cf019a5552017c29500360ccc9d8826e802b0a8c0cc8093238603ec314800f0e16005405e8281005e43cc6088bea805f02f4077853d08c6055c0e74015802a024c8e180fb0c52003c38580550a7a00ba02ac0fb04ea356c5f5930900de4192017c0150126470c00780fb0f5a03bc00d80551c0e00bc22e839d018e016404589bd23564c246b481dd00de13845e180db1ace05d451494fb2a72384202cc04b001e1c2c00d826709de140400094d107623844514816a805f024c8e180551c0e0054007870b01f61eb404180d7005e099c13982bd041a440c32c89df10aa14043878059291e09ea02cc1ad06a500be04991c3001e03ec3d6808b137a46ac42e8d690fee00ba02ac09300360152017c62909de28d49848e0701be15642998f1a802b024c8e180fb0c52006c00a802f00ab55740ab8ff4805f0a3c04591c31a6a003c07d87ad0e1634bc07186591cc6355429e8175005e1c3c02a81b5020a44a41db87f30606222c4628d3309ee459202ac0bd04ad00be8e18d35051e03ec207806f22a9003e0178059001e01540d88055001e2764a814055801e01cc36c80590036015412785912bda01cc2258881001a17a41dc407380e60156017824300b2003c02a801f049a17847ee807502e257b409e81d129064adc066800c80eb093400f805901de01d403b82eb203e021406695b1152e01f2042c43b00a901de00f805508560fbc02c835b014901d600694ed005e0164007857d275500be03a805f2bda01dc00787c500aa006c042801f005e1c8412794b70df61dea042c00f010a1f14077871b0dee1be403b85a121a20154a4f8af3272652da042c24d001e1f1430f8fdd00ee015415193d3017101de03a805f00b20e1c00787c50cc24b5c37e86fb054657b41b3911680eb01641c3800f0f8a01d403b80a5066602c48678c332c5d01de03b803a80eb01dc03a800f003601443e280a52bda01c438f8fdd18660334b32407780b20e1c00780750cc203bc2fb859100ba016c1518a5f2ba101d603b8075003e003c3e280852e3e1c82042c01f296e015203bc03b00eb003cb22807680e71c7c007405980fe01642c9806b003e01fc02c8593001e00fc021801b0e3e5c443528073048628a40b98bb708964fec16940738f8a5aac038970f08965bb202cc01b049e01fc00780550036007cb6b806b002e3f741218049024e26ec49e80a70142520a02bc293014d00ee00d8050802f0bd47e0800c801f005c0079154802f01cc02a808d0076005c02b807503460d7c0ef4057977a0d7c602401781de005c02a808d075600ec02b8f608077016402a808d075601cc00d803b067a021201dc0ef21a6150403a803b05bd016600b8059029d029e0e2901100d2384a04ac1610019023600780171bae03bc13e8de6802f003c6e78073048601541a680170756462c042c0850346000415782050cb244e402b84ed23860a7a042c075177a465c5f2407981de45cc1f9897280af189c1da807503bd005e007801b049e198c0078f0900a9003e02b824d00e6090c02a80ef001e0554042808d041e01e400b82572ba2025414994c3095a15cc2b386c301490256042824301de006cae8833d296e0a4c0a89386802f083c046808502aa060c12180ef0036075c19e80172b8a52dcb929449270e02ec2b68175280e12243fe92f6802f055400b81450176446c0a6800c80f30154007820f00e6055402b836f06d6003403c83b9256e07a4006824d0486006ca5b83b9256e5c949fa90d72b2243d4aae8345027901e602b836b001a0dbc02a800f00e60554126824304ae01e404c8095289243d495b409980de02061ce80e680f352dc25692b6801f093402a8079008e52dc02b805500e601e40078045008e02041b5800d06de16441bf844b048603bc04a9449283e43d404c810e812b0dac006836f01de006caae8333150a52ec1d740818b220dfc12680ef003652dcae8826f0ada0cf41ec407980ae1644126806f00aa026c03080ef01ce448c1ce94b480af01cc121801b00fe164c021806b007e015c41c828b00c2017403c831d26e2553203cc44b01f21a94aab82d70356524429c831f0dc201e202bc073048603bc8ad8a5704a60a4c02b407f81de38f2039c2a300aa41fc03f9609010202ac03f9609014e084c0aa80b300e6322c6528ca106b21ca4313820b244e342c0768d751932144464b8c9f04ae033c04a407381c202dc3d9832b00e60eba05bcdb3223234aa053c22d03be029c88c815505be02ce03889268103582402a907f00fe0204055c0ab194213b45bd40ab80aa029c0118075040644442768db2814f0a7c2768000810302f476c8371001a05544938cd5017501fe14c81cd056a082c070960904ca0d0404084ed0512000c0f98073a25214440a2825680ab456403f857d014e090c142809301de006c055801f049a01cc04780a500d600341b58dcf1d2e39647a1805502fe271479c880b035e4bba039c01f0afa029c039809301de058400680c90c6a03bc0e893ab2ba102ae03f80a70036093c9fd857d012603bc006961501562a14789955327561644ae840ab81de164c0aa85e91c79029e3e288432c8a0034b6b82a3042615f404980ef0036029c0558051011e) (ReplayFast.packedGroup 6 0x30b4554402d80d600dc035801f006900ae0b082d90002005c035801f006e01445ea881110a2090c1bd88c327fa5b5c3cb8197005a0d8c022802b2602100c4f0402b80020b0c120802b0081011600b8197020e001403e8ec51b9a1894a3a93108083005c0278f588047008c3e4403babee4c4401cd2a51e1500de00b803a806b005c0068dcf1cb20b8c7858f5f07e25632016d5bf1476003e0108b56800300b4124800f00020bac00680e9024e00d41c383890546036402f803710e2078c4cc857506ae0d0c010818320fe040201bc0170002017c175800d291640ec83f80e9020100d6016801f00020bac01a81e3260500d6000802d003e01041248035007200da020c2eb12864c0a01cc5ed0bc6522c0008127002e06ec0e881d5038e05dc0af89972922097a01bc55f005900d601682492916003c00082eb002e0d5c9de83330abe015485794530f3e4992016c017080e000401693b906ce00040168017049e0e2c7f8402dabee005c127801b001e4c4400b824f00363c8c78f8711189d003e00082eb005a003c0f1801f2605003e38585f5001e092402484db2df648d2016c001002e093c38f8ff12e1e0e2a000c00105da007c01a802f00e200b201ac03507120e1c00b804f0002007c0cb82ed0d4a51ac094805105460364a98970f06220c4c4f181ff007204cc20380368073019c21f8322806f135401c40358002007c00b8407000204a400895d1002e200400f95c50452204c3f780352b824c4472c91a31d663c8401b8e02806b000409480112ba2005c400801f2b8a08a4409886b069a1444ae08535002e065c01a928b1b9900d65d791b5179100be00b805105da0dcc04b4001800200bc01a8045001a435c0208e5926220b9c7bd4045806a41ec00b880105b208ac409886b25163c6a000c017000200346de83ef008100061b880172bee0f7c0cb95b1000101060fe8f22805f00bc16c80131cb2023c173805d02cd00be0178035800a598408c402f9e3600bc1f7931c805f005c82585ac802f022400b402da4f2244c05a8396802f01bc040802d0b26005c006801d049a00b42c98017002600342c885cb015e02b401a8041005e4f8c0318a848083005c009802d0b2609342e580af015a00d42c8800d00824f8c1dc4041805a172c05685910b265f14126824700de090c9a580e7296e4c4201ac017001a01bc0478e5901ce0b9c7a08f2d1ef6042a016c035002e01040aa8045005a00341bf809b0bd2016c03081bd008e10ba02ac02f27a1011e8f294fb085212ac2e34041806a005c0aa8247049a015a01ac06f0102005c009800d006a38f472c82e32216010201ac06500b2093400b8013001a011cbe28d91006a085c1c493e3112e2a1402a80032ba204d40728ce1090a4884af9809280ab011c01a97c51b22085c44b805920fe25e201ac01700260934ae28deb00de00bc114881310d6039c01a8040808f005c0098059049a57146f5806f06fe019402382a300d25744114881310d6039c02a804080d30e1c1c480d904da09a433990c9263d011e017804680cb005c009800d00de023c72c80e705ce01761c68e0e80b31c2c007804680af01142f4837f001a1c7c5db8ff11f7d011e00b80132be201060378056802f005c0ad806f01020104126801705b2147c03094b7263a031a00bc089002d010616c8140802f456400b4035aac60fb40974017849a00d400b804722364fecabc800f05fa0d3402080650c6101061bb9462802f0b6401a8f1b26b6204c4358005049a01bc020968920360a2c1bf80a90aba5b5400b812e8083010476c807f12962aa2020c2d9049a00141b8802f0486091c1428f1b0b5a3c6c02095c52ac60c046e5934103d500d604c82d90069015e3ed80e680ab220cab1402384860086b8c8022802b007c1ce80150042025200ac015049a45541d4807a802b0054002860f049a007c052806b032e015c02c8b5700aa000c00795d10e164beca5640598c1e048202bc24d0c1e56c4126801f0c1e01ac0528197073a0084006837100030d34017855f000205c480f8ff4802b093430781972b620052000c10716aa00048cb8b5a80ab0e74066800d00430084a8a40498bea09241269709118e01a496a40438c7208a2017c0030485006600c806a80430d6c95b4019ac1600fa00bd387296d00568df807c8007000c00b801501de006c127806f03b2039a008c7050619000e00b80ef2ba2000c0b080108007000c007870b06ae4bec0088019003e093400a800d1b920fbc1ad401985d600ba008c003001e1c2c97d801f06ae093400b801500360294199901f04de004400c802105ae522c36e80ef152e5e4200bc003001e1c2c00b92fb003e010c0e8940706660292021c017003e000c02180cd028e0032021c0171546093400a801b00860a840fd81f71f3e520a021c0171546093400180150536520c9bd81111be1005e00180150036005c02185cb012228a2021c0152b82005e00a855901323fd403c8a9f0096000c14980ad149a510a001c00f0e16012402a807f0086015c04d806100ba0a2c2188003094e135c8df915c8007003c00b805500fe010c02b809b051610c40308593002a03bc08983e304fa0b8c00185cd0431015e02a807f008603bc02b400380aa005407780430006015e0a282528007003c278800280ab005c04f4049802e))) (q (ReplayFast.packedGroup 5 0x90c1428a0d03a236e400593690962202c409882110d6468cae08e99003222bc6e740199d6650e479040118002005c1ef97bd1bb1002e000801704b203242cb88372bb100267af82db1dd1001e00680010ced001600094ec800700041dc800c800300140038003001a017c00e8003000e0014038891300be0a8c0008015002e0e1c1c4907f049e54c40cb801b2e1e4014a2f40058002000c00284b3001a00740008005000e00540174007800e000c00084b30012003400a839d002e002c9f18037007a3964ad682e32f12003a005c0090546001c35280030002005400b81e9070e0e24a35824f2e1e2cea003c0090006000400a80170546002c461806b049e006c38f8007095e517c1098f2929f6575a005c0090546000c0068001002a005c1c38389049e54c495b8241062201342578a0107c24084078838e8013000c00280010026005c2598db7001a00541ce8011007a39640dc8e3d2b5a0b8c2c68e012f1208a4409800b095a0022008c0010006001425986a50e0a0084ad684a703d2496400880188043005c6e74019822a574400b819700a60094811400580020014035804d0006003400a8017049e090c506823b047a347c2e381b30d5900160008003001a045495b804d002a12bc1ce8017049e006c121838b06da0a14506887123f628043498321007a027401980431016204441088f304b63afc75c8ebd1d761c449e340038002000c00280210486005400b824f22aa283411f823b02c2012c1b683a70ab2034c00a82fd003231d4352859f072e08541598e3707520342010c02902c24ff410982fd0f2e5bd463a86a503f63e3c361401985fa00642cf83810691001e0c1802304850016001800102c227b40f040038002005400b824f00360bb4175834d073a0adc38f8197007a39640c58b6500060e1c010907f17dd000e00d8107045e0e2c5aa8b510c1a4e62000c035000a000c01680ef0036001c00f80010bc617b471e806b03a612d460b9529122500d6016800d000e007c0008017007220cc6e7402d800e000400f959c80575374a2f4007800a000400b824f003608ec003800d006a3fc401d400785b2001c17795f7002e093c00d922b1f0e089c40888f31b9e3c8c78f8711022d001e0028017049e08fc5068285000201ac35295f7032e005c127801b000e2a445ab400785b248ac5ea880b10423acc00388a5077e3c62003d5c505b248ac5ea88130ffe202c410801710023acc6e78e591e4222eca1b81850312046c00380a3100a40a2002c02b0002005c12193fd2dae084cb048795005a055402f800500a24ee47f8931f0622490c93840059186001400680391c7a) (q (ReplayFast.packedGroup 3 0x2941ce80170066000c16c80510036089440987e90ffe56c410e803080070034002801d0026000c02f82a3002e001c005801f00a200441084005801a0004002803f1f8200842598018800b005c2e2824f0036000c151800d070e0014009800900be002cbb4808700da40ecb87802a800b006c006800909660012004c0170042065c1f995ad001d000e00680010006008c7e0801f0011008e0068003003a004c003801703a2002c00f8de5042100760008f05003e396a001c007001a000c0108019802e1714127801b00320b6c5564019802e1714127801b000220cc76f4003802e1714127801b0b0e001c00680030026) (ReplayFast.packedGroup 2 0x5c6e7800500060b6498e80011e3500167778001800a000c00080272fa5001672c8005002e56b4019800305b2000405280510036089440987e90ffe001c0188017003e5702003c01700a2005400d80011cde3c02002c0170b8a000c16c80052b8204c2002ce590002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39217 : (runProg 6 (evenMask 217) (s39217,get4 s39217 0) p39217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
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
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h40 h78 h82 h84 h86 h88 h92 h104 h106 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u95 := (R (R (R (R Z6466 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have u111 := (R (R (R (R Z6468 u28 28) u40 40) u92 92) u104 104)
  have u18 := (R (R (R (R (R Z7231 u28 28) u40 40) u82 82) u92 92) u104 104)
  have u44 := (R (R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104) u108 108)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s39217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,Z4426,Z758,Z758⟩,⟨(R Z1867 u104 104),Z5054,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2718 49),(R (R Z6971 u28 28) u92 92),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3666,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1096,Z4614,Z1096,Z1096⟩,⟨(R Z2029 u111 111),Z5426,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7154 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z3866,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1355,Z4817,Z1355,Z1355⟩,⟨Z2327,Z5579,Z2327,Z2327⟩,⟨(R u127 Z3057 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z562,Z4108,Z562,Z562⟩,⟨(R (R Z1629 u28 28) u31 31),Z4968,(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,⟨(R u49 Z2542 49),Z5784,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3226,Z7757,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4494,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z5335 u86 86),Z1911,Z1911⟩,⟨Z2765,Z6993,Z2765,Z2765⟩⟩,⟨⟨(R u1 Z201 1),Z3733,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1181 u95 95),Z4682,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2167 106),Z5504,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2943 113),(R (R Z7370 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3955,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,Z4860,Z1447,Z1447⟩,⟨Z2377,Z5663,Z2377,Z2377⟩,⟨(R (R Z3122 u92 92) u108 108),(R (R Z7650 u28 28) u92 92),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4278 u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1734 u42 42),Z4993,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2593 u82 82),Z5855,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),Z7813,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3575,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u84 Z951 84),Z4536,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1942,(R Z5371 u86 86),Z1942,Z1942⟩,⟨Z2791,Z7025,Z2791,Z2791⟩⟩,⟨⟨Z259,Z3767,Z259,Z259⟩,⟨Z1262,Z4720,Z1262,Z1262⟩,⟨Z2189,Z5534,Z2189,Z2189⟩,⟨(R Z2990 u42 42),(R (R Z7437 u40 40) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4028,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1491,Z4896,Z1491,Z1491⟩,⟨(R u106 (R u78 Z2393 78) 106),Z5720,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R u127 Z3166 127),(R (R Z7686 u28 28) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u78 Z706 78),Z4328,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1789,Z5012,Z1789,Z1789⟩,⟨(R u113 Z2636 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,Z4576,Z1063,Z1063⟩,⟨(R Z1973 u104 104),(R Z5404 u86 86),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2826 63),Z7119,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3827,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1298,Z4747,Z1298,Z1298⟩,⟨(R u44 Z2248 44),Z5554,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u106 Z3011 106),(R (R Z7569 u28 28) u92 92),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4076,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1518,(R Z4948 u86 86),Z1518,Z1518⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5758,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3209,(R (R Z7716 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z722 78),Z4378,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u44 Z1820 44),Z5032,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u84 Z2682 84),(R (R Z6863 u40 40) u104 104),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4448,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,(R Z5316 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2732 113),(R (R Z6978 u28 28) u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3677,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1150 u24 24) u31 31),Z4626,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2104 u42 42),Z5430,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u88 Z2892 88),Z7168,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3875,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1362 u28 28) u31 31),Z4822,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R Z2343 u111 111),Z5583,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3068,Z7628,Z3068,Z3068⟩⟩,⟨⟨Z576,Z4118,Z576,Z576⟩,⟨(R u88 Z1647 88),Z4973,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2546 49),Z5788,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3232 63),(R (R Z7769 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4506,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z1919,(R Z5339 u86 86),Z1919,Z1919⟩,⟨Z2769,Z6999,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z221 65),Z3745,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1216 88),Z4692,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2171 106),Z5519,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2953 113),(R (R Z7382 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3975,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,Z4865,Z1464,Z1464⟩,⟨(R u106 (R u78 Z2381 78) 106),Z5671,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u63 Z3128 63),(R (R Z7663 u28 28) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4292 u86 86),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u106 Z1749 106),Z4999,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2597 49),Z5860,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3267 63),(R (R Z7827 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4542,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1950 u40 40),(R Z5376 u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2801 u86 86),(R (R Z7075 u40 40) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z273 u14 14),Z3774,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1273,Z4732,Z1273,Z1273⟩,⟨(R u44 Z2198 44),Z5539,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2995,Z7447,Z2995,Z2995⟩⟩,⟨⟨(R u106 Z489 106),Z4038,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1497 u95 95),Z4901,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2478 u40 40) u47 47),Z5724,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨Z3186,(R (R Z7690 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u78 Z710 78),Z4338,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1799,Z5017,Z1799,Z1799⟩,⟨Z2658,(R (R Z6811 u40 40) u104 104),Z2658,Z2658⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),Z4586,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,(R Z5410 u86 86),Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z7128,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3831,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1311 u28 28),(R Z4784 u86 86),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u44 Z2252 44),Z5558,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3024 63),(R (R Z7575 u28 28) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4084,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1530,Z4952,Z1530,Z1530⟩,⟨(R u113 Z2528 113),Z5764,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3213,Z7728,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z728 15),Z4400,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u44 Z1827 44),Z5042,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2687,(R (R Z6868 u40 40) u104 104),Z2687,Z2687⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 (R u78 Z786 78) 79),Z4466,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1893,(R Z5324 u86 86),Z1893,Z1893⟩,⟨(R u113 Z2743 113),Z6982,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3686,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 Z1156 88),Z4636,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2112 106),Z5470,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2906 u104 104),(R (R Z7325 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3880,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1381,Z4839,Z1381,Z1381⟩,⟨Z2348,Z5599,Z2348,Z2348⟩,⟨(R u44 Z3085 44),(R (R Z7640 u28 28) u92 92),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4259 u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4977,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5803,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3241 63),(R (R Z7780 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3538,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z4516,Z934,Z934⟩,⟨Z1924,(R Z5360 u86 86),Z1924,Z1924⟩,⟨Z2776,(R (R Z7009 u40 40) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4702,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u106 Z2181 106),Z5524,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2961,(R (R Z7423 u28 28) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),Z3998,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1471 u31 31),Z4871,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u106 Z2385 106),Z5711,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3151 127),(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4302 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z1755 106),Z5003,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2621 113),Z5870,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3271 63),(R (R Z7831 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z88,Z3602,Z88,Z88⟩,⟨Z1023,Z4550,Z1023,Z1023⟩,⟨Z1958,(R Z5381 u86 86),Z1958,Z1958⟩,⟨(R Z2805 u86 86),Z7101,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u78 Z284 78),Z3800,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1283,Z4738,Z1283,Z1283⟩,⟨Z2231,Z5543,Z2231,Z2231⟩,⟨Z3002,(R (R Z7470 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u78 Z496 78),(R Z4059 u86 86),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1502,(R Z4939 u86 86),Z1502,Z1502⟩,⟨(R (R Z2504 u104 104) u111 111),Z5746,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3197,(R (R Z7698 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z714 78),Z4354,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1810,Z5021,Z1810,Z1810⟩,⟨(R Z2669 u20 20),(R (R Z6825 u28 28) u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3318⟩⟩,⟨⟨⟨Z146,Z3644,Z146,Z146⟩,⟨Z1075,Z4598,Z1075,Z1075⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5414 u86 86),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u127 Z2852 127),Z7134,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3845,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1333,(R Z4795 u86 86),Z1333,Z1333⟩,⟨(R u44 Z2262 44),Z5564,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u63 Z3036 63),(R (R Z7581 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4090,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u78 Z1538 78),Z4958,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u113 Z2532 113),Z5775,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3217,(R (R Z7741 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4410,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1834,Z5046,Z1834,Z1834⟩,⟨(R u84 Z2691 84),Z6935,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z791 79),Z4478,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1900,(R Z5329 u86 86),Z1900,Z1900⟩,⟨Z2753,Z6986,Z2753,Z2753⟩⟩,⟨⟨(R u84 Z187 84),Z3704,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 Z1162 88),Z4646,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2119 106),Z5486,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u49 Z2927 49),(R (R Z7346 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z406,Z3885,Z406,Z406⟩,⟨(R (R Z1389 u92 92) u95 95),Z4854,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2362,Z5621,Z2362,Z2362⟩,⟨(R Z3118 u108 108),(R (R Z7644 u28 28) u92 92),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4270 u86 86),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4987,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),Z5812,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3250 127),(R (R Z7800 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3563,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z941 u17 17) u20 20),Z4524,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1932,(R Z5365 u86 86),Z1932,Z1932⟩,⟨Z2781,(R (R Z7018 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z239 65),Z3762,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,Z4712,Z1236,Z1236⟩,⟨(R (R u106 Z2185 106) u108 108),Z5530,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z2983,(R (R Z7430 u28 28) u92 92),Z2983,Z2983⟩⟩,⟨⟨(R Z480 u14 14),Z4010,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1481,Z4881,Z1481,Z1481⟩,⟨(R u78 Z2389 78),Z5715,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u127 Z3162 127),(R (R Z7676 u28 28) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u78 Z702 78),Z4314,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1770,Z5008,Z1770,Z1770⟩,⟨(R u113 Z2632 113),Z6721,(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1038,Z4558,Z1038,Z1038⟩,⟨Z1969,(R Z5388 u86 86),Z1969,Z1969⟩,⟨(R u63 Z2814 63),(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z296 u86 86),Z3816,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1288,Z4742,Z1288,Z1288⟩,⟨(R (R Z2238 u108 108) u111 111),Z5548,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u106 Z3007 106),Z7477,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z500 106),Z4068,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1509,(R Z4943 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2511 49),Z5753,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3201,Z7708,Z3201,Z3201⟩⟩,⟨⟨(R u78 Z718 78),Z4364,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1814,Z5026,Z1814,Z1814⟩,⟨(R Z2673 u20 20),Z6839,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3325⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3651,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1086,Z4606,Z1086,Z1086⟩,⟨(R (R Z2024 u104 104) u111 111),Z5420,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2880 u40 40),(R (R Z7145 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z349,Z3855,Z349,Z349⟩,⟨(R (R Z1338 u82 82) u92 92),Z4811,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2304,Z5575,Z2304,Z2304⟩,⟨(R u127 Z3049 127),Z7604,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4102,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1548 u86 86),Z4963,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2536 113),Z5780,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3222,(R (R Z7750 u40 40) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z747 79),Z4418,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1854,Z5050,Z1854,Z1854⟩,⟨Z2700,Z6940,Z2700,Z2700⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4436,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1868 u108 108),Z5055,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2719 49),(R (R Z6972 u28 28) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z174,Z3668,Z174,Z174⟩,⟨(R Z1100 u24 24),Z4616,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2083,Z5427,Z2083,Z2083⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7155 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3868,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,Z4818,Z1356,Z1356⟩,⟨Z2329,Z5580,Z2329,Z2329⟩,⟨(R u127 Z3061 127),(R (R Z7616 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z565,Z4110,Z565,Z565⟩,⟨(R (R Z1630 u24 24) u31 31),Z4969,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u49 Z2543 49),Z5785,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3227,Z7764,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3519,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4498,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R Z5336 u86 86),Z1912,Z1912⟩,⟨Z2766,(R (R Z6994 u40 40) u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u1 Z206 1),Z3735,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4684,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u106 Z2168 106),Z5506,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2946 113),(R (R Z7377 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3959,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,Z4862,Z1452,Z1452⟩,⟨(R u78 Z2378 78),Z5668,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z7651 u28 28) u92 92),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4280 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1735,Z4994,Z1735,Z1735⟩,⟨Z2594,Z5857,Z2594,Z2594⟩,⟨Z3264,(R (R Z7819 u40 40) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z4538,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1943,(R Z5372 u86 86),Z1943,Z1943⟩,⟨Z2793,Z7032,Z2793,Z2793⟩⟩,⟨⟨Z263,Z3769,Z263,Z263⟩,⟨Z1264,Z4722,Z1264,Z1264⟩,⟨(R u44 Z2191 44),Z5536,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z2991 u42 42),Z7440,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z4030,(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨(R Z1494 u95 95),Z4897,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u78 Z2394 78),Z5721,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3175,(R (R Z7687 u28 28) u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z707 78),Z4330,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1796,Z5013,Z1796,Z1796⟩,⟨Z2645,(R (R Z6772 u40 40) u104 104),Z2645,Z2645⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1064,Z4578,Z1064,Z1064⟩,⟨(R Z1974 u104 104),(R Z5405 u86 86),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z7121 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3828,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1305 18),Z4748,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u44 Z2249 44),Z5555,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3013,(R (R (R (R Z7571 u28 28) u40 40) u92 92) u104 104),Z3013,Z3013⟩⟩,⟨⟨(R u106 Z505 106),Z4078,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1526 u14 14),(R Z4949 u86 86),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u113 Z2525 113),Z5759,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3210,(R (R Z7717 u40 40) u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u78 Z723 78),Z4384,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1821,Z5033,Z1821,Z1821⟩,⟨(R u84 Z2683 84),(R (R Z6865 u40 40) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4454,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1873,(R Z5317 u86 86),Z1873,Z1873⟩,⟨(R u113 Z2733 113),(R (R Z6979 u28 28) u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3680,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4628,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2107 u42 42),Z5452,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u88 Z2898 88),(R (R Z7295 u28 28) u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u88 Z382 88),Z3876,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1363 u28 28) u31 31),Z4823,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2344 u111 111),Z5584,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3071,(R (R Z7633 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u44 Z580 44),Z4120,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1655 u92 92) u95 95),Z4974,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R u49 Z2547 49),Z5790,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3234 63),Z7774,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4508,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1920,(R Z5349 u86 86),Z1920,Z1920⟩,⟨Z2773,Z7001,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z225 65),Z3746,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1217 88),Z4694,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2172 106),Z5521,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2955 113),(R (R Z7411 u28 28) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3986 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1465,Z4866,Z1465,Z1465⟩,⟨Z2382,Z5703,Z2382,Z2382⟩,⟨(R u63 Z3136 63),(R (R Z7665 u28 28) u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4294 u86 86),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1751,Z5000,Z1751,Z1751⟩,⟨(R u49 Z2598 49),Z5862,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3268 63),(R (R Z7828 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1006 84),Z4544,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1955,(R Z5378 u86 86),Z1955,Z1955⟩,⟨(R Z2802 u86 86),Z7096,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u78 Z275 78),Z3793,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1274,(R Z4735 u86 86),Z1274,Z1274⟩,⟨(R Z2215 u47 47),Z5540,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u106 Z2997 106),Z7459,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u78 Z491 78),Z4042,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R Z1499 u95 95),Z4903,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),Z5739,(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,⟨Z3194,Z7691,Z3194,Z3194⟩⟩,⟨⟨(R u78 Z711 78),Z4346,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1800,Z5018,Z1800,Z1800⟩,⟨Z2659,(R (R Z6818 u28 28) u92 92),Z2659,Z2659⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),Z4587,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5411 u86 86),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u127 Z2847 127),Z7129,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3832,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1320,(R Z4785 u86 86),Z1320,Z1320⟩,⟨(R u44 Z2259 44),Z5561,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3025 63),(R (R Z7576 u28 28) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4086,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u78 Z1532 78),Z4955,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u113 Z2529 113),Z5765,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3214,Z7733,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z731 15),Z4402,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1828,Z5043,Z1828,Z1828⟩,⟨(R u84 Z2688 84),Z6891,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 (R u78 Z787 78) 79),Z4470,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1896,(R Z5325 u86 86),Z1896,Z1896⟩,⟨(R u113 Z2744 113),Z6983,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3688,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 Z1158 88),Z4638,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2113 106),Z5471,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2912,(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u88 Z393 88),Z3881,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1382,Z4847,Z1382,Z1382⟩,⟨Z2350,Z5614,Z2350,Z2350⟩,⟨(R Z3093 u28 28),(R (R Z7641 u28 28) u92 92),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4260 u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4978,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5805,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7781 u40 40) u104 104),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3540,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z935,Z4518,Z935,Z935⟩,⟨Z1929,(R Z5362 u86 86),Z1929,Z1929⟩,⟨Z2777,Z7010,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4704,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2182 106),Z5527,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2965,(R (R Z7424 u28 28) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),Z4002,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,Z4872,Z1478,Z1478⟩,⟨(R u106 Z2386 106),Z5712,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3152 127),(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4306 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 Z1756 106),Z5004,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2622 113),Z5871,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3272 63),(R (R Z7832 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,Z4552,Z1025,Z1025⟩,⟨Z1960,(R Z5384 u86 86),Z1960,Z1960⟩,⟨Z2806,Z7106,Z2806,Z2806⟩⟩,⟨⟨Z286,Z3810,Z286,Z286⟩,⟨Z1285,Z4739,Z1285,Z1285⟩,⟨Z2235,Z5545,Z2235,Z2235⟩,⟨(R u106 Z3003 106),(R (R Z7471 u40 40) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4060 u86 86),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1504,(R Z4940 u86 86),Z1504,Z1504⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),Z5747,(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,⟨Z3198,Z7701,Z3198,Z3198⟩⟩,⟨⟨(R u78 Z715 78),Z4356,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1811,Z5023,Z1811,Z1811⟩,⟨(R Z2670 u20 20),(R (R Z6827 u28 28) u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3319⟩⟩,⟨⟨⟨Z152,Z3645,Z152,Z152⟩,⟨(R u18 Z1081 18),Z4600,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2015,(R Z5415 u86 86),Z2015,Z2015⟩,⟨Z2855,Z7135,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),Z3847,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4796 u86 86),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u44 (R Z2266 u42 42) 44),Z5565,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨(R u63 Z3037 63),Z7584,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4092,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1539,Z4960,Z1539,Z1539⟩,⟨(R u113 Z2533 113),Z5776,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3218,Z7742,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z742 79),Z4414,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u44 Z1838 44),Z5047,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u84 Z2692 84),Z6936,(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z793 79),Z4480,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1901,(R Z5330 u86 86),Z1901,Z1901⟩,⟨Z2755,Z6988,Z2755,Z2755⟩⟩,⟨⟨Z189,Z3719,Z189,Z189⟩,⟨(R u88 Z1165 88),Z4676,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2121,Z5495,Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z7349,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3886,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1390 u92 92) u95 95),Z4855,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2373 u14 14) u42 42),Z5640,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨(R Z3119 u92 92),(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4272 u86 86),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4988,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z5814,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3253 127),(R (R Z7801 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z948 84),Z4530,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1933,(R Z5367 u86 86),Z1933,Z1933⟩,⟨Z2782,(R (R Z7019 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨Z244,Z3763,Z244,Z244⟩,⟨Z1238,Z4714,Z1238,Z1238⟩,⟨(R (R u106 Z2186 106) u108 108),Z5531,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R Z2986 u42 42),(R (R Z7431 u28 28) u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4014,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1482,Z4890,Z1482,Z1482⟩,⟨(R u78 Z2390 78),Z5716,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u127 Z3163 127),(R (R Z7683 u28 28) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u78 Z703 78),Z4318,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1782,Z5009,Z1782,Z1782⟩,⟨(R u113 Z2633 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1044 u17 17),Z4568,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1970,(R Z5393 u86 86),Z1970,Z1970⟩,⟨(R u63 Z2815 63),(R (R Z7115 u28 28) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3817,Z300,Z300⟩,⟨(R u18 Z1293 18),Z4743,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R Z2240 u108 108) u111 111),Z5549,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u106 Z3008 106),Z7485,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z501 106),Z4070,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1511,(R Z4944 u86 86),Z1511,Z1511⟩,⟨(R u49 Z2514 49),Z5755,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3202,(R (R Z7712 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u78 Z719 78),Z4366,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1815,Z5027,Z1815,Z1815⟩,⟨Z2678,(R (R Z6841 u40 40) u104 104),Z2678,Z2678⟩,Z3326⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3661,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u18 Z1093 18),Z4608,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5421,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2881 u24 24),Z7148,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z353,Z3858,Z353,Z353⟩,⟨(R Z1339 u82 82),Z4814,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2318 u47 47),Z5576,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3050 127),(R (R Z7605 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4104,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,Z4964,Z1606,Z1606⟩,⟨(R u113 Z2537 113),Z5781,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3223,(R (R Z7751 u40 40) u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z748 79),Z4419,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1860,Z5051,Z1860,Z1860⟩,⟨(R u49 Z2701 49),Z6942,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4438,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5056,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2727 113),(R (R Z6973 u28 28) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3670,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1129,Z4618,Z1129,Z1129⟩,⟨Z2099,Z5428,Z2099,Z2099⟩,⟨Z2886,(R (R Z7156 u40 40) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3873,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1357,Z4820,Z1357,Z1357⟩,⟨Z2338,Z5581,Z2338,Z2338⟩,⟨(R u127 Z3062 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z567,Z4114,Z567,Z567⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),Z4970,(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2544 49),Z5786,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3228,Z7766,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),Z4500,(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨Z1913,(R Z5337 u86 86),Z1913,Z1913⟩,⟨Z2767,Z6995,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z211 1),Z3739,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4686,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2169 106),Z5508,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2947 113),(R (R Z7379 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3971,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1453,Z4863,Z1453,Z1453⟩,⟨(R u106 Z2379 106),Z5669,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3124,(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),(R Z4282 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1736 u42 42),Z4997,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2595 49),Z5858,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3265 63),(R (R Z7820 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,Z4539,Z969,Z969⟩,⟨Z1944,(R Z5373 u86 86),Z1944,Z1944⟩,⟨Z2796,(R (R Z7061 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨Z270,Z3771,Z270,Z270⟩,⟨Z1265,Z4726,Z1265,Z1265⟩,⟨(R u44 Z2192 44),Z5537,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2992,Z7442,Z2992,Z2992⟩⟩,⟨⟨(R u78 Z486 78),Z4032,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1495 u95 95),Z4899,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2454,Z5722,Z2454,Z2454⟩,⟨Z3177,Z7688,Z3177,Z3177⟩⟩,⟨⟨(R u78 Z708 78),Z4334,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1797,Z5015,Z1797,Z1797⟩,⟨Z2647,(R (R Z6781 u28 28) u92 92),Z2647,Z2647⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1065,Z4582,Z1065,Z1065⟩,⟨Z1975,(R Z5406 u86 86),Z1975,Z1975⟩,⟨(R u127 Z2837 127),Z7122,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3829,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1306 18),Z4749,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u44 Z2250 44),Z5556,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3018,(R (R Z7572 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,⟨Z1527,(R Z4950 u86 86),Z1527,Z1527⟩,⟨(R u113 Z2526 113),Z5760,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3211,Z7719,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z726 15),Z4386,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1822,Z5034,Z1822,Z1822⟩,⟨Z2684,(R (R Z6866 u40 40) u104 104),Z2684,Z2684⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3489,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z768 15),Z4456,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1885,(R Z5319 u86 86),Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R (R Z6980 u28 28) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3682,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4630,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2108 u42 42),Z5455,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u88 Z2900 88),(R (R Z7300 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z385 88),Z3878,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1364 u28 28) u31 31),Z4824,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2345 u111 111),Z5585,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u44 Z3074 44),(R (R (R (R Z7636 u28 28) u40 40) u92 92) u104 104),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z593,(R Z4254 u86 86),Z593,Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4975,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5794,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3237 63),(R (R Z7776 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3531,Z35,Z35⟩,⟨(R u18 (R Z889 u17 17) 18),Z4510,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1922,(R Z5352 u86 86),Z1922,Z1922⟩,⟨Z2774,(R (R Z7002 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z226 65),Z3749,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),Z4696,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2179 106),Z5522,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2956 113),(R (R Z7416 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3990,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1469 u31 31),Z4867,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u78 Z2383 78),Z5708,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u63 Z3137 63),(R (R Z7666 u28 28) u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4298 u86 86),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u106 Z1752 106),Z5001,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2609 49),Z5864,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3269 63),(R (R Z7829 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4546,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1956,(R Z5379 u86 86),Z1956,Z1956⟩,⟨(R Z2803 u86 86),Z7098,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z277,Z3794,Z277,Z277⟩,⟨Z1280,Z4736,Z1280,Z1280⟩,⟨Z2229,Z5541,Z2229,Z2229⟩,⟨Z2998,(R (R Z7461 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4046,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1500,(R Z4937 u86 86),Z1500,Z1500⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),Z5741,(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,⟨Z3195,Z7693,Z3195,Z3195⟩⟩,⟨⟨(R u78 Z712 78),Z4348,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1808,Z5019,Z1808,Z1808⟩,⟨Z2664,(R (R Z6819 u28 28) u92 92),Z2664,Z2664⟩,Z3316⟩⟩,⟨⟨⟨Z139,Z3641,Z139,Z139⟩,⟨(R Z1072 u86 86),Z4590,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5412 u86 86),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u127 Z2849 127),(R (R Z7130 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3837,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1321,(R Z4789 u86 86),Z1321,Z1321⟩,⟨(R u44 Z2260 44),Z5562,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u63 Z3030 63),(R (R Z7577 u28 28) u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4087,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1533,Z4956,Z1533,Z1533⟩,⟨(R u113 Z2530 113),Z5766,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3215,(R (R Z7734 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z732 15),Z4406,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z1832 44),Z5044,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u84 Z2689 84),(R (R Z6894 u40 40) u104 104),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 (R u78 Z788 78) 79),Z4472,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1897,(R Z5326 u86 86),Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z6984,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z185,Z3697,Z185,Z185⟩,⟨(R u88 Z1159 88),Z4642,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2115 106),Z5472,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2920 49),(R (R Z7339 u28 28) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z396 88),Z3883,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1387,Z4849,Z1387,Z1387⟩,⟨Z2351,Z5616,Z2351,Z2351⟩,⟨Z3099,(R (R Z7642 u28 28) u92 92),Z3099,Z3099⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4262 u86 86),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4981,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),Z5806,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3248 127),Z7792,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z938 u17 17) u20 20),Z4520,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z1930,(R Z5363 u86 86),Z1930,Z1930⟩,⟨Z2778,Z7012,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z237 65),Z3760,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4706,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5528,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2972,(R (R Z7426 u28 28) u92 92),Z2972,Z2972⟩⟩,⟨⟨Z455,Z4006,Z455,Z455⟩,⟨Z1479,Z4874,Z1479,Z1479⟩,⟨(R u106 (R u78 Z2387 78) 106),Z5713,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u127 Z3153 127),(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4308 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1761,Z5006,Z1761,Z1761⟩,⟨(R u113 Z2623 113),Z5872,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3273 63),Z7851,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1031,Z4554,Z1031,Z1031⟩,⟨Z1967,(R Z5386 u86 86),Z1967,Z1967⟩,⟨(R u63 Z2808 63),(R (R Z7107 u28 28) u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u78 Z288 78),Z3811,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1286,Z4740,Z1286,Z1286⟩,⟨(R (R Z2236 u108 108) u111 111),Z5546,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3004,(R (R Z7472 u40 40) u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4062,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1505,(R Z4941 u86 86),Z1505,Z1505⟩,⟨(R u49 Z2509 49),Z5748,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3199,(R (R Z7705 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z716 78),Z4358,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1812,Z5024,Z1812,Z1812⟩,⟨(R Z2671 u20 20),(R (R Z6828 u28 28) u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3320⟩⟩,⟨⟨⟨Z159,Z3647,Z159,Z159⟩,⟨(R u18 Z1082 18),Z4602,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2016,(R Z5416 u86 86),Z2016,Z2016⟩,⟨Z2859,Z7142,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),Z3849,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4797 u86 86),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2300,Z5573,Z2300,Z2300⟩,⟨Z3042,Z7587,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z545 79),Z4098,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u78 Z1542 78),Z4961,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u113 Z2534 113),Z5777,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3220,Z7744,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z743 79),Z4415,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1847,Z5048,Z1847,Z1847⟩,⟨(R u84 Z2693 84),Z6938,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z794 79),Z4482,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1905,(R Z5331 u86 86),Z1905,Z1905⟩,⟨Z2757,Z6990,Z2757,Z2757⟩⟩,⟨⟨Z194,Z3725,Z194,Z194⟩,⟨Z1167,Z4678,Z1167,Z1167⟩,⟨Z2125,Z5497,Z2125,Z2125⟩,⟨Z2935,(R (R Z7355 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z414 1),(R Z3911 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1392 u92 92) u95 95),Z4857,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u106 Z2375 106),Z5653,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7648 u28 28) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z618,(R Z4274 u86 86),Z618,Z618⟩,⟨Z1712,Z4991,Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z5815,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3254 127),(R (R Z7802 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3572,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u84 Z949 84),Z4532,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1934,(R Z5369 u86 86),Z1934,Z1934⟩,⟨Z2787,(R (R Z7020 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z247,Z3764,Z247,Z247⟩,⟨Z1247,Z4716,Z1247,Z1247⟩,⟨(R u106 Z2187 106),Z5532,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2988 u42 42),(R (R Z7432 u28 28) u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z4018,(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1483,Z4892,Z1483,Z1483⟩,⟨(R u106 Z2391 106),Z5717,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3164 127),(R (R Z7684 u28 28) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u78 Z704 78),Z4322,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1787,Z5010,Z1787,Z1787⟩,⟨(R u113 Z2634 113),(R (R Z6736 u28 28) u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1046 u17 17),Z4570,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z1971 u104 104),(R Z5395 u86 86),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2821 63),(R (R Z7116 u28 28) u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3823,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u18 Z1296 18),Z4745,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2241 u111 111),Z5550,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3009,(R (R Z7567 u28 28) u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u78 Z502 78),Z4072,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1513,(R Z4946 u86 86),Z1513,Z1513⟩,⟨(R u49 Z2515 49),Z5756,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3203,(R (R Z7714 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u78 Z720 78),Z4374,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1817,Z5028,Z1817,Z1817⟩,⟨(R u84 Z2680 84),(R (R Z6849 u40 40) u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3327⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3663,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u18 Z1094 18),Z4610,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5422,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7150,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨(R (R Z1340 u82 82) u92 92),Z4815,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R Z2319 u47 47),Z5577,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3051 127),Z7611,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4106,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),Z4965,(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,⟨(R u113 Z2538 113),Z5782,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3224,(R (R Z7752 u40 40) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z751 79),Z4420,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5052,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u49 Z2706 49),(R (R Z6959 u28 28) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z4446,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5313 u86 86),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2731 113),(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z176,Z3672,Z176,Z176⟩,⟨Z1142,Z4620,Z1142,Z1142⟩,⟨Z2102,Z5429,Z2102,Z2102⟩,⟨(R u88 Z2889 88),(R (R Z7157 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3874,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1361,Z4821,Z1361,Z1361⟩,⟨(R Z2342 u111 111),Z5582,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3063 127),Z7622,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4116,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u88 Z1646 88),Z4971,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5787,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3229,Z7767,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),Z4502,(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z1918,(R Z5338 u86 86),Z1918,Z1918⟩,⟨Z2768,Z6997,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z213 1),Z3742,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4688,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2170 106),Z5517,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2952 113),(R (R Z7381 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3974,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1454,Z4864,Z1454,Z1454⟩,⟨(R u106 Z2380 106),Z5670,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3127 63),(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4290 u86 86),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1737 u42 42),Z4998,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2596 49),Z5859,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3266 63),(R (R Z7822 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4540,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1948 u40 40),(R Z5374 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2800,(R (R Z7070 u28 28) u92 92),Z2800,Z2800⟩⟩,⟨⟨(R Z272 u14 14),Z3773,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1267,Z4730,Z1267,Z1267⟩,⟨(R u44 Z2197 44),Z5538,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u106 Z2994 106),(R (R Z7446 u40 40) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z488,Z4034,Z488,Z488⟩,⟨(R Z1496 u95 95),Z4900,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u44 Z2467 44),Z5723,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3185,Z7689,Z3185,Z3185⟩⟩,⟨⟨(R u78 Z709 78),Z4336,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1798,Z5016,Z1798,Z1798⟩,⟨Z2652,(R (R Z6786 u40 40) u104 104),Z2652,Z2652⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1069,Z4584,Z1069,Z1069⟩,⟨(R Z1976 u104 104),(R Z5409 u86 86),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2840 127),Z7127,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3830,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u18 Z1308 18),Z4750,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u44 Z2251 44),Z5557,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u63 Z3019 63),(R (R Z7574 u28 28) u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4082,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u78 Z1529 78),(R Z4951 u86 86),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u113 Z2527 113),Z5762,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3212,Z7727,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z727 15),Z4388,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u44 Z1826 44),Z5035,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u84 Z2686 84),(R (R Z6867 u40 40) u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 (R u78 Z785 78) 79),Z4464,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1886,(R Z5323 u86 86),Z1886,Z1886⟩,⟨(R u113 Z2739 113),(R (R Z6981 u28 28) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z182,Z3684,Z182,Z182⟩,⟨(R Z1155 u31 31),Z4634,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 Z2110 106),Z5464,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u88 Z2903 88),(R (R Z7320 u28 28) u92 92),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z390,Z3879,Z390,Z390⟩,⟨(R (R Z1366 u28 28) u31 31),Z4825,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2347 u111 111),Z5586,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u44 Z3079 44),(R (R Z7639 u28 28) u92 92),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z602,(R Z4258 u86 86),Z602,Z602⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4976,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z5802,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3238 63),(R (R Z7779 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z4514,Z917,Z917⟩,⟨Z1923,(R Z5353 u86 86),Z1923,Z1923⟩,⟨Z2775,Z7007,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4698,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u106 Z2180 106),Z5523,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u113 Z2958 113),Z7419,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3994,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1470 u31 31),Z4870,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u78 Z2384 78),Z5709,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u63 Z3140 63),(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4300 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1753 106),Z5002,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2610 49),Z5869,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3270 63),(R (R Z7830 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3596,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4548,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z1957,(R Z5380 u86 86),Z1957,Z1957⟩,⟨(R Z2804 u86 86),(R (R Z7100 u40 40) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u78 Z282 78),Z3799,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1282,Z4737,Z1282,Z1282⟩,⟨Z2230,Z5542,Z2230,Z2230⟩,⟨(R u106 Z3001 106),(R (R Z7468 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4058 u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1501,(R Z4938 u86 86),Z1501,Z1501⟩,⟨(R (R Z2503 u108 108) u111 111),Z5743,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3196,Z7697,Z3196,Z3196⟩⟩,⟨⟨(R u78 Z713 78),Z4350,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1809,Z5020,Z1809,Z1809⟩,⟨Z2668,(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104),Z2668,Z2668⟩,Z3317⟩⟩,⟨⟨⟨Z141,Z3642,Z141,Z141⟩,⟨(R Z1074 u86 86),Z4592,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5413 u86 86),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u127 Z2850 127),Z7133,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3842,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1324,(R Z4791 u86 86),Z1324,Z1324⟩,⟨(R u44 Z2261 44),Z5563,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3031 63),Z7580,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4088,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u78 Z1536 78),Z4957,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u113 Z2531 113),Z5767,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3216,Z7739,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z735 15),Z4408,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u44 Z1833 44),Z5045,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2690,(R (R Z6925 u40 40) u104 104),Z2690,Z2690⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z790 79),Z4474,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1899,(R Z5328 u86 86),Z1899,Z1899⟩,⟨Z2750,(R (R Z6985 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u84 Z186 84),Z3703,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u88 Z1161 88),Z4644,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2116 106),Z5479,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2921 49),(R (R Z7341 u28 28) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z401 u104 104),Z3884,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1388 u92 92) u95 95),Z4850,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2356,Z5619,Z2356,Z2356⟩,⟨Z3108,(R (R Z7643 u28 28) u92 92),Z3108,Z3108⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4266 u86 86),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4982,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),Z5809,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3249 127),(R (R Z7799 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z940 u17 17) u20 20),Z4522,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1931,(R Z5364 u86 86),Z1931,Z1931⟩,⟨Z2779,Z7014,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z238 65),Z3761,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,Z4710,Z1235,Z1235⟩,⟨(R (R u106 Z2184 106) u108 108),Z5529,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z2978,(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,⟨Z1480,Z4875,Z1480,Z1480⟩,⟨Z2388,Z5714,Z2388,Z2388⟩,⟨(R u127 Z3154 127),(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4310 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,Z5007,Z1765,Z1765⟩,⟨(R u113 Z2624 113),Z6713,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3274 63),Z7852,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1032,Z4556,Z1032,Z1032⟩,⟨Z1968,(R Z5387 u86 86),Z1968,Z1968⟩,⟨(R u63 Z2811 63),(R (R Z7108 u28 28) u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u78 Z291 78),Z3813,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1287,Z4741,Z1287,Z1287⟩,⟨(R (R Z2237 u108 108) u111 111),Z5547,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u106 Z3005 106),(R (R Z7473 u40 40) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z499,Z4064,Z499,Z499⟩,⟨Z1507,(R Z4942 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2510 49),Z5751,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3200,Z7706,Z3200,Z3200⟩⟩,⟨⟨(R u78 Z717 78),Z4362,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1813,Z5025,Z1813,Z1813⟩,⟨(R Z2672 u20 20),(R (R Z6832 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3324⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3649,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u18 Z1083 18),Z4604,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2022,(R Z5417 u86 86),Z2022,Z2022⟩,⟨Z2860,Z7143,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1337 u92 92),Z4799,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2303,Z5574,Z2303,Z2303⟩,⟨(R u127 Z3045 127),Z7595,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4100,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u78 Z1545 78),Z4962,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u113 Z2535 113),Z5778,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3221,Z7746,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z744 79),Z4416,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1848,Z5049,Z1848,Z1848⟩,⟨Z2694,(R (R Z6939 u40 40) u104 104),Z2694,Z2694⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4492,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1906,(R Z5334 u86 86),Z1906,Z1906⟩,⟨Z2764,Z6992,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z200 1),Z3729,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1171,Z4680,Z1171,Z1171⟩,⟨Z2135,Z5501,Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R (R Z7363 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3915,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1393 u95 95),Z4859,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2376,Z5662,Z2376,Z2376⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z7649 u28 28) u92 92),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4276 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1733 u42 42),Z4992,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2575 113),Z5816,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3257 127),Z7806,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),Z4534,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1941,(R Z5370 u86 86),Z1941,Z1941⟩,⟨Z2790,(R (R Z7021 u40 40) u104 104),Z2790,Z2790⟩⟩,⟨⟨Z250,Z3765,Z250,Z250⟩,⟨Z1254,Z4718,Z1254,Z1254⟩,⟨(R (R u106 Z2188 106) u108 108),Z5533,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R Z2989 u42 42),(R (R Z7433 u28 28) u92 92),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z483 u42 42),Z4026,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1490,Z4894,Z1490,Z1490⟩,⟨(R u106 (R u78 Z2392 78) 106),Z5719,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨(R u127 Z3165 127),(R (R Z7685 u28 28) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u78 Z705 78),Z4326,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1788,Z5011,Z1788,Z1788⟩,⟨(R u113 Z2635 113),Z6738,(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1048 u17 17),Z4574,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z1972 u104 104),(R Z5396 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2824 63),(R (R Z7117 u28 28) u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3826,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u18 Z1297 18),Z4746,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u44 Z2247 44),Z5553,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u106 Z3010 106),(R (R Z7568 u28 28) u92 92),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4074,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1515,(R Z4947 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2518 49),Z5757,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3208,(R (R Z7715 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z721 78),Z4376,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1818,Z5031,Z1818,Z1818⟩,⟨Z2681,(R (R Z6856 u40 40) u104 104),Z2681,Z2681⟩,Z3328⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3665,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u18 Z1095 18),Z4612,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5423,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7152 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z3864,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1341,Z4816,Z1341,Z1341⟩,⟨Z2326,Z5578,Z2326,Z2326⟩,⟨(R u127 Z3056 127),(R (R Z7612 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4107,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),Z4967,(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,⟨(R u113 Z2540 113),Z5783,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3225,(R (R Z7753 u40 40) u104 104),Z3225,Z3225⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4422,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5053,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u49 Z2707 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39217 ok39217)
