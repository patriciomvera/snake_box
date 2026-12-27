import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s35970 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457287) (lf 846767993437683750) (lf 90117)) (node (lf 221207) (lf 7600842263873569800208) (lf 221207) (lf 221207)) (node (lf 68723570860077) (lf 9297978763947629002798) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676901) (lf 6936741458422261956616) (lf 15906676901) (lf 15906676901))) (node (node (lf 756688309476966532) (lf 3391803) (lf 1098989367538040880) (lf 756688309476966532)) (node (lf 6715398561535624495238) (lf 819738700165857304) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 963883575726948428) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 9002677717688710758412) (lf 7584210991) (lf 7584210991))) (node (node (lf 82209907429028706310520840) (lf 3285391) (lf 8707800062571324244042) (lf 82209907429028706310520840)) (node (lf 59926403915789) (lf 954848888547278876) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 127553281712148) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114405) (lf 1044950571666784268) (lf 16712114405) (lf 16712114405))) (node (node (lf 84626873552489231146975240) (lf 963865988708352046) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772796967) (lf 9298122875837170237480) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020867820175514) (lf 1062963868517261392) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 114852675792889672658419804) (lf 8707854076080038838292) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 872488965) (lf 3375385) (lf 828755793683021866) (lf 872488965)) (node (lf 2214830105) (lf 954842291477512208) (lf 2214830105) (lf 2214830105)) (node (lf 516151) (lf 7896161322331974303790) (lf 516151) (lf 516151)) (node (lf 132506789404841) (lf 8117369107938839773192) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 3375437) (lf 6936804531906789441586) (lf 1155085)) (node (lf 10920724719606218145800) (lf 1080947480969445400) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12249052440094493458444) (lf 8855401042256591503444) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13577380161132323242064) (lf 9002758782482003574796) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 936836693155217544) (lf 3449251) (lf 8707854109065387671632) (lf 936836693155217544)) (node (lf 1071961176664227982) (lf 954855485616783400) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 860280998456541222) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 7748371182666264117268) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416393353) (lf 117658683621452) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651925142) (lf 105565330522156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 5460866824533992112136) (lf 14832853205) (lf 14832853205)) (node (lf 139104664395965) (lf 8707628904894762926116) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 8117504234619358806058) (lf 2617319431)) (node (lf 417827) (lf 702645107706527768) (lf 417827) (lf 417827)) (node (lf 15369674885) (lf 105565599137850) (lf 15369674885) (lf 15369674885)) (node (lf 16040960235) (lf 1044943974328483848) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 3293523) (lf 8707809059874974351416) (lf 702640716170477700)) (node (lf 1044936279962452104) (lf 7822176177757792567324) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1071971074416656582) (lf 127556167729160) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1153054011731837136) (lf 127552744456204) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182728842672787832836) (lf 3441023) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466419) (lf 8855256902879259574312) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 1098971775352168490) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775456441) (lf 936830091722620948) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698373275) (lf 6198808649475800924176) (lf 14698373275) (lf 14698373275)) (node (lf 101717107875993) (lf 119859653066796) (lf 101717107875993) (lf 101717107875993)) (node (lf 17248788689) (lf 6567707497755597504520) (lf 17248788689) (lf 17248788689)) (node (lf 2105595) (lf 8707691955289546227748) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1140924423) (lf 3309867) (lf 127555697311792) (lf 1140924423)) (node (lf 1368103) (lf 819738698689380376) (lf 1368103) (lf 1368103)) (node (lf 117661570228358) (lf 1117005970171428942) (lf 117661570228358) (lf 117661570228358)) (node (lf 110016382146554406048989228) (lf 8707854069482969071624) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13892722831) (lf 3244381) (lf 1062977068025610300) (lf 13892722831)) (node (lf 26941055131661) (lf 1134992876326191132) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540220432) (lf 127556167761932) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9224480056519836713138) (lf 7748479264659274694668) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 783718705078321192) (lf 5838675991) (lf 5838675991)) (node (lf 16443187379) (lf 927833887450169384) (lf 16443187379) (lf 16443187379)) (node (lf 2039961) (lf 1098981670956818492) (lf 2039961) (lf 2039961)) (node (lf 16980599003) (lf 8117414150532183326740) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 9150341744470226436112) (lf 103914386186381) (lf 103914386186381)) (node (lf 94905178124558541550665754) (lf 1135020364117164076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 7305649318299359805448) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 7748569349845961801764) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 6936804525309719674918) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 864791193677381648) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953559227) (lf 105564793831470) (lf 12953559227) (lf 12953559227)) (node (lf 6912794663) (lf 9002776794681489833992) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3350935) (lf 1062963868517138480) (lf 2885787659)) (node (lf 8486322024707295297670) (lf 7822257240352062128152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128657491845258) (lf 1080980466318344268) (lf 128657491845258) (lf 128657491845258)) (node (lf 16175194343) (lf 6789140486433576091660) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724190736521) (lf 3457393) (lf 9002956974950468698186) (lf 79724190736521)) (node (lf 61026184060967) (lf 1116978477548535836) (lf 61026184060967) (lf 61026184060967)) (node (lf 133605361361107) (lf 860278799299035172) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549845) (lf 8707854071681992327180) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330428900450345598984) (lf 100066497495094) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93696104730989123407757334) (lf 9298239969427482083368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605909) (lf 127557442461778) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792886373586534460) (lf 9003074038853966594068) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483134469) (lf 3490073) (lf 945849385739485226) (lf 2483134469)) (node (lf 10805813393) (lf 1116971880478769168) (lf 10805813393) (lf 10805813393)) (node (lf 1564855) (lf 8855401021365870575662) (lf 1564855) (lf 1564855)) (node (lf 136904835899561) (lf 8117396129536604045320) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42333143965709) (lf 3539277) (lf 8117459206319666413624) (lf 42333143965709)) (node (lf 101716168335497) (lf 8855364980474223640600) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465414) (lf 9298276037806919712880) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577380161132323012656) (lf 7674611223571009454092) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 5570256915) (lf 3187075) (lf 9003074071839315427408) (lf 5570256915)) (node (lf 62125695688749) (lf 1116985074618040360) (lf 62125695688749) (lf 62125695688749)) (node (lf 1745107) (lf 860290894061338662) (lf 1745107) (lf 1745107)) (node (lf 16577650871) (lf 9002749779680795328532) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 136350381572172) (lf 3959660571) (lf 3959660571)) (node (lf 31339772715033) (lf 963870381587218476) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733455517) (lf 6789032397843495747592) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345000124) (lf 936838887815643172) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 79187223900077411688054791) (lf 3227941) (lf 9003001993354556440618) (lf 79187223900077411688054791)) (node (lf 1466531) (lf 7822122132363240767512) (lf 1466531) (lf 1466531)) (node (lf 15302557828) (lf 1116998273187381306) (lf 15302557828) (lf 15302557828)) (node (lf 16040943819) (lf 8117477194329896861704) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771571798148) (lf 3408215) (lf 9003002001051137835064) (lf 85771571798148)) (node (lf 58827831877675) (lf 9150341751067296202780) (lf 58827831877675) (lf 58827831877675)) (node (lf 1071970524325265550) (lf 666609717040283660) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852679251) (lf 6936804511016068513804) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312403) (lf 95668450910254) (lf 10537312403) (lf 10537312403)) (node (lf 11289920815357025861650) (lf 7822257249148155150376) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430134423) (lf 108864469516336) (lf 14430134423) (lf 14430134423)) (node (lf 16712114409) (lf 1062930883168043028) (lf 16712114409) (lf 16712114409))) (node (node (lf 18143888187405) (lf 702640711807500304) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 113254932774956) (lf 12953526425) (lf 12953526425)) (node (lf 843877) (lf 7453151213295266594824) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 7674692301558441803812) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2751602697) (lf 3440943) (lf 127555965780016) (lf 2751602697)) (node (lf 56627600613383) (lf 954846689523761176) (lf 56627600613383) (lf 56627600613383)) (node (lf 5436399625) (lf 1117009268706312276) (lf 5436399625) (lf 5436399625)) (node (lf 139104396091627) (lf 9003074032256896827400) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13892706439) (lf 3318163) (lf 8117504250012521594950) (lf 13892706439)) (node (lf 59926403964965) (lf 8855220867485170778140) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174948497) (lf 1098983321835044876) (lf 16174948497) (lf 16174948497)) (node (lf 66528306045013) (lf 1044943974596919308) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10268893319) (lf 963862690173468712) (lf 10268893319) (lf 10268893319)) (node (lf 12685090965) (lf 1116985074618302504) (lf 12685090965) (lf 12685090965)) (node (lf 104576584825608357357961242) (lf 127556637155398) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 1044943975133790228) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386137229) (lf 837748699420786704) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399583387) (lf 1135023662652096556) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990819) (lf 1044925282630533128) (lf 1990819) (lf 1990819)) (node (lf 2105593) (lf 9002947946860493013028) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 7748542329347709157414) (lf 1138823)) (node (lf 1564833) (lf 927847086018904080) (lf 1564833) (lf 1564833)) (node (lf 16980091067) (lf 981890283560714286) (lf 16980091067) (lf 16980091067)) (node (lf 15638257831) (lf 891787497708060680) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 3424585) (lf 1062964968028782640) (lf 10403029131)) (node (lf 22542605918217) (lf 963875883574804504) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 1080981565829988428) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 7748371178268217606156) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697043081) (lf 3178869) (lf 1062977068965134410) (lf 114908697043081)) (node (lf 91277957943850287122137102) (lf 8855401011470265925660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1089990970954121427) (lf 909832139095752740) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8121147447) (lf 9003074034455920082956) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893321) (lf 12885524547) (lf 10268893321) (lf 10268893321)) (node (lf 101717107859607) (lf 105564793585708) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 127558113550428) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 8707610890496253411364) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11074084997) (lf 3440925) (lf 6936804527508742930474) (lf 11074084997)) (node (lf 12953329817) (lf 8855391997673941401616) (lf 12953329817) (lf 12953329817)) (node (lf 869299194305118368) (lf 105565330702390) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1080992019110461608) (lf 7674692286165279014920) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 81000833945388945089052676) (lf 3457359) (lf 8117477220718175928376) (lf 81000833945388945089052676)) (node (lf 128105521160357) (lf 9298113859841822457880) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912858300615) (lf 738665109907603464) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192074449) (lf 9002776796880513089548) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 3416479) (lf 1062977069502005330) (lf 12013723795)) (node (lf 26941055115281) (lf 783718699239850024) (lf 26941055115281) (lf 26941055115281)) (node (lf 16443482325) (lf 1062954526560845862) (lf 16443482325) (lf 16443482325)) (node (lf 1693423836756623476) (lf 765693303735009300) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10537361555) (lf 6715299469142098378768) (lf 10537361555) (lf 10537361555)) (node (lf 1405154423445192728) (lf 105565598990380) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 16980353181) (lf 8117197971152999383048) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 1062939679261065252) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355786375) (lf 3162407) (lf 846774590507466800) (lf 13355786375)) (node (lf 10773096719422698307588) (lf 864783497632743448) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6912860231) (lf 117660629778508) (lf 6912860231) (lf 6912860231)) (node (lf 15772246187) (lf 7748569334452799012872) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3539287) (lf 8707773033276978577468) (lf 3154255887)) (node (lf 129205167055019) (lf 837755296490553372) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523155985) (lf 105012756086796) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 7748461250260765179916) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295441557) (lf 105564056190992) (lf 14295441557) (lf 14295441557)) (node (lf 12550824083) (lf 105564391178280) (lf 12550824083) (lf 12550824083)) (node (lf 1108003719927611542) (lf 15570034736) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249018041) (lf 7453313349478921994260) (lf 17249018041) (lf 17249018041))) (node (node (lf 51131384569869) (lf 6420223621556246741008) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622809) (lf 131948912148524) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 1044916486537379848) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 8707709969688055742500) (lf 2023615) (lf 2023615)))) (node (node (node (lf 92919001325703) (lf 3162419) (lf 945864778902454320) (lf 92919001325703)) (node (lf 88859811120682653817520134) (lf 1116976278525018136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1135024766727454806) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 6567707499954620760076) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 26939175854093) (lf 3260771) (lf 1044956073117319238) (lf 26939175854093)) (node (lf 33538393350181) (lf 105563585871900) (lf 33538393350181) (lf 33538393350181)) (node (lf 63227757764691) (lf 765693306889125908) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936103172250566740) (lf 8707773006888699510796) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429642899) (lf 10939367468) (lf 14429642899) (lf 14429642899)) (node (lf 16443220133) (lf 9150512894450206359592) (lf 16443220133) (lf 16443220133)) (node (lf 121510733439131) (lf 990902981514461258) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 9002920916466635718676) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939732) (lf 954842291477250064) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138001260109979) (lf 1135024762163740716) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693605) (lf 747672308155727880) (lf 7315693605) (lf 7315693605)) (node (lf 2105537) (lf 9002956954059747770404) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1335435) (lf 3227925) (lf 8707800042780114944038) (lf 1335435)) (node (lf 1237135) (lf 1080969473349779472) (lf 1237135) (lf 1237135)) (node (lf 139101174472861) (lf 954858784151928878) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781927) (lf 990866690986606600) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3162443) (lf 1098999263142838320) (lf 13624270987)) (node (lf 31339370061861) (lf 1135012669415194648) (lf 31339370061861) (lf 31339370061861)) (node (lf 59929625501773) (lf 1135043453861691468) (lf 59929625501773) (lf 59929625501773)) (node (lf 8855513644349823500462) (lf 9002749775282748817420) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 1044950576230187088) (lf 7674566190327676371080)) (node (lf 131403384938639) (lf 837761893560320040) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089990970954113170) (lf 990882084351082532) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130803) (lf 6789140490831622602772) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416393365) (lf 138551351337084) (lf 12416393365) (lf 12416393365)) (node (lf 135801968418983) (lf 963865983540641836) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718491165) (lf 129757942218847) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653501) (lf 7674611236765148987428) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1155205) (lf 3359007) (lf 7674692304856976687146) (lf 1155205)) (node (lf 1581217) (lf 9298122862643030704144) (lf 1581217) (lf 1581217)) (node (lf 1153027620231119008) (lf 1135012671428460598) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 8707709954294892953608) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136398098436) (lf 3162451) (lf 8117504242315940200504) (lf 81000834017453136398098436)) (node (lf 1044936279962468516) (lf 6420223628153316507676) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912858267791) (lf 105012487651336) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419314385) (lf 909804095509233676) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14161436819) (lf 3539325) (lf 1099005867192123484) (lf 14161436819)) (node (lf 11215841098488869093392) (lf 8855220874082240544808) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832803989) (lf 936842187357421610) (lf 14832803989) (lf 14832803989)) (node (lf 1693423836756607032) (lf 9002776801278559600660) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 12550627475) (lf 7822104113566684741648) (lf 12550627475) (lf 12550627475)) (node (lf 16711622839) (lf 12885524524) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 6051198663690790535176) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 7453313358275015016484) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355901063) (lf 3522857) (lf 909828284765110320) (lf 13355901063)) (node (lf 10773348923200854310916) (lf 8855193843688383250456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687883271) (lf 138551351017548) (lf 56630687883271) (lf 56630687883271)) (node (lf 68727060930605) (lf 1044950571398348808) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301985295) (lf 3473755) (lf 1044950574888009788) (lf 5301985295)) (node (lf 1053944578863022218) (lf 954848888547016732) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583965261) (lf 945860934504169484) (lf 7583965261) (lf 7583965261)) (node (lf 16577880243) (lf 9002839847275296391180) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822122132367603810436) (lf 89620398833688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8929061901273685835922) (lf 981890283158061096) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2040023) (lf 909832140035276850) (lf 2040023) (lf 2040023)) (node (lf 8389615675) (lf 8707691946493453205524) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 756683907336044560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 136901614182553) (lf 963883575726948396) (lf 136901614182553) (lf 136901614182553)) (node (lf 1925349) (lf 738665108900970504) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 8117477209723059650596) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 92919001391241) (lf 3473719) (lf 936859778536783920) (lf 92919001391241)) (node (lf 100616656707719) (lf 7822203197156533583896) (lf 100616656707719) (lf 100616656707719)) (node (lf 99739700883462732043010058) (lf 1117024661869101168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 7748299120674179547148) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 3244397) (lf 1099005865715728454) (lf 44533509398541)) (node (lf 59927477755949) (lf 981890282352754716) (lf 59927477755949) (lf 59927477755949)) (node (lf 102158438020456222141603906) (lf 909808494965243924) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549875) (lf 1044949472155140108) (lf 16980549875) (lf 16980549875))) (node (node (lf 7896026202252887867526) (lf 837765199141748782) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098979476094877844) (lf 9150539916047970631720) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 138003407790235) (lf 945870277333106768) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 8707800032884510294036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270363) (lf 1116971880478507024) (lf 270363) (lf 270363)) (node (lf 9224227824150619963546) (lf 1135039055815114796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1908965) (lf 9002758780282980319240) (lf 1908965) (lf 1908965)) (node (lf 3285391) (lf 1062977066414997540) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 936839987327270950) (lf 155653)) (node (lf 221199) (lf 7822203192758487072784) (lf 221199) (lf 221199)) (node (lf 68723570860061) (lf 864793394713935918) (lf 68723570860061) (lf 68723570860061)) (node (lf 2007269) (lf 8117333079141820743688) (lf 2007269) (lf 2007269))) (node (node (lf 756688309946753158) (lf 3440955) (lf 945870276460675120) (lf 756688309946753158)) (node (lf 8486322024707362447522) (lf 7822239225953552613400) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128657491869899) (lf 981897974504865868) (lf 128657491869899) (lf 128657491869899)) (node (lf 7449927727) (lf 6125057699778824273932) (lf 7449927727) (lf 7449927727))) (node (node (lf 82209907429036952849072140) (lf 3375473) (lf 8117513259410799607882) (lf 82209907429036952849072140)) (node (lf 59927477723149) (lf 963856087936237596) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953392339) (lf 1062930883168428052) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114389) (lf 8707809035685718540300) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330320810210796666888) (lf 1080959579020197934) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 65424633258023) (lf 8855419032465845207080) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126020317460381850) (lf 1098992666073096272) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792889672658419772) (lf 9003001981259928535060) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409359877) (lf 3408153) (lf 846770192460939306) (lf 1409359877)) (node (lf 2214830097) (lf 963849490866470928) (lf 2214830097) (lf 2214830097)) (node (lf 516143) (lf 8855392014166615818286) (lf 516143) (lf 516143)) (node (lf 136904835915945) (lf 7453313342881852227592) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 15944059559947) (lf 3391821) (lf 8117504239017405317170) (lf 15944059559947)) (node (lf 101716168335525) (lf 1116976278525280280) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285802504204) (lf 9150666041026793046100) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13577380161132323242032) (lf 765688905688498188) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1204243) (lf 3473785) (lf 9003002014245277368400) (lf 1204243)) (node (lf 8781505959233624260750) (lf 963862685005742120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045589) (lf 105014500917286) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 8117306064141126238228) (lf 16577880247) (lf 16577880247))) (node (node (lf 6789122479188201341064) (lf 119852807847971) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651826838) (lf 100060658843692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353243) (lf 6051162634893771505672) (lf 16980353243) (lf 16980353243)) (node (lf 139104127525053) (lf 828752495148138532) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 1044949474168406058) (lf 4764803079)) (node (lf 1351843) (lf 6420169582758764707864) (lf 1351843) (lf 1351843)) (node (lf 1867988) (lf 954868686601748538) (lf 1867988) (lf 1867988)) (node (lf 16846266603) (lf 8707754990291166740488) (lf 16846266603) (lf 16846266603))) (node (node (lf 79174300680324) (lf 3342675) (lf 9002956965054864048184) (lf 79174300680324)) (node (lf 1400875) (lf 7895963154052764991516) (lf 1400875) (lf 1400875)) (node (lf 936862535504150670) (lf 127552476405768) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153054011731804368) (lf 1062926485121531916) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10182981044251920580612) (lf 3473791) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439284424723) (lf 9150404808059149271080) (lf 32439284424723) (lf 32439284424723)) (node (lf 12618104422856248573974) (lf 105015306240048) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130745) (lf 945837291111579668) (lf 16712130745) (lf 16712130745))) (node (node (lf 8043618171440365453450) (lf 702640709660016656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136901614297257) (lf 131954281152556) (lf 136901614297257) (lf 136901614297257)) (node (lf 2105553) (lf 6789068426640514777096) (lf 2105553) (lf 2105553)) (node (lf 2105591) (lf 9002839860469435924516) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1140924421) (lf 3326251) (lf 1062950674377408560) (lf 1140924421)) (node (lf 30239724216359) (lf 105563317174296) (lf 30239724216359) (lf 30239724216359)) (node (lf 126457663250566) (lf 1135020368680943694) (lf 126457663250566) (lf 126457663250566)) (node (lf 110016824881924623630434348) (lf 9003001974662858768392) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11745222795) (lf 3277149) (lf 1099005865044639804) (lf 11745222795)) (node (lf 59926672416811) (lf 6715398554930970476572) (lf 59926672416811) (lf 59926672416811)) (node (lf 16174948559) (lf 127552744841228) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 1044938477038698508) (lf 2007157) (lf 2007157))) (node (node (lf 5838659591) (lf 819747502097350696) (lf 5838659591) (lf 5838659591)) (node (lf 12685041829) (lf 954855485617045544) (lf 12685041829) (lf 12685041829)) (node (lf 136353804877976) (lf 909835989198389318) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980598971) (lf 1044938477575569428) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 9297915697060171284496) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550600218) (lf 981901273039798316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 7453223270889304653832) (lf 1892515) (lf 1892515)) (node (lf 2105597) (lf 8117504231320823922724) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1138821) (lf 3375377) (lf 1044936279760240678) (lf 1138821)) (node (lf 1319067) (lf 8855256889685120040976) (lf 1319067) (lf 1319067)) (node (lf 106115557187741) (lf 927847088032170030) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040927463) (lf 801715503818473480) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 3547567) (lf 1098992666072973360) (lf 5033271307)) (node (lf 1384489) (lf 105563317436440) (lf 1384489) (lf 1384489)) (node (lf 1053962173398212746) (lf 1117009263874179148) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175194319) (lf 6936714439023520940044) (lf 16175194319) (lf 16175194319))) (node (node (lf 114908697059469) (lf 3482023) (lf 1044956073385754698) (lf 114908697059469)) (node (lf 91276186993368266130636814) (lf 1134992876326453276) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 120410819158163) (lf 765702102982148132) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298276040563618513108) (lf 9003001976861882023948) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10330428900450345582600) (lf 105565599850554) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93696104730988573316399126) (lf 9298275998224501112872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398294557) (lf 1062964968028889170) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 7674593222366639472676) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483200005) (lf 3522841) (lf 990885382684278826) (lf 2483200005)) (node (lf 12953329821) (lf 1134986279256686608) (lf 12953329821) (lf 12953329821)) (node (lf 1564847) (lf 9150666020136072118318) (lf 1564847) (lf 1564847)) (node (lf 136905372803241) (lf 1044936277746974728) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 42334217707533) (lf 3359055) (lf 1044943977549709368) (lf 42334217707533)) (node (lf 128105521160359) (lf 8043735262827291246616) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929465358) (lf 12818571312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132188794928) (lf 8117333081340843999244) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 5570453523) (lf 3219847) (lf 1044956073922625618) (lf 5570453523)) (node (lf 26941189333009) (lf 1134999473395957800) (lf 26941189333009) (lf 26941189333009)) (node (lf 14832804051) (lf 945860936248999974) (lf 14832804051) (lf 14832804051)) (node (lf 9150697582724241866934) (lf 747678905225494548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107144219) (lf 6198790635077291409424) (lf 6107144219) (lf 6107144219)) (node (lf 66524279136297) (lf 1080963973643681836) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 6936606350433440595976) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513899808129212) (lf 945846087204601892) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9597689991) (lf 3260709) (lf 1062977066817650730) (lf 9597689991)) (node (lf 1351717) (lf 756688303235072024) (lf 1351717) (lf 1351717)) (node (lf 15302557828) (lf 1135012671696896058) (lf 15302557828) (lf 15302557828)) (node (lf 16040943787) (lf 1044946173351772168) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3424599) (lf 1062977067757174840) (lf 1171471)) (node (lf 90068884478223274941366282) (lf 9297915703657241051164) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 860277698176778252) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 7305739392490930634764) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408787) (lf 756694357259911184) (lf 14295408787) (lf 14295408787)) (node (lf 12550856883) (lf 8855274917277769089064) (lf 12550856883) (lf 12550856883)) (node (lf 16577650887) (lf 111063492804656) (lf 16577650887) (lf 16577650887)) (node (lf 16712114361) (lf 1098959680723877908) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537050976269) (lf 7822122127965194256400) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711688377) (lf 116553870311468) (lf 16711688377) (lf 16711688377)) (node (lf 876645) (lf 7674512142180183867400) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 7748479277853414228004) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2751668233) (lf 3522863) (lf 1062952873400696880) (lf 2751668233)) (node (lf 56628003266567) (lf 963853888912719896) (lf 56628003266567) (lf 56628003266567)) (node (lf 180325276237832) (lf 1135023667215827028) (lf 180325276237832) (lf 180325276237832)) (node (lf 139104396091621) (lf 6051198665889813790732) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892968591) (lf 3514795) (lf 1044949476047454278) (lf 13892968591)) (node (lf 33538124898317) (lf 819740899189112860) (lf 33538124898317) (lf 33538124898317)) (node (lf 131955422773392) (lf 1098955282677751820) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936103172250681428) (lf 9002902897670079692812) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12282175639) (lf 1080956280485314600) (lf 12282175639) (lf 12282175639)) (node (lf 16443220153) (lf 1134999473396219944) (lf 16443220153) (lf 16443220153)) (node (lf 104576584825608357357895706) (lf 1098987168514957382) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 9002902902068126203924) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730829) (lf 105562780303376) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001394393259) (lf 981902372551442476) (lf 138001394393259) (lf 138001394393259)) (node (lf 1089999768121016482) (lf 8707601867903835865096) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 17249018049) (lf 8117513238520078680100) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 1044946175365038118) (lf 1204359)) (node (lf 1269911) (lf 954868683783176208) (lf 1269911) (lf 1269911)) (node (lf 139100906021021) (lf 1080969475363045422) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911047) (lf 909801896485978120) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3457353) (lf 1098993765584617520) (lf 11476770955)) (node (lf 31339370061863) (lf 981890282084319256) (lf 31339370061863) (lf 31339370061863)) (node (lf 59929625469003) (lf 1135024762163740748) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 8117306059743079727116) (lf 16040911055) (lf 16040911055))) (node (node (lf 114909770817677) (lf 3277173) (lf 1099005865984163914) (lf 114909770817677)) (node (lf 96218744414351) (lf 9298122869240100470812) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380739747986) (lf 909817291058266148) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7986896983) (lf 6125057704176870785044) (lf 7986896983) (lf 7986896983))) (node (node (lf 12416393367) (lf 119859653664858) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669479) (lf 95662612267052) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556749) (lf 1062970465587028060) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067049149) (lf 765702099828031524) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1122437) (lf 3473693) (lf 1044936280028676138) (lf 1122437)) (node (lf 1319065) (lf 9298113855443775946768) (lf 1319065) (lf 1319065)) (node (lf 1153027620231151800) (lf 954868686333313078) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1117020816129425576) (lf 7748479262460251439112) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81000834017446539126980612) (lf 3490127) (lf 1044946176572997688) (lf 81000834017446539126980612)) (node (lf 128104447385737) (lf 9150666008041444212760) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405666967755) (lf 860277697908342792) (lf 131405666967755) (lf 131405666967755)) (node (lf 141303419347177) (lf 801717702841729036) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161207443) (lf 3441021) (lf 1099005866521034834) (lf 14161207443)) (node (lf 62125695672361) (lf 7600842277067709333544) (lf 62125695672361) (lf 62125695672361)) (node (lf 2007253) (lf 1098983323579875366) (lf 2007253) (lf 2007253)) (node (lf 13872528070710259515448) (lf 6936741465019331723284) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537361547) (lf 864774701002719248) (lf 10537361547) (lf 10537361547)) (node (lf 12953526455) (lf 954865381221548076) (lf 12953526455) (lf 12953526455)) (node (lf 1135028616763703452) (lf 1044912088490803208) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056879) (lf 1098968476816900132) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 936846584397054000) (lf 11208351879)) (node (lf 10773348923201055662114) (lf 756688305382555672) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5302181895) (lf 119859653066828) (lf 5302181895) (lf 5302181895)) (node (lf 1941613) (lf 8117504215927661133832) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3359067) (lf 8117504244514963456060) (lf 5301739535)) (node (lf 837765199679471754) (lf 105563585609756) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7583965263) (lf 76972189679628) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 8117396131735627300876) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312389) (lf 89619861962768) (lf 10537312389) (lf 10537312389)) (node (lf 16308986035) (lf 927847087629516840) (lf 16308986035) (lf 16308986035)) (node (lf 1761493) (lf 129755190755376) (lf 1761493) (lf 1761493)) (node (lf 16712016057) (lf 7674674278363839266836) (lf 16712016057) (lf 16712016057))) (node (node (lf 85835946946058649289785356) (lf 6715371526736136437776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115288604825) (lf 136347495530540) (lf 106115288604825) (lf 106115288604825)) (node (lf 942187) (lf 8707529810309797806088) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 1044943976207532068) (lf 1958079) (lf 1958079)))) (node (node (node (lf 84122371432581) (lf 3227955) (lf 990900775847247920) (lf 84122371432581)) (node (lf 100617059377319) (lf 1134990677302935576) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 1080983770222166106) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554573168874) (lf 6789068428839538032652) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 26939175854089) (lf 3309923) (lf 8707854103567829532742) (lf 26939175854089)) (node (lf 26941055082509) (lf 927847086824210460) (lf 26941055082509) (lf 26941055082509)) (node (lf 47834460741651) (lf 105013292957716) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104933028083) (lf 9002920912068589207564) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159239) (lf 131952334995500) (lf 12282159239) (lf 12282159239)) (node (lf 16443220117) (lf 9298086847040151207976) (lf 16443220117) (lf 16443220117)) (node (lf 138003542139083) (lf 990902975072010314) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084829) (lf 7748569341049868779540) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8117414157133615939724) (lf 963849490866208784) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7010609527555859234970) (lf 1080983764853276716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852564517) (lf 7674593206973476683784) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 1044956070835617828) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335443) (lf 3277077) (lf 9002947947960004640806) (lf 1335443)) (node (lf 1564823) (lf 1116998270368808976) (lf 1564823) (lf 1564823)) (node (lf 16980091037) (lf 1080959575597350958) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 127552476020744) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3244363) (lf 129757942218800) (lf 11476885643)) (node (lf 26940786647049) (lf 927825091357147160) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140365) (lf 8043744299713359953998) (lf 51132727140365) (lf 51132727140365)) (node (lf 1974385) (lf 6936723446222775697420) (lf 1974385) (lf 1974385))) (node (node (lf 936828446616682632) (lf 3375481) (lf 8707809073069113884752) (lf 936828446616682632)) (node (lf 855780147877691534) (lf 105564390916136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 127556167958564) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 6936714443421567451156) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715631349897) (lf 113260637044812) (lf 101715631349897) (lf 101715631349897)) (node (lf 135801968320663) (lf 1080959575597105196) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492372788973043788) (lf 134155989409908) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 141304224522429) (lf 7748398213060121411620) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1220741) (lf 3408159) (lf 8707709972986590625834) (lf 1220741)) (node (lf 303139) (lf 9150666003643397701648) (lf 303139) (lf 303139)) (node (lf 581699) (lf 954863182198439990) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 9002857859474782650376) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321394720907) (lf 3195219) (lf 1044949475107930168) (lf 86321394720907)) (node (lf 1044928033423917192) (lf 864783497901178908) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405666967695) (lf 846751503112175624) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464107210014928) (lf 936825693676109836) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 9003074078436385194076) (lf 7748434236364146507923)) (node (lf 11216124826914795126824) (lf 9150368779262130241576) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16443416725) (lf 945849386612178986) (lf 16443416725) (lf 16443416725)) (node (lf 136905775554793) (lf 828743699055116308) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111123) (lf 8855121781696298680336) (lf 14698111123) (lf 14698111123)) (node (lf 106115288719529) (lf 113262583201836) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810641) (lf 6124985639985762959368) (lf 1810641) (lf 1810641)) (node (lf 974959) (lf 7674674287159932289060) (lf 974959) (lf 974959)))) (node (node (node (lf 13356032135) (lf 3162411) (lf 936849882931986480) (lf 13356032135)) (node (lf 11342749829) (lf 9150341748868272947224) (lf 11342749829) (lf 11342749829)) (node (lf 98531217821735768159698950) (lf 954876383585796174) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129722466349) (lf 8707809033486695284744) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956875) (lf 3490139) (lf 9002956967253887303740) (lf 9731956875)) (node (lf 8633913991695749628042) (lf 963856087935975452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5436448785) (lf 945832893937762316) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 7305757406889440149516) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 89620667007004) (lf 1237015) (lf 1237015)) (node (lf 12685090995) (lf 1080969474960392232) (lf 12685090995) (lf 12685090995)) (node (lf 1761433) (lf 936846585403932722) (lf 1761433) (lf 1761433)) (node (lf 8255135803) (lf 9002839851673342902292) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663780156267462668) (lf 7600815242275805528080) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9150449853405433495704) (lf 981897974504865836) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1990885) (lf 6567779555349635563528) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 1044946175230820388) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 6198790635083801870468) (lf 3506487) (lf 990902974870536240) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 8855220865286147522584) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291179273090748661770) (lf 1135039060378615920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 8117234002149041668108) (lf 7584211051) (lf 7584211051))) (node (node (lf 44533509398537) (lf 3260781) (lf 9003074066341757288518) (lf 44533509398537)) (node (lf 59926672416781) (lf 1080969474155085852) (lf 59926672416781) (lf 59926672416781)) (node (lf 102157552558725185994768402) (lf 936830092729516052) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662549) (lf 8707800028486463782924) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253401) (lf 105564794544174) (lf 1253401) (lf 1253401)) (node (lf 1098981675118133396) (lf 9298113868637915480104) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1126020867820241098) (lf 990906280049344592) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68727329366077) (lf 9002947938064399990804) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270359) (lf 1134986279256424464) (lf 270359) (lf 270359)) (node (lf 9224227823600260169882) (lf 1135043453861691436) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241445) (lf 765686706665242632) (lf 15638241445) (lf 15638241445)) (node (lf 3293443) (lf 1099005863434027044) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155659) (lf 3244301) (lf 127554489286694) (lf 155659)) (node (lf 188431) (lf 8855220860888101011472) (lf 188431) (lf 188431)) (node (lf 68723570745373) (lf 7822257252446690033710) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547813) (lf 1044928581165465608) (lf 16443547813) (lf 16443547813))) (node (node (lf 756688309946753156) (lf 3506491) (lf 990906273405468720) (lf 756688309946753156)) (node (lf 8486285992611741450374) (lf 864793393237540888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119860593516682) (lf 1080977167783411788) (lf 119860593516682) (lf 119860593516682)) (node (lf 7449731119) (lf 6272631652368769122316) (lf 7449731119) (lf 7449731119))) (node (node (lf 82209907429036952849072136) (lf 3408241) (lf 1044950575827533898) (lf 82209907429036952849072136)) (node (lf 1433647) (lf 981870486714155036) (lf 1433647) (lf 1433647)) (node (lf 133605092925651) (lf 1098983322371915796) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664461525) (lf 9002956940865608237068) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330428900450345598996) (lf 1116988376039227438) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93696104730989123407855654) (lf 9298140890235679752232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 990907373118521426) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 1062977065341255700) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 909820588183650346) (lf 2483101701)) (node (lf 2214797329) (lf 981863889644388368) (lf 2214797329) (lf 2214797329)) (node (lf 1581247) (lf 9150539919346505515054) (lf 1581247) (lf 1581247)) (node (lf 136905372803301) (lf 7674674271766769500168) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 24740957888523) (lf 3457357) (lf 1099005864373551154) (lf 24740957888523)) (node (lf 92919941079177) (lf 1134990677303197720) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 9298239993616737894484) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 6789167508031340363788) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422724115) (lf 3506553) (lf 1062977069367787600) (lf 3422724115)) (node (lf 26941189365801) (lf 981877083783659560) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879316) (lf 860285396503117862) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 1044925283435839508) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 119857706909772) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 927841584031383596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 6272523563778688778248) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345131228) (lf 846766893926055972) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 8707800044979138199594) (lf 4764852231)) (node (lf 1368227) (lf 864776900562878488) (lf 1368227) (lf 1368227)) (node (lf 1736836) (lf 981890284366020666) (lf 1736836) (lf 1736836)) (node (lf 15906726091) (lf 9002902895471056437256) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771571798154) (lf 3391829) (lf 1044956072177795128) (lf 85771571798154)) (node (lf 32438747504683) (lf 8043537106642709839900) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071971074416656526) (lf 1098953083654496264) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1153054011597586640) (lf 1098955282677366796) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 63225878470707) (lf 9297978760649094119464) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134471) (lf 105015708942384) (lf 14430134471) (lf 14430134471)) (node (lf 141303956283625) (lf 990873288056373268) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 6420169578360718196752) (lf 1286173) (lf 1286173)) (node (lf 136901614297241) (lf 136352327729196) (lf 136901614297241) (lf 136901614297241)) (node (lf 1712289) (lf 6936642379230459625480) (lf 1712289) (lf 1712289)) (node (lf 2105583) (lf 7305757420083579682852) (lf 2105583) (lf 2105583)))) (node (node (node (lf 22541666230281) (lf 3359023) (lf 1098979471933243440) (lf 22541666230281)) (node (lf 30239321546759) (lf 83567984345112) (lf 30239321546759) (lf 30239321546759)) (node (lf 126458200121478) (lf 963886881375436884) (lf 126458200121478) (lf 126458200121478)) (node (lf 110016824868412175078228012) (lf 1062977064535949320) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13892706443) (lf 3293533) (lf 9003074060844199149628) (lf 13892706443)) (node (lf 33538124898341) (lf 864786796436111388) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448465) (lf 1062926485121654796) (lf 14027448465) (lf 14027448465)) (node (lf 66528306159701) (lf 8707709956493916209164) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838921751) (lf 105564391890984) (lf 5838921751) (lf 5838921751)) (node (lf 16443220147) (lf 963862685006004264) (lf 16443220147) (lf 16443220147)) (node (lf 1794139) (lf 945864786217418822) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 8707709960891962720276) (lf 16846315739) (lf 16846315739))) (node (node (lf 88521223348365) (lf 783705503087034384) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399648939) (lf 1080980466318344236) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 7674584199774221926408) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 1044949473765752868) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1204357) (lf 3408145) (lf 1044938478783528998) (lf 1204357)) (node (lf 1319063) (lf 864793392700669968) (lf 1319063) (lf 1319063)) (node (lf 139101174472891) (lf 954868685796442158) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577798375) (lf 828737101985349640) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033517067) (lf 3162439) (lf 990907372917112880) (lf 5033517067)) (node (lf 26940786663461) (lf 927847086555775000) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132727140427) (lf 1135023662652096588) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194287) (lf 7305649320498383061004) (lf 16175194287) (lf 16175194287))) (node (node (lf 114908697059465) (lf 3506545) (lf 8707854105766852788298) (lf 114908697059465)) (node (lf 91277957943850287122169894) (lf 8855364982673246896156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 133604958691475) (lf 105014366699556) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147495) (lf 1062977064804384780) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893333) (lf 102265520750650) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957927) (lf 819750793317302316) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605901) (lf 1098993765584724050) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245757) (lf 8117315080136474017828) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 127554757722154) (lf 9463472261)) (node (lf 1319069) (lf 7896134284241535614992) (lf 1319069) (lf 1319069)) (node (lf 106115557171361) (lf 9298239972726016966702) (lf 106115557171361) (lf 106115557171361)) (node (lf 1117024664621465828) (lf 8707691939896383438856) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42334217805837) (lf 3408207) (lf 7674755362948341383224) (lf 42334217805837)) (node (lf 128104447402121) (lf 8855392002071987912728) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 666607515869544456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192107241) (lf 1044928581433901068) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 3375485) (lf 8707854110164899299410) (lf 10134659219)) (node (lf 62125695688745) (lf 6862972514117985091624) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916693) (lf 990896932522786854) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 6789149498030877360148) (lf 2039929) (lf 2039929))) (node (node (lf 6107127819) (lf 684626311150501904) (lf 6107127819) (lf 6107127819)) (node (lf 66524279136281) (lf 1116992771199516716) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353237) (lf 7674476113383164837896) (lf 16980353237) (lf 16980353237)) (node (lf 9335178535360133824700) (lf 990882084149395492) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 1099005863836680234) (lf 10134560903)) (node (lf 24741763391493) (lf 6420223625954293252120) (lf 24741763391493) (lf 24741763391493)) (node (lf 1630279) (lf 113262583201868) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 8707773004689676255240) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973579) (lf 3473751) (lf 1099005864776204344) (lf 1140973579)) (node (lf 90068884532266470469812234) (lf 783712100156801052) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465229) (lf 738667311078342668) (lf 5436465229) (lf 5436465229)) (node (lf 7718199347) (lf 7453313345080875483148) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537345173) (lf 89619861700624) (lf 10537345173) (lf 10537345173)) (node (lf 12282388627) (lf 9150422822457658785832) (lf 12282388627) (lf 12282388627)) (node (lf 14430036119) (lf 115461539381296) (lf 14430036119) (lf 14430036119)) (node (lf 17249018089) (lf 6936804515414115024916) (lf 17249018089) (lf 17249018089))) (node (node (lf 51129237020685) (lf 8855139796094808195088) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416524441) (lf 117653516156972) (lf 12416524441) (lf 12416524441)) (node (lf 942181) (lf 7748299118475156291592) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 8117414159328276348964) (lf 2056383) (lf 2056383)))) (node (node (node (lf 84122371432583) (lf 3211569) (lf 1098981670956531760) (lf 84122371432583)) (node (lf 88858040197222780681601030) (lf 981868287690637336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 180325276237832) (lf 981902379396579414) (lf 180325276237832) (lf 180325276237832)) (node (lf 1135039063399416036) (lf 6272559594774731063308) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 7600842263877932630150) (lf 3162467) (lf 9002947965552190685254) (lf 7600842263877932630150)) (node (lf 59927477723179) (lf 864793393505976348) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 738671709124853780) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316500) (lf 7748542315054057996300) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429659287) (lf 95668450738220) (lf 14429659287) (lf 14429659287)) (node (lf 12416491669) (lf 8043708250025619996712) (lf 12416491669) (lf 12416491669)) (node (lf 104576584825607806998102042) (lf 936859779543466058) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846119099) (lf 1044946174157078548) (lf 16846119099) (lf 16846119099))) (node (node (lf 6936696433977169445004) (lf 79169937834000) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 102816351084699) (lf 1080981565829988396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 9002749773083725561864) (lf 1876069) (lf 1876069)) (node (lf 2105585) (lf 1044950573277397028) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 8117504232420335550502) (lf 1335431)) (node (lf 1269903) (lf 963875883037933584) (lf 1269903) (lf 1269903)) (node (lf 12953559197) (lf 1116998272382074926) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 936823494652854280) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3490121) (lf 127558113525808) (lf 13624254603)) (node (lf 26940786663433) (lf 1080969473886650392) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132458688525) (lf 1117024657037197388) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 1044925282898968588) (lf 16040911023) (lf 16040911023))) (node (node (lf 114909770817673) (lf 3309941) (lf 9003074068540780544074) (lf 114909770817673)) (node (lf 131403384971431) (lf 783718697226567720) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771796639890) (lf 936838888822538276) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7986798679) (lf 6272631656766815633428) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 131954281570416) (lf 10805780629) (lf 10805780629)) (node (lf 135802102669463) (lf 927837185984806956) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995575837) (lf 1098999263142862940) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719085) (lf 6789167521225479897124) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 8707691958588081111082) (lf 10000375941)) (node (lf 12953329809) (lf 8043744265628499492880) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595545760) (lf 1080969475899916342) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117024664621465768) (lf 8117414143935113560072) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 81000834017453136398098442) (lf 3539279) (lf 8707773031077955321912) (lf 81000834017453136398098442)) (node (lf 128105521160329) (lf 9298239960631389061144) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858300559) (lf 738665112055087112) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057856721) (lf 828739301008605196) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013756563) (lf 3473789) (lf 9003074072938827055186) (lf 12013756563)) (node (lf 62125695672337) (lf 7822203205952626606120) (lf 62125695672337) (lf 62125695672337)) (node (lf 1745045) (lf 105014769352746) (lf 1745045) (lf 1745045)) (node (lf 13872528070710259515448) (lf 8117333085738890510356) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550643867) (lf 684626313297985552) (lf 12550643867) (lf 12550643867)) (node (lf 12416639145) (lf 1080966172666970156) (lf 12416639145) (lf 12416639145)) (node (lf 778331) (lf 8707493781512778776584) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 1044932981091090468) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 127555294609456) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 7822176175558769311768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6912925767) (lf 131954281152588) (lf 6912925767) (lf 6912925767)) (node (lf 62129722662957) (lf 1044949471886704648) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 3154239499) (lf 3391835) (lf 1044949475376365628) (lf 3154239499)) (node (lf 1053944579064422562) (lf 85767007600668) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5436465169) (lf 891817738975625228) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 1044936278015410188) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295474325) (lf 783715955561054232) (lf 14295474325) (lf 14295474325)) (node (lf 102816619585683) (lf 954868685393788968) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711868629) (lf 134153237332016) (lf 16711868629) (lf 16711868629)) (node (lf 9445854497302812360888) (lf 8117396136133673811988) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127537679366701088780) (lf 6862945479326081286160) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 136902151184553) (lf 138546787221548) (lf 136902151184553) (lf 136902151184553)) (node (lf 106994141370981130044981282) (lf 9002677715489687502856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058960071049406) (lf 7674755351953225105444) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 92918464454789) (lf 3359031) (lf 127556636950576) (lf 92918464454789)) (node (lf 96218610196615) (lf 864786796167675928) (lf 96218610196615) (lf 96218610196615)) (node (lf 50032947060747) (lf 1117012567241195610) (lf 50032947060747) (lf 50032947060747)) (node (lf 138554371817700) (lf 6936642381429482881036) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 26939175837705) (lf 3342691) (lf 9003002008747719229510) (lf 26939175837705)) (node (lf 59926672416805) (lf 954868684588482588) (lf 59926672416805) (lf 59926672416805)) (node (lf 63228026216531) (lf 891817739512496148) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114419) (lf 7748569336651822268428) (lf 16712114419) (lf 16712114419))) (node (node (lf 14429642887) (lf 138549404860460) (lf 14429642887) (lf 14429642887)) (node (lf 846777896962130068) (lf 8043735271623384268840) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 138003407855819) (lf 127556905590858) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558125) (lf 8117504222524730900500) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8117414155484147122316) (lf 981863889644126224) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150620029098) (lf 1117012562409111596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15906709733) (lf 1044926382142177288) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 8707854084876131860516) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 729663413244969092) (lf 3293461) (lf 1044956070969835558) (lf 729663413244969092)) (node (lf 1564815) (lf 1135012668878323728) (lf 1564815) (lf 1564815)) (node (lf 1135012671898730652) (lf 1116988373153185838) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9076870068535266164902) (lf 1062924286098276360) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624369291) (lf 3260747) (lf 134155988795440) (lf 13624369291)) (node (lf 31338833158153) (lf 954846689524023320) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 8855401038958056620110) (lf 59928820162573) (lf 59928820162573)) (node (lf 70926084186161) (lf 1044926382410612748) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 936836693155233932) (lf 3408249) (lf 9002956978249003581520) (lf 936836693155233932)) (node (lf 1071961176664260774) (lf 92364077367336) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 127554355453988) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130775) (lf 7453223277486374420500) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805780617) (lf 116553870311459) (lf 10805780617) (lf 10805780617)) (node (lf 7010591510958326464662) (lf 1116988373152940076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839352759550854397980) (lf 134155988795487) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 139104664527069) (lf 8117333094534983532580) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1351813) (lf 3440927) (lf 7674755355251759988778) (lf 1351813)) (node (lf 319523) (lf 9298239956233342550032) (lf 319523) (lf 319523)) (node (lf 614467) (lf 1116992771199696950) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 7453376393276635529224) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720901) (lf 3227987) (lf 8707800052675719594040) (lf 86321394720901)) (node (lf 8560118005452542083208) (lf 756690504405811228) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 131405532717255) (lf 909832137216704520) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 945832893065068556) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 3383707) (lf 1099008067020685420) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 9297942731852075089960) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 127556168007722) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 846758097833033748) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550627467) (lf 9150269686876188377104) (lf 12550627467) (lf 12550627467)) (node (lf 106115288719513) (lf 116561118134316) (lf 106115288719513) (lf 106115288719513)) (node (lf 2105565) (lf 6272559592575707807752) (lf 2105565) (lf 2105565)) (node (lf 909407) (lf 8117396144929766834212) (lf 909407) (lf 909407)))) (node (node (node (lf 1122313) (lf 3195179) (lf 945857082320945200) (lf 1122313)) (node (lf 15369314469) (lf 9297915701458217795608) (lf 15369314469) (lf 15369314469)) (node (lf 118211393151111) (lf 981897981350068302) (lf 118211393151111) (lf 118211393151111)) (node (lf 68726792233005) (lf 9002956938666584981512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956871) (lf 3539291) (lf 1044956072446230588) (lf 9731956871)) (node (lf 26941055131685) (lf 1080949679992438812) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418129) (lf 990868890009985036) (lf 62127843418129) (lf 62127843418129)) (node (lf 16846315699) (lf 7453331359479384997900) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910023) (lf 783715955829489692) (lf 1677910023) (lf 1677910023)) (node (lf 12416606373) (lf 1116998271979421736) (lf 12416606373) (lf 12416606373)) (node (lf 2040021) (lf 127556168073266) (lf 2040021) (lf 2040021)) (node (lf 16980599027) (lf 7453331363877431509012) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736230924) (lf 8043537100045640073232) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 1080977167783411756) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 6789140484234552836104) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 8707773020082839044132) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 684626317392527492) (lf 3178809) (lf 127556905418800) (lf 684626317392527492)) (node (lf 100617059360903) (lf 9297942723055982067736) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233316286277107722) (lf 1135043458425127032) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211047) (lf 1044916486805815308) (lf 7584211047) (lf 7584211047))) (node (node (lf 82208726765350394861289480) (lf 3309933) (lf 7748569370736682729546) (lf 82208726765350394861289480)) (node (lf 33538124849165) (lf 1135012669683630108) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438002440724053245970) (lf 990873288258060308) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028069) (lf 9002947933666353479692) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13745439023113) (lf 95668450983982) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098981675520786580) (lf 8043744278822639026216) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 990912328639266970) (lf 990906273606893648) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727329235005) (lf 1044950572203655188) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270351) (lf 864786795630805008) (lf 270351) (lf 270351)) (node (lf 1548349) (lf 864791195690647598) (lf 1548349) (lf 1548349)) (node (lf 16443613413) (lf 6567806576947399835656) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 9003074047650059616292) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 1062940778772693030) (lf 77978150488493595035746308)) (node (lf 778255) (lf 9297942718657935556624) (lf 778255) (lf 778255)) (node (lf 1423171021246398492) (lf 8855274920576303972398) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1876133) (lf 8707628889501600137224) (lf 1876133) (lf 1876133))) (node (node (lf 1138699) (lf 3178813) (lf 127557308121136) (lf 1138699)) (node (lf 8486322021408760414342) (lf 837753098675372056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128656686538890) (lf 963886874261880908) (lf 128656686538890) (lf 128656686538890)) (node (lf 16175194347) (lf 738667307924226060) (lf 16175194347) (lf 16175194347))) (node (node (lf 82209907429036952849055752) (lf 3441009) (lf 8707809069770579001418) (lf 82209907429036952849055752)) (node (lf 26941189349415) (lf 1080949679992700956) (lf 26941189349415) (lf 26941189349415)) (node (lf 118211795902611) (lf 1098959680724262932) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549861) (lf 1044956069225005068) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428896601853558792) (lf 1135002774548742190) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 9150666016837537234984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294605) (lf 127557443248210) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672121417788) (lf 1099005862360285204) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3473689) (lf 936842186350526506) (lf 1409392645)) (node (lf 10805813401) (lf 1080943082922934288) (lf 10805813401) (lf 10805813401)) (node (lf 1564859) (lf 9298113871936450363438) (lf 1564859) (lf 1564859)) (node (lf 132506789388457) (lf 7748461248061741924360) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 24740957921293) (lf 3490125) (lf 8117414170323392626744) (lf 24740957921293)) (node (lf 128104447402149) (lf 7822347312344609701912) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523139655) (lf 8855419057754612645974) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991998988336) (lf 6936741460621285212172) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5570207763) (lf 3539321) (lf 1099005866386817104) (lf 5570207763)) (node (lf 26941189365777) (lf 1080956277062205480) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832804051) (lf 860288695038050342) (lf 14832804051) (lf 14832804051)) (node (lf 16577781943) (lf 8707601874500905631764) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946378251) (lf 131952334995532) (lf 1946378251) (lf 1946378251)) (node (lf 1515577) (lf 954863182198259756) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 630578717843881992) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131196) (lf 909817289648767012) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4765048839) (lf 3195173) (lf 1044956071238271018) (lf 4765048839)) (node (lf 1400995) (lf 702645109854011416) (lf 1400995) (lf 1400995)) (node (lf 1867908) (lf 1080969476168351802) (lf 1867908) (lf 1867908)) (node (lf 15906726059) (lf 7748542312855034740744) (lf 15906726059) (lf 15906726059))) (node (node (lf 85771370446980) (lf 3359063) (lf 8707854095871248138296) (lf 85771370446980)) (node (lf 32438613270539) (lf 8855193845887406506012) (lf 32438613270539) (lf 32438613270539)) (node (lf 1071971074416623758) (lf 860268902083624972) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1990771) (lf 8707664920497642422284) (lf 1990771) (lf 1990771))) (node (node (lf 10268876947) (lf 3539327) (lf 10268876947) (lf 10268876947)) (node (lf 11289920813158002606098) (lf 864793394311282728) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16577650899) (lf 105015977410608) (lf 16577650899) (lf 16577650899)) (node (lf 17249018101) (lf 127553281327124) (lf 17249018101) (lf 17249018101))) (node (node (lf 15944730714125) (lf 864776900026007568) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526441) (lf 138551351017516) (lf 12953526441) (lf 12953526441)) (node (lf 140752254009504) (lf 7305577260705321746440) (lf 140752254009504) (lf 140752254009504)) (node (lf 2105535) (lf 7453331372673524531236) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1677860873) (lf 3408175) (lf 990895278289027120) (lf 1677860873)) (node (lf 56628540153895) (lf 927825091356885016) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035945575865442438) (lf 1080980471687282772) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 110016824881924623227781164) (lf 1099005861554978824) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11745222791) (lf 3342685) (lf 7674755370644922777670) (lf 11745222791)) (node (lf 24741897609229) (lf 783712102170083356) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595473) (lf 1062926485121916940) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867093) (lf 9002857861673805905932) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268893331) (lf 927833893154439208) (lf 10268893331) (lf 10268893331)) (node (lf 12685090981) (lf 1080956277062467624) (lf 12685090981) (lf 12685090981)) (node (lf 51133398278219) (lf 990900782491205702) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 7674737328758622568468) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638221) (lf 819734300642869264) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399648923) (lf 1117009263874179116) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 8117306057544056471560) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 8707800041680603316260) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1335429) (lf 3440913) (lf 8707709970787567370278) (lf 1335429)) (node (lf 1319055) (lf 105562780565520) (lf 1319055) (lf 1319055)) (node (lf 12685107357) (lf 963875885051199534) (lf 12685107357) (lf 12685107357)) (node (lf 15638257863) (lf 846751500763267080) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3375433) (lf 127557442355248) (lf 9597722763)) (node (lf 31338833174565) (lf 954868684320047128) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162635) (lf 981902372551442508) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943823) (lf 7674584201973245181964) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417976457) (lf 3539313) (lf 9003002010946742485066) (lf 88520417976457)) (node (lf 91277957943850287122169870) (lf 8855392004271011168284) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361377491) (lf 860288694903832612) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 1099005861823414284) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715094462601) (lf 12885524515) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669491) (lf 837765192095219756) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398229021) (lf 127558114336860) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067180253) (lf 1044926384021225508) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 1062942977795948586) (lf 10000343173)) (node (lf 10805780625) (lf 8855364976076177129488) (lf 10805780625) (lf 10805780625)) (node (lf 141300197728441) (lf 864793395250806838) (lf 141300197728441) (lf 141300197728441)) (node (lf 9150666052579048063144) (lf 9002839845076273135624) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 80999653353768227677749252) (lf 3440975) (lf 7748542339243313807416) (lf 80999653353768227677749252)) (node (lf 101716168319113) (lf 9150539907251877609496) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644899552838074382) (lf 666607518017028104) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192107217) (lf 8707628891700623392780) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403094675) (lf 3391869) (lf 9003002015344788996178) (lf 10403094675)) (node (lf 62125695688721) (lf 864786797241417768) (lf 62125695688721) (lf 62125695688721)) (node (lf 1810645) (lf 127556167974950) (lf 1810645) (lf 1810645)) (node (lf 66528440393785) (lf 9002758786880050085908) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6107389979) (lf 6420151563962208682000) (lf 6107389979) (lf 6107389979)) (node (lf 66524279021593) (lf 1135007169977434156) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832803997) (lf 7748263089678137262088) (lf 14832803997) (lf 14832803997)) (node (lf 9445872510601273245884) (lf 127554355068964) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 9003074050948594499626) (lf 11208302727)) (node (lf 55528357437477) (lf 6715371531134182948888) (lf 55528357437477) (lf 55528357437477)) (node (lf 5839118407) (lf 116561118134348) (lf 5839118407) (lf 5839118407)) (node (lf 16846250155) (lf 9002920909869565952008) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 3490135) (lf 9003074058645175894072) (lf 1140973575)) (node (lf 102816082649227) (lf 819740897712635932) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434573) (lf 860278797688422412) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577896691) (lf 7674674273965792755724) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876933) (lf 783715955024183312) (lf 10268876933) (lf 10268876933)) (node (lf 16308953267) (lf 9297996775047603634216) (lf 16308953267) (lf 16308953267)) (node (lf 16577650839) (lf 15570821168) (lf 16577650839) (lf 16577650839)) (node (lf 141303956185273) (lf 7305739396888977145876) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569877) (lf 756683905188560912) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622825) (lf 119852807847980) (lf 16711622825) (lf 16711622825)) (node (lf 876647) (lf 8117233999950018412552) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 1044938478649311268) (lf 2023663) (lf 2023663)))) (node (node (node (lf 92918464454791) (lf 3244337) (lf 936857579513495600) (lf 92918464454791)) (node (lf 88859811084653856798556166) (lf 1080947480969183256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 22012362760) (lf 1080981571198910550) (lf 22012362760) (lf 22012362760)) (node (lf 1135039063399416036) (lf 666609713886167052) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1187857) (lf 3228003) (lf 1044950575559098438) (lf 1187857)) (node (lf 59926403964941) (lf 837755297698627612) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 860278798225293332) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936101522781798484) (lf 1044946173620207628) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159251) (lf 12886237228) (lf 12282159251) (lf 12282159251)) (node (lf 12684927125) (lf 8855364989270316662824) (lf 12684927125) (lf 12684927125)) (node (lf 121510733439179) (lf 945866978798223434) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 8707773011286746021908) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117288054694580748428) (lf 927820693310373904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138001260109995) (lf 1117010363385823276) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 6272640657369000624136) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 8707809048879858073636) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204363) (lf 3178773) (lf 1044949473899970598) (lf 1204363)) (node (lf 1564827) (lf 981890281547448336) (lf 1564827) (lf 1564827)) (node (lf 16980123837) (lf 1135012670891589678) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 945830694041813000) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3539273) (lf 1062970465587003440) (lf 11476787339)) (node (lf 31338833174537) (lf 1116998270905679896) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710733) (lf 1135039055815114828) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040714415) (lf 8707601870102859120652) (lf 16040714415) (lf 16040714415))) (node (node (lf 720655664502898824) (lf 3342709) (lf 8117513262709334491216) (lf 720655664502898824)) (node (lf 131403384971407) (lf 819747494782402600) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970819895442) (lf 990896932388569124) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 7986667575) (lf 738671705970737172) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268876937) (lf 136352328081528) (lf 10268876937) (lf 10268876937)) (node (lf 100617327796375) (lf 954858784151683116) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 129757942898796) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653533) (lf 6936741473815424745508) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074117765) (lf 3522845) (lf 9002839863767970807850) (lf 11074117765)) (node (lf 1319057) (lf 8855401004873196158992) (lf 1319057) (lf 1319057)) (node (lf 1153027620231151776) (lf 1116998272918945846) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1117024664621449384) (lf 1044938476770263048) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 81000834017453136196747268) (lf 3211601) (lf 9002920936257845018680) (lf 81000834017453136196747268)) (node (lf 828755251310133384) (lf 756690502258327580) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405666967751) (lf 860278797419986952) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419347153) (lf 846753699786522636) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14161240211) (lf 3506557) (lf 1062977070173093980) (lf 14161240211)) (node (lf 62125695639569) (lf 7895990182247599030312) (lf 62125695639569) (lf 62125695639569)) (node (lf 16443482325) (lf 909832139498405930) (lf 16443482325) (lf 16443482325)) (node (lf 1693423836756623416) (lf 8707628896098669903892) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14698127515) (lf 7600743184681767469072) (lf 14698127515) (lf 14698127515)) (node (lf 12416639129) (lf 1135009369000722476) (lf 12416639129) (lf 12416639129)) (node (lf 778327) (lf 9002641686692668473352) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 6936804524210208047140) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208417415) (lf 3424553) (lf 1098976173398310960) (lf 11208417415)) (node (lf 10773348921001831055364) (lf 8043537104443686584344) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5839052807) (lf 136352327729228) (lf 5839052807) (lf 5839052807)) (node (lf 68727060930637) (lf 8117513223126915891208) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3154239495) (lf 3440987) (lf 8707800054874742849596) (lf 3154239495)) (node (lf 1053937981793255562) (lf 927827290380140572) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434513) (lf 936825694683004940) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880275) (lf 8707691942095406694412) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408773) (lf 105564056256536) (lf 14295408773) (lf 14295408773)) (node (lf 133603213598867) (lf 963875884648546344) (lf 133603213598867) (lf 133603213598867)) (node (lf 14430150809) (lf 134148203995184) (lf 14430150809) (lf 14430150809)) (node (lf 8389615707) (lf 1044936278552281108) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 864783497095872528) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136902151184537) (lf 954876376337989676) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892581) (lf 6272631650169745866760) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 7748542328248197529636) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92919001325701) (lf 3424567) (lf 1062958370958917680) (lf 92919001325701)) (node (lf 127005338443943) (lf 783709903146827800) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233317385855918146) (lf 1135026965750710362) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 138554573168868) (lf 7674512144379207122956) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 44531361882121) (lf 3178861) (lf 1062977068696698950) (lf 44531361882121)) (node (lf 33538393350157) (lf 963875883843239964) (lf 33538393350157) (lf 33538393350157)) (node (lf 50033618214931) (lf 909832138022010900) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664576213) (lf 8117504218126684389388) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429905047) (lf 819750800632234030) (lf 14429905047) (lf 14429905047)) (node (lf 1098981675520901284) (lf 8855392010868080934952) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 138003407855771) (lf 1098989367538212938) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558077) (lf 1044949472692011028) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 8117414157133615890572) (lf 1080943082922672144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227824150620029082) (lf 1117024657037197356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443580645) (lf 8707610875103090622472) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 9003001990056021557284) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1089541) (lf 3326229) (lf 1062977066549215270) (lf 1089541)) (node (lf 855771900466610318) (lf 927820693310636048) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 516155) (lf 7822347324439237607470) (lf 516155) (lf 516155)) (node (lf 136905372803303) (lf 1098953083654111240) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624500363) (lf 3342667) (lf 1099008059235991600) (lf 13624500363)) (node (lf 31339370061833) (lf 963853888912982040) (lf 31339370061833) (lf 31339370061833)) (node (lf 59929625468941) (lf 9298122896727891165262) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722499121) (lf 8707610877302113878028) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 936836693155233928) (lf 3424633) (lf 1044956073788407888) (lf 936836693155233928)) (node (lf 1071961176664260750) (lf 927833887449907240) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995624981) (lf 1098968476817285156) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 7674584206371291693076) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458905) (lf 116559171977292) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925158) (lf 1135002771930857516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492372788570325020) (lf 1099008059235991647) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 139104664527037) (lf 1044928583044513828) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3473695) (lf 1044946175633473578) (lf 1105927)) (node (lf 352291) (lf 6198808653873847435288) (lf 352291) (lf 352291)) (node (lf 680003) (lf 8855392018564662329398) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 8117459179931387346952) (lf 7181262891) (lf 7181262891))) (node (node (lf 702640716170477700) (lf 3277139) (lf 8117513249515194957880) (lf 702640716170477700)) (node (lf 1044936279962468488) (lf 7600815248872875294748) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 113813078204559) (lf 990866690986729480) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085498367919587536) (lf 990868890009862156) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46731190542357) (lf 3408255) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914660876304) (lf 864791195287994408) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12617996332616565440534) (lf 127554758107178) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130793) (lf 909808493555744788) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698111115) (lf 9297843639466133225488) (lf 14698111115) (lf 14698111115)) (node (lf 136902151184567) (lf 117660629778476) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810593) (lf 666607514862911496) (lf 1810593) (lf 1810593)) (node (lf 115457138689183988937637950) (lf 1044936279626022948) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13745036271623) (lf 3244331) (lf 990893079265738800) (lf 13745036271623)) (node (lf 1026913085091496068) (lf 783709901133545496) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 126458200178887) (lf 1080977173152399438) (lf 126458200178887) (lf 126458200178887)) (node (lf 110016824881924623630630956) (lf 1044956068956569608) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745239183) (lf 3178845) (lf 8707854098070271393852) (lf 11745239183)) (node (lf 33538393350187) (lf 1116978477548273692) (lf 33538393350187) (lf 33538393350187)) (node (lf 7583965201) (lf 990896930777956364) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 7674692288364302270476) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 89620667269148) (lf 3691192343) (lf 3691192343)) (node (lf 12416606357) (lf 1135012670488936488) (lf 12416606357) (lf 12416606357)) (node (lf 1745049) (lf 936852082962071612) (lf 1745049) (lf 1745049)) (node (lf 16980599019) (lf 7674692292762348781588) (lf 16980599019) (lf 16980599019))) (node (node (lf 86322065875085) (lf 8855193839290336739344) (lf 86322065875085) (lf 86322065875085)) (node (lf 32439015923739) (lf 1117005965339246636) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 6936714436824497684488) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 9002920925262728740900) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 756683911430455428) (lf 3359035) (lf 1062960569982206000) (lf 756683911430455428)) (node (lf 127005875364007) (lf 864791194214252568) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 954876376337989708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 8707529812508821061644) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907356971112272592904) (lf 3342701) (lf 1044949476315889738) (lf 82209907356971112272592904)) (node (lf 59927477723173) (lf 927827290380402716) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020455122562727954) (lf 127556167827476) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980582645) (lf 8117513225325939146764) (lf 16980582645) (lf 16980582645))) (node (node (lf 31337759285257) (lf 954858789453594670) (lf 31337759285257) (lf 31337759285257)) (node (lf 1499191) (lf 9150548923247225389096) (lf 1499191) (lf 1499191)) (node (lf 1126020867820241050) (lf 127557308244048) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68726792364093) (lf 1044956069761875988) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778273) (lf 783705505100316688) (lf 778273) (lf 778273)) (node (lf 33539064438813) (lf 7822239238048180518958) (lf 33539064438813) (lf 33539064438813)) (node (lf 1941733) (lf 6789167505832317108232) (lf 1941733) (lf 1941733)) (node (lf 3408135) (lf 6936741474914936373286) (lf 3408135) (lf 3408135)))))))
set_option maxRecDepth 524288 in
private def p35970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa1c30a831ea53f0c6c07380df00f520ee41d820890af248442b48cf91d6233a43bc92110ed4a76029821ea5371a3435e5299845e047a94bc22b086d4a5640e8914a52718643088754889717fc22552918cd219ac2f5528f8faa0c6410f528d84921d8c3ae8358a517039c071801ca51310a438f816b07414a1e7a2906703963afa942c331066628622d5c7610b561ea2941c243006249542eb80c8a503090c308920900120a1a93fc1a903ad49f60df927b81b6087a93cc1a90b6e49cc27788d311aa24f4498882d1192075c0fd8540a4ef17d43194837911620da93ac1d706060752939c1af0eb613bc2b452718ec60fd28f4d1e903a949be0198448a4db1844319526b8d121a1c2f55269885205ac1ce52678362007248fc921123d49969328a51075a2cfa932c3af075629fa930cc6718de13bc6394da1a4c249940e781d11b4149966e781cb1b61498e308862ea4c337146d581cd1c6948b6303922ca4bf1f0c3e487a4a4bb1b7c92e4c37986e2a5a92ec1390a290fde21383f6a4b7082c10981a290c718f404485d5059623d44448862986f2d741d48c36a4b3494c92a52578f8a19043d55255809e0a1a929c6190c2a1f521a3c241068d494611381a2a49f0be41818e86a49b1d8c1fb524b8fca10d2924c5eb0c821e9a923c02f032e0202922c60f08c5490e1228611050545de2128231082e10d2432d17710c94906068831087f3109c1fc523f884e1d8c1fc523d8ca2027c16c432188560c8291dc425045610c2176c2ed1d5e3a9c1718ee49d5f450416f8eae85db3a8c75b82ed1d8548e618e92378d2a1a442f542cd847e022416644398fe210e291ad2351c1a03dc75a523581f203ec6d45233847e02341665231824e00ac29091a5245f467c0a1481d91d2207245fc5f3047622fc45c89011252212c4888257075e1bb240fc889103d48b601e80c89cbb48b4291851f1cb948b672b85211cc548ae2ef85e10edd458630d9160a45317d430891f6a44f139407084c4a44b10943f882390869488e2db88ab116224f4485880b119a040c0fd8542a4431fc411c8436a43f1f6c3ab86570b1a1e1c353892f1262241290ec0df0239106620c921b8fca10da90cc6810cb21a9a90bc235086d47462f7802523a148562f7877b0cc9484e2f8863d047e02248dc82cb2423216c422520fa3ee1f7c3ea5003846e400a3a7c7410e9e1f52438c08d05950486494887082370484107811aa41b0cb44fe520b81c204621c3c421070d48262fd80c8a40f01540758466a40b0e348b05203806e0322900c095090947fe0db81b3090947f60b891fb803a06c410f51f9927a2192795cf1705223caa417c931105d47de3af91f58eba17aa8f9c2352007037c08f425f9f52400c1488e148193090c12f40c5818a002c0644285848a0a128f8c095090d45861229160a3df10943f583bf087147b63268487090600643b285eaa3d7109421c51e98406040a8c0c0eb2301479e04a8488a3cb1d94284857ea3c710841318681062208141c451e1806a04b400e51df8eb606bc1f051dd884e1dac34387d4a3b7109c3b687d4a3b300ec22351d7847210e20fbc0df046a045a0fac1f5041607da8eac1b90039474e34686c0a3a308ec17f8258a39f07142d951cd8ec61f528e5c1eb018d47263f087a4a38f23e442451c5918e24f441051c38ef2127c33251c18042127407b80b2a37f1e8c33951bd8bae118a8ddc7790a461bba8dcc23b00520c0412c41e5817e077c0f2821ea36f01340258009236646d61f4821e91f3246447c51b383ce043c05f51b18ef61bba3fcc7f912261bba8d7c72902ee0e828d6c69b09d5226644c8929108946ae0058446a3531acc35687d4a34f14840938144a34b17cc12c51a3887e1b2409384fea34305148cfc84b1037240440d473b8e761d143ea519d82c21c3c8cdc18923331cdc8cbc82911d624928cac68b0d81464e107820d06421f3c1d151918d1a0c828c7c42102be1c441c48737231b21d449e891aa3171d842bf5189a3120bd41798db4a313368c17d8dea810b024c05f4083810a002404146c58c5a199e39f874d0fa9198e33385cb0cc51afe35f87c50d89461e31d84930cc94616328809f090d04b6097812d043d460e2fc85ff1ff1460634b84c4a2ff10ac18f47af8d2e13223d6c7ad0f821eba8bec16b076e068a8bdd167043d45e63df86a9127645de49e8902911b24a444c47f58fea22328bac16b043d229648588a490b724a442d416d82da087a8b9c7f9117d45c629a8444a2df181c223516d8cca226449488f68a77180c29d516b8bf2111a29dc53b08910c6e215831a90a7214c495885c90e714d4224485f8c0e17e474a485192522142408c8730cef246442f4175921620420b8c17102ea0072339c6770bb219ca8b4c17302de00728b3c16902ce007221bc425086d45960db857ea2c71b042fa86c2a2c3016c143515f881608ac21b515d90fe24f4496515b80de01d400e5159814e03f28abd1551d460c04817515585ea0bcc16e8eaea2a73a1c7d882ef1f254546122831305a5453e7fe8fb305f63a628a6c30105ea3b128a5c69f219545260d981b70911095611d8254a28f014c02b821ea28b00e42255143a286451401080251cd545168a18db9005236828a1c023004e00ac6d1514186060be41768ea2a27f0bb417c82ff1f25) (ReplayFast.packedGroup 6 0x1d6449c81d8a6cf2094400536584e60c8410c83a2a57f03ac95f53638ff62182995c22d26554d8604f82d6a67f109c99f535f842a047a9aec03308894d6e0db85a503e54d660e083f6a5db1f8c97653578fde485a9aac1b10366456a9a9c13d03094cb60d4932ca6a306c40d9801ca65b100c996534f82be062290dc235243522a640a88a8a69b205444b534b8f76150a9a4c0690d4a48a408352b582ea20f2456c8d5115923fe03492b49013202447f53478fc61d8c3d553458e421f529a1c47326831a14255533f8ece0fdc36cc6d90fa94cf6115933b8fde10da99cc76b07f14cde3b085a30f554cd63f9884504b14cce448846ca6631f2c1fc532f83524cb63ac83e2a6571fb42e353298c8e0b52993c60308913aa61798ea8a64b0ab40d15323858a0f8a990c8cb0a854c7e3f8930ca63b019c082531b8072111298cc31b06421a4416c5317904a203a98ac079045e4c1c989c21903454c463ad84730ad54c3e06c84aca61b08c41e991eaa61704fc0c25309889e1c5c0b28542a60f01e4982c22f022d4c0e0b583a0a6033a3c75482dd1d754bfe01a80c086af1d9c0dc835707f54b9e32b87db0b3206ac3ab84730f0e4b9c2b552fd906220940c249398f0e20de41b8938a5f706bc3ad83e2a5f30d541ce52f782d60e8a97ac04f05094bce3088284a5e317fc22152ef8342020a976c22d0b62171a975c1b70b014ba630d8464a5cf225449b52e58be20c048dc8665a38e1992971c1c10eda1602355c18310562372352c6ab0f661a92970c0df22fd4b7e0e68f46a5bb037c96052db82ea041296cc095018d4b5e41a81d8a5ab19fc22784aca5a720bc41152d1906220cc412817501fa08140c152cf899a439e239844f21cd4b36227846ca597499403f52c983561d5c963c4ef0ad14b169148104a58722ac40552c18d1a45fa95fc69722fd4af62a98464a5771a1418852b990b2243a95bc5f908854ad608292290d514ace0ec92b1820e05d441952af8eae15a2956c42508714a3e0b08184a4f303440825273845647aa932c04b009a087a92cc7fb107d493e2fa862ea48308c48f55239841223ca918c1030d4e48a640a890ea4331a2c2635213802201ea906c0d30209478e6d38e1d05de37ea8ebc68d0639470e49991bb904a06228dbc42b251d46ce2c5927883cb00d40f24863847e218a8d2c011236d0c7e122831ea32710ac91c518f848a49628acc32d23c53abe17b8eae986f1f6c90c49478bde46ea4a2c5f32361250e2f791c292830eb48c7493f8446456249ec5b524e524c617f924e925f108c920492ba4ca30da494c337241924861229228923308ec918490b8602484a438c63f10e123ae108919291d31fb48eb48db80564692445c02d2365094611d8250861f108c18742cb847e0b2a23fc43d08fd0e26210838884e308f4138426f847a09ba136c23d04d90c4621183108617108c185447b887a11ea1c5c42107150e162108384861b108c18642578476095a129c23b04a5096611d8258869309041a444fd887e13f222dc43b08b513e621f84f88a0310fc28044fb887e13ea2b5c5b50ad512ae2dc84aa9073222c41c486b911621aa42cc88b10b120ae445882a902b222c40a420991d6082241ac8eb1069229e47588a6916723ac459489591d6236a409c8eb102522264758894905323ac41440079112001a427c889109d202644488088ff723a43fd48e591d22392403c8e9100d230647488c08ffb242c3fe490992162422458c90b1161224e485889291972484465489192422242489c931125d235649888d4918b24c446248a39262228a440c931110123be49e88ee8fff24f43ff48d3927a234a463c93d118d22ae49e88aa90ff24f443f4875927a21d2480c9011225238e48088e291c32464470489b9232226a437c91910dd201648c8804916f24ac45b486d925621b2421c92910851fce49487f2917324a445c47bf92861efa49dc9470f7d23d649f87be91e725143df48f192821efa477c93b0f7d175647885d491db23bc2ea484391da1752420c8f50ba920fe47985d484132104104483d907e082241cc8430411200641e82088fff20e410440498ffe01223fec8010091001e3fe80068ff71fec00347f78fee001a3f9c7f3000d4aae01d853908910f8620f83e087c7107c1f1456d8b6a15b22b4c5b50ad115062db85408a7f16dc29f45438b6e150a257c5b9095d12a62dc84a8895b16e42564479887a11e223ec43d08f911de21e847689ff10fc27f5283854a4a0a940c2a7250149c62139270a49710949254439847210e292bc7cb24ad49561229254a49b109c9265177879245da902c61b240948ce31f9232a55308d490e51b98be246e2953c0512379477e20f91dea32310ac8c852a58072111a439c5f910e5460e3039182a2e300ec8b8431d88560c72191c42b06450b4e12382d285af091c16b42d5848e0b521cfc429073d0e8e21483a2874b10a41d243fb884e0fea1fac42707e90fce21383f2850f09141434283848a0a0a144c24505110b6612382d8a2a3025c8a84281848a0a021cec42907390e8621483a0a2bf109c8af435984920d6216dc24705b510ce2128432886b109421a4431884a10c2944c3c5251148f6123923c883308ac20c51af885246ba951c03922d514ee01d853aa543047c0298284904b2484412431f8502)) (q (ReplayFast.packedGroup 6 0x111a6b1c3e1246535662dc80d904113446a22842908560024005800d003e00ec019803d00720a04144828b0bbe17843088d1119c134de25280ef23593446213842906b210ac16d9449091232f424a852f1b1d33de460884c997b33dc6b18d37197a34446ac843b047e0b9c0448043024a506ca30c7fb1099514629785c6a8931f3410b85290a5e15faa22c429085650be30d805b051145162ef8011051134ce2f88259238e461a698c011018114e601d8539088934be422884d1092223440388f908f602cc26b86609a5b15142324d298116213440380b69a4b01442324d21811602da684c603088533be3d181eb0839333e297931a996f180c667479d88062ec23bbcd2f288a34243bb8d21288a3424a249443285d1dde67794451a1204f43bb85f30be234cc6988cb70f3a34946948211042e07bc01c94509a5310942998af48f3b511468487770be634cc2f68cef0f3a34a46968d2b8a6e110a694c1c5084e10940e7841d1a511e76a228d090be234c42f98d330f3a1e7c69681cf1a5132de28d87770bda110a617c41b15a51dde6178777196e34ca369c6d30e1532de28d85f7088530be3bb8d33288a3424677802b04b2213440e8c2f028a32dc692c531084a2ef2667c537228932de6778d2d039a333a617c127024a34aca2f8d248eef51146848cef005609644258901109a20744228121196e1ddc69281250d960d1c6938c2f0ddd349e28d92b6985f5114684802b0dda30bc0a14d238d9600ac12c8845024204941a3884b1202148448c86ef0dda30be3ec89408eef51146848cef005609644258901109a20742138429084a0d6c691945f1a5234ac8d3852112321bbc3768777080625046174cb78dc651146848cef027a349c1bc945f1a5624640bf9459196d333e9518ccea8bf109c214945d82721b7c1ac545b8c8a19b2a2cc5f92859515e2fc91449a47109c21486c70d920d6409c8d2a99df21cc6774d219a420b746914873807621caa2ac8f90cbd514e40280b2a8a317d422352ab8bf24aaaa27cc79289b0eb461a5445a88a34baa25c427085610945428a75058a298aa24c427085650faa23c03d0c0e1122a22c03d22d5510e213842b2651510604480b6900b2014424543f81260b4aa1ec02b0286467c12b542b8bf2086c108942aa8771514a1cc60f08c950de366812b09f950d6301853324dd50ce12c86ed28632404425542f9a620c04667542d8066111aa15c449285200ec0d154298bf249baa13c42908564866027828089cf139c90c5425883e1d644775423848e091418e54218fde4c32a0fc7e70c561af236cc6dd0db150763ac8786a83700ac12854198c064a92a0bc7ed046e13a42e354158dee1c1491b54138e1e1cc2a08c20f0989503e3f9881702855036323866ca68303649a0540b8f861f3c35e54098e1e05842a15407846210c2a02c1c10eda15faa01c0db01ba0072a00c1b3036201b6039806d00394ffe0d4875907c14dce11c9372a7fb1c9c1d253eb8e2e05941c453bd846a4ee61ea93eaa2bf0c8498c87c522bd4cbe20282c5265d10e611a842501be4ef421c917f06361f1421b91eb082a0f1c9dc53fb82c21c3c2a053f990ee220a9fbcfd11c720a6c83553f584424fce2cc8938a7cb220447a53e3882a488221cc23501be4ef404993e527be10949108439082a10241d993e2a7e3102491053ef853a3eba9f6c3cb27d71fac8f54939880624e29f4ce2b1f7e0a6c83053e7a2d200741a683a0a7cb0c843e2843708124c629f1c2d90bbe0a1c00480c6a3c3024c12391e0a7c3024c06353df878e4ab29dec425277a0f1c21c53dd90fe4cba9edc3ad02be1c441c453bd8fe24ef29ecd3d906020bec7d753d99d820bd474a53d7a7ae3ad417a8e88a7af0c0417d8fa2a7ab3b5c1798fc0a7a73fe484d82f31e194f464988ff905e2426a9e7c1770aa14f363878734826f057c0b08ba8826704dc099821ea797196c32b8bfaa79300cc04053c594e6195c5374ab5a78a196c55a53c785f63fd29e2c65d0cb22a829dec23501be07dc9de843723d610241e483b3278a0c8402792550bbe0b640058080a78b037c18a93192787002c9e0c01101014efe32c865717a54ef68bf831b0f8a1a548f583c7076649529ddc41724354ee61d9831f276f002400880c6a76b06d420781eca76710a41dd88e8a763109c0da821ea75f06d41fc53ad80ce4d3a9d5c27306454ea634b80eb098d4e9e1738d0ca74b3e9475b82e720454dee0b2937aa747024c9d0c64705ad4e7e26592ec8c6f0b5c04b8093023918d631a85d70c6d4e7623284c891b3161c49e84a3114a23629cdc0e704fa0c8295ad2b502054e6601680bea5634ac40e940f18352107c111939903a603c407a8801104a06029ccc831105a20943ff80f303014dfe34b937ea72f0c6c10c83a4a72b019c0c4539381d613aa9c8c64f05b14e3e27585c6a71b08041f1538b8eae1e1a9c4c82910f54bf697e81dca6d34da40eb538786360b3c8b45385a4ca01f21aac35525154e0e19b833516514d2e45588c7269612b29c0d28b06414dfe0758320a6fb06d40f8450b8a1604ea9bdc717070d4de68c0923d257d4c8699088aea37746ec4185377907222d29bac1bb043d4dce3f885c6a6e31f043e2936f8b020854262536d877647ac3e187c526c94dae41b81d8a6d320d444249398352) (q (ReplayFast.packedGroup 6 0xcc01d83df0ffa04ac0938dc08ffb146c2f98009003e00cc36486450ca2204442589010dda1bbc3ec884911f208ec31c843f108a210c45c85df09fe13f42da853d0eae119440c830112861c543dfc52f1c051c5638a823b0112242c3f984230d06058c06b826b08b21ff43df48199c0e390c04484590fe520468dc825905ce381a1efc009003e00ec01e80330a36194432286390d9232d46dc8cb11bd6375c6ed81270bde0bbc11f808910220f7c33b82cb103223e4430c943107b14bc6f34819824e1b2421f88bd103223b43fb84fd234e058c06b826b08b2072441e46778bbe18e421f88610cee23043fd88ed09fa14f422c8de090230d2440894989bc311946f04df98066007c01d8dd5024e00f46f694ab0a3637e473494c1297537e60198e451c9e00f46f6823b0076375409394ab0a36140400f800f001610fc276864509121594a6388b909fe173436394a50bd638eca588e0901121fcc6fc8e66a98f52ac019803b1baa049c00f88170a3653040a24e45806600ec6ea94ab0a36007c72294c58116049c0e684950ace051440b888d117211f4a61c5d309fd53060e68e458a5e398a6fcc6110c1e37e40238e449a5f022c31d8d2ea94b0bf4a5254b7a96e051241ec7fd107952fe09381cd0ace510427f88b9100552f61f2923ca97746848dc54b98a421b2409381cd0ace469ca5bc4ff296b22e440b4dc788ca371aa59c2fd04b152c632394ad280a0b62a57c3e505b152b63d194a8a957140422154a98c8e19d2a53c6470ce152960e591a104b1524e3228486a3830b5c2ef82849a6f08ec29086c9024e07348d38817103622e442584ff11b615942b382e71c9a381c2dfc6510911140601c8033007a00ec00580090c0617fc22085f90b7e140428f85212381198631d849708f6528c69b8660a38344e489e91c10b76524aa51c08b092e02caa49cf0f1cce427407a913d224e046c35f849d144d470684e869f0b76449a280c5d91f0a3e1c7928dd11cfa147418091b91efe2114426880729463db424485651cfa14747bf88b90d92175ca4991c1000a1404234853d08ca3da2a51c08b2382524aa4ec19f0326087aa4dc7e30f4d11ee045863b08f5473e3b891cea36346c40e58915103a469aa4cc63d05de0b32a4ac38d050d4296272846288f7125c23d46cd86b60b022dfc5ed0bae0024a4a85bf227a3fec7878e67237233dc093801f001246e4426881d028605140bf81cb039a43348719139293214f427e86cd06b64292a4cc46521f216ec23491268b7f049c2ec85ed0bae007c00580090b7e3fe47328f0d29361b24093801f0016002427e84ff0a7a1594232848921ee4444021808b293116fe36481270bb217b42eb85bf10be36cca4d84fd09fe14f42b2846509123ba477785671e0e11a42dd8ef8a937230c40f884f028601ac12b549984761b24093843f0fe6001c40b8911118626760a186ed09fa05eca4d45bfa93a37a43648127133a13f445c8911128e3fcc2dd85bf1fca127407b846914423f4c9058462933b52743648127087e14f42328fd3008611a47f294a3133a1154a4c84ff0aca12247ed808b0c764962a4cc8c31172207c48881430dda05eca4c54a3893e52862dd8ff2a93f230c40f8142a93b1b24093823b0602246446d817b108a212c45c890109fa1bb4a4dc53d29331cb42b154959f0a3e1c7928dd11cfa1b248dc884b12021bbca4a87790a7a3dfc2328f690b76525e2348f76a92b0c0436491b9108a213442588b9100e240427e86ef000a1de48e08f7f292716ec7bb522fa45e46e2a48c7070f4d4f3e39493cea91f17642eb84b108c652360088486a2db022c31d849722da11ea42ac26f067a21bc42a4cef884e1094677548b91de522648d873684cf17cc3658257068e04844224265847a09941339258a90f04ac36684fea90b356447954838c8a19d2443c3490242221aa40c85104dd51fe00b800d018551f600880c2a8f7003400b80c0a8f3005c0635477856a10a421281a10ea60f6a8d6c5f5235946c629086c9236148c632b9230a8eb0c0412a54738c7a250aa38c56708f9471e8e38660a8df0c9c6094d23809e348aa36c5f70a661122a35c127234e1bbc2c884fea30f1de48c354698efe34caa33c1e9018d51962f282daa8c71914a22c5f528371ad433851ad8d6a18b28a2c3ad1741366e21384290856363e16a914505a5361e2ef866c9acf22c44664d6582561fca6aec5d71a7b177c3384d23805e065c03e4d1b82c24f34688d197030933fe2ef8674815f200c0574cf58012030a670c08901653356328809f05b52c1646788f28eef1ddc58285ed0c0e17e430185ff085610a42eb8289084e176400882db0bb6004c1ac8009088a346c6cd8d971a7a3574294853505d2361c6918cfe998321141294b058eee10a42158b050c220a240048446960b2c142238033198132f68d68c3c9907177c2434b0599ea01746888777288a109c3e9821d085210ac8ec92a5088e110c004800b001a007c01e85290a5e512414082890516177c2f0861105b612241ac8ce1099232f46418211042e07bc6b38d6519aa159c5824c83889e320c6c385671b1d33d667a92338abe110a67accf5088546b61d68c5699eb01746888777288a086c10e82110fa214a42a88a9f254a019c08b8a2299ab335467a81cd1acd34463bb84431a22) (ReplayFast.packedGroup 6 0x1a1425752958452037410f527d9fca11a47e9522f824a38228e6c2b32411470e3bb8291051a32e20b4d253050e05a494e51b181c2087a8d0c8e1117945be34785ea9c9f171c105820f0b021f2c2624e4981260b62722c7c50f961e92721c22f24fa4dd403641c98fd6072271fc23709d2047271ec02b11ed38ee36583469c43247c39a4e098056468412b4e03a79a3806463891a8cef159ca6186769bfb0abc0404df98476236c90888709bdf07a497f4de1883603126edc5210dd9371e02781a1010137068bf82889b7b068449bc033126d358e0e7877d11ed34dea1882569a5f0aa492a4cff8bca176c33a4cbf81260b5a65ac64705b132c64108188995f4ddc2554cad905624ea49bc2a91217013c040444b8076112a47bc6c90d06469a476c5d928591fde3fb889b08f523061779440917f1b2c3774861875e467223bc63b0926159c23b483d8bae33fa40fc5ff254920660068512902317fc3fec52f08851efe294926e8eeb0bbca394715807a45ba386c41b0f4d1a0e94a86ee84f70e841d1834f04f617aa2eac41b0f511156952811687c3024c3238673081a0b621efc46108be0d2600485d7088d0b36183826e84d7191424142698eda07041fc41c984620f5c8f541c7848a090c15c412b80b64ba206bc411249902963f091cc80930f041d14045a95637e40248045007a00cc01d8db9024e1b2428d801f0016035c6f184890aca13fc461881f0149035e01e8033007636e428d801f04d502968d381cd107901160248df90d9252ac28d801f047617cc05280d7294a04ac1a081c9008a0b9c46d8845109a212c42d88b9103a240427f91a70dde1bb40e381cd0fb21d5c3c38937125a225443f8d630ad507262f986c90a3600cc00f800b237252ec1808845109a21240e6888d1172201c47c84ff0aca12242978e49092e19846978e52808b007c0528df90be652ac28d80d7294a08ec3648033087e09a446d8919108a213442588b9103a240427f84fd234e1bbc37685b502c207240e381cd0fb21d5c3878787126624dc46588950a8615ac04587fb008a08242978cbe84d304ac00f80a51bf217cca55851b01ae529402486c90a0200e4019803b00160b34134881d234e1efc16c83e50a5e3682134c5f3109a245437787710cea2044a578e388257007c0528df90be652ac28d80d700921b242808033001609a418082e702560b3618085f30d92073469b81450cea20743b889150ddd04ae28d812b0f7e0b641ee83490242244437787710cea14bc7304269803e17cc28d823b0d9200cc46d8919108a213442581211172207448084fd234e1bbc37681c9039a1f640958347075a46720aec04704dd04ae2978e2081af02946fc85f300921b24a55851b006600ec00f800b01ae0bcc6df40d784b2211445c84ff0aca12246e4856702b902960248df92956146c36485f3003e002c01d8033024e04ac6e080a504b2212c48086ef0ee2213440380050a0237442978dcf0ef2374c33686b51b7e372c24d80f90165029617e82e71b8a52bc6de40499bf252ac019803d0076007c31c8049014a049c6dc8dc901ae2114446867702bb14bc6e740d78be6035a052d4ab1bf20124364851b006600f401d801f001202946dc8dc9047617cc045815d108a035a0aec5df0c7210fc45c88430fe613f429e84591b8d035e8dc82591ba60b9c3238dbc814b52ac6fc80490a3600cc01e801f059a37e4a5580a5048218e4364851b003e10fc2f994a501ae46e4a5d922f108a212c0e481211172210c4808349068e13fc27e86ef0dda1d6c0b283ad0b6a1dd40c4871527ba208206bcdf90be652ac05282410d92146c00f80d711b62464422884d1096048445c881d12020d1c27e91a70dde1bb41d681c902531f648ce40d780660b9c1798e1d0066191c6fd40a58a3600cc01e801f01ae0f7c1f085f3294a04a442780a511b638e417386471c0104a61f085f3007a00cc06b83df0c721b2428d843f1186210427e84550012177c29e84650092146c019801f1c7a531409440a5803e0f842f9851b294a00f401980d707be18e4364843f103e213c8d3814311b6095c0e481cd05ce0bcc052800702ba09a42ea890122e61bbc37684ff0eae1f641d791c30f0d09a614585df0a0200cc00482690d061c3440c86470ffa398240ccdfd292a37ba3fed4ad1c391c367148dff295a38b2341c6c90a3600cc00f8009117e13f429e845908ca04a21f0c03d0066012431c86c91bc60f8445e889b107a19de045849528e10f8628d8033007a13fc2b3883c87bf08ec11f8deb0c8e375a06bc0490a3600cc01e801f01ae08ec16640d78bde18e4364843f07be035c42143df803e012428d8033007a21140b182cd9bc609aea62883c82c70c0446d40d7803e01242ef86c90a3600cc004843f117213f429e846501ae1fcc22c8e3d297204a62978e3e81af022c22a8e3c809318e4364851b006600f401d801f001210fc322865107be0d040948db91bd6375c09385ef05de08fc04491b10cee0b3416580d70092210a06bc03d006623dc4304049887e22e43f984ff09fa058c06b826b08b2477c440804882530f7c1a0801f007600cc28d86510c8a18e4364843f047617cc3fe8811024e04a4422884b195e32b46e98dbd10b6210c4808301128a242c16686ef0dda1a0c3ac87d90e1a23d444083e087bf)))) (q (q (ReplayFast.packedGroup 6 0x17e41605563a55a2f0a0b4c06d02d2557e1e38bc282d301b4aaf863500da181c0b48bc3164e1f2c3e292ef2ac60ef45d5918f08723e3c1318b9aaac7181c036816925de2f0c2ec85d708722e6c97a8f8f060e3e7c9e182d6aac3102420b841507662ed45fc8add1756107c0d487590fb248e6388815f2471557e1e58bc282d301b430380b52abe0f1ca7783c7085a558453783bd2ac6541c59385d71bd20a540b48f8eaac72c9cab189f69a630024698556380d237a2ab0d553164d557e0368bc2aaa701ac6f441698fa61f2c3e281692aa60a1aaaec1e1017d5526aa4832d066e2792aadc2b529dd556652f832d1495555ea12891aaaab016498c91b50635554e004953c90a7214c13755518d2e13aaa90c7d329e2553c040818f043e026ca90554f8fa60044a909264aa9b1f2c3e2918f009e0ef40405521aa4253c2aa5c391050d55264e7832f1629551e033806b139d55167fc869f1fc954fe2a9935caa7b02440f080c6aa430fa498c434780121112036c347255a01b2a74c00b29d14cce1838b8c90bb4ccc457406d8c0e0d1c42e806caa03156c5df485d8bf221729dfc44f259a150c463888ea30713945fd485d85720b0442e91830d3e3f94a80951700f24efaa80c69709d601e4531485d858200cc15c804f02f601f442e93bf8066013c03e85d90bae1a648c1869f09ca3f9242ec0ef05720b041458305062a460c34f8fe51f3e044474a94c310ba21b419c529f8f8a1f3c38086290ea901b6a93869716362eec3038347253e2f14a8193bf14c608bc3e587c50f9e18d47df8ff909a60eac14f82931fca2e846f48f8f02d64c0c1a68197022201b48db8f251d2a027401395011fb552862dd87a4a77f2f14a9986351f7d4a7e3e287cf0e0217e43aa4fb59776113c5df4863aa7e2c7a1a3c607016a0dac1ad8347078e102420b83cb07660f244318a4b065a0cdc52f84391359218e31a85d90bda1f2c3e2929f231e460c34f8fe51ff63ed47c792a7279253f43658fd30022020c196843b0c120b640888f9f10c63a5294fd1831bd201aca7e4347816a181c2fc834697f708dc2ec85d72006548234ed52917710d1e1b5836906b617647fc8f251f6a1a7c94f94a1076a0f345318ff90d3e1a741d3834700ba2f145d0871108de1cdc4498922868f3fe434f8fe5024a3fec365869d057609845fd8941068d2fee2dd93bf1c8a2feaa50c5d90d3e4a7c1ad8fb506d23c941b58ffb0fa61f2c3e295032a4e037ca508a63076e08bca9e9507031e463c10f94f12a870fa404d9318aa7b540ca9380df0d3e3f942ec85d7007212cc5dc8fdb09263fcc0f580c70022024c143831aa9431a7c7f281250d9605ec1ed837f068f0d1c0908911128e528294fcfe50fa61f2c3e283cf07720f44a81952714c654f46f48033022a463c040929f00224994aa0c3e905b154fe2278b22aa7b01ac58d553b86ce4ab2a9cc55f14dd54de4d68337149554d63e987cb0f8a068c92d81692a6154ce1d78b1aaa6308648b3952f81260c6aa96c55313e554ae10781e7010a0c6aa94c657178d4e0e9c189f8aa4f2c6c1968b90aa4b08ac0625507aa0e548e10c8116aa43047ca8fc0e10d3154762d687a4aa3708d48f5551986ce02d297ec22125f9545e5c8832f13d554560f580c4aa272eec5e08bb92a231634886c473221902d605a9182aa1f05441be5501aa022c6ca518293065a200c7c7885b29ae530c7cf550d84e6012205ac6030169542619b89c2aa0f17642eb87d329a6045c8d880df0d3102d691086072a0e54243bd80b4aa1708dc08b40b98e221cda05ac2f90f961f143d38bc6800302e400080b4aa1317e47fd55078c0e17e47e7550586622d6a90bd4fb242e2f1aa81c9eb2a030cdc58d54ff836a0fdaa7ecb2b0cae2c72a7dcb2b066e27eaa7cc6571771522e388948aa9ef1c44a7ac6a10e6e53ce48f8906a9e3037c18d54ef8ea618d2a76c329182953ae04980c2a9d3004403e54d38416085408b54d1a9a2534aa73c11129cb00b406154e3845207b2a70cb2716ce19745c444b3896647c2a6fc05108c55376a6e82f905ee3a5aa6ece8b05f63f42953c4b7254d535e2ec85d729ad00160a28005016d536e1148116a9b3049471d54d7862a0a14a6ac01105ad534e3e583f507ee0c5404d82d6a9a30e348c754a5862a0b5281cd03905f20b7c8225039a1ae0b8c81c48f78a4223da9a4c3372691218e17788629ac7147c6b15427805252929e9d3d927a54eb611293aca31f509c8c75475805251d2a67c02b04ad029621380a482c708ec0b14c2f882e30ba6acc4231ab14d0e06c9342a62306bc98852d589a64b52964c58b259130de1948c36a9870bbca6154cd8fde47aa9bac17326e901260b58048a7ff100c9ff535b845a4d6a438c23f10e123a621288e891b708ec46d515987561c448ac51cd80624732273c0e109cd45de3f29176a9970f1c20e54c9a0860c1c80b54c78416085408e496592ca0c944b752d980724b6271ec5211c7953169f482991bd1530e044863d059553062b78488a34b024c025804f234a52ee98c82d2a973182c30687d4870f1c441c354b18b4a4caaa4cc093011e45faa4ac7cf0f961b849355473a1de11a472c547180b21182a20c213041a07ba9f7c2b501054f763098462a6ef015410f537584f20e8a97fd3e925d30a7c9f744af81b2) (ReplayFast.packedGroup 6 0x1b41aa90af016a064c094825d2ab601bc2fc8dc70bb2175c3e782b9062a529434c828907ca03841d0820d2ad3139408e555b80da42bc0c9812904ba371ca3783152a3f17e415c521d8bb2175c90e951ea15f17e4857554f826a0de2857c12900da064c12e85d9215e55faa95c3351425491e19a8a1aa15f55dc15c4b3f85c63e520b6c1b922b504a61aa819300da02d43e281292ad21f4c90395050d2e037c0b685f70bf6371ca6b9543167e0454aa7821f0322491c040800b26323a0e1f28378967f566474182932af2484c5ad416da7a6481ca8280df0d2e01743e987c50f9e1814018875506c6556c857952b2a860e7c495822f02da047410f84cb02b62cfc5ad83ab18692cfe1998b53167e2d5c38893beaa571f3c3e287cb231e013c9818080a15f00c4903950501be1f4cacb94d72a8642bcaa7821f03220202857c237240d04a61aa8193016a1f1485785f90251484e19984d316a542be01691eb2a3608c4909888a825302d4036819306aa04a49039505022204240879545215e560c5ad91a585263e3a857c02d0fa63f041718f9529ae024c8d29543003a087c0b380808253175c3e287cf025247aca8d84152a562ce2094c3630f9e1f143028755005a175c3e992072a0a556c0888109021e1a5c09495950122024c10f94f12a624c0cac9833316a642bc5a855958fa61f3caca9543073e087c8b3892aab2b1f2c3e287cf231e013c9f350af8cb6133c8924129a40e043c08481110f9e1f1430287552ab65414016805d0bb21f4c8a590af29e2550c7248093043e1044207916702e22a546378afb18f6088409450afa40e04448a595050d2e1f3c3e2860506c600b42ed87cb29ae463c02783a1235e4f9c10980bb012a0fec20e87cb0f8a1e9462f8c550b4655b4639851124c211cc8574355832601b41aa92ad2b2956764f08335170d5656aca959cab2f565c76b82e120695676903959b846e541aaccd3d71f81565e17d82e31d490d560c987c506aa54968f5951b2a4954ae1068037017e54ac1b1801107420a1a1aac19306aa56562fc9594a8df51bc19a832913f9565612e82c0a297452c85d559396b6559e1d78a94aa63015c14343558bf201b4903950501be02d43e9860706aa08bcac19543043e00e4a984355816a01b40c986071f7e481ca8295670bb200e449595930226560c1aa5593a40e541406f811f2b0623aaac4ce49012655f620780c6aab72d741998c789b8f55f4ac441938326556c6e34355aa8653c41aa8e48a55317642eb92a92a3f547c08e4dc780da02d41b38dc727a5548629784449b8f02d40c983672a4204440878dc700ea0aa403685d92afe53c404987c52396171aa90c193016a01b4a90836727a61f4c01693850336063c27584bb043e5576048955caa43064c6e380b52a4201b2ac8c095018554861b382a90f8a5484986938527a5563e028958d806601f29c2d4e9005a55749c2552186ce5514a3793d32a8606849c2d4e90fa64bbe016888b2709371ea9092ef1b8e55362ec85d708724a1627286989b8f01b4a90819325de043408a80b52a0a00cc6e34e839f220bec7414b3996720cd4194833313a1481e9039285066a275aa90c5d9016a064c977958d2a4210b42eb869901c20474016842d0fa60684040953d24c95486954802d01be10b4aa69520ab1b4bbc05a819300da541406f958d021e00b46e3cdc72a415636a82958b81be561e11b811ca5df4bbc0c955799fce0bec747556ba3061a62aa9c3292ad5064e2fc8192aa33196462c5505aa0a0ca41998b2e8327546403681932af253562ec9575197e4f4a205c1c107f5064e20594d52a3201b405a85d9032610b4a83957f016a01b4a8c94d5081610e40c9c1932a0b54145ad555180b60a120c9c7d301be560caa18bfb2aa2561c10f81932aa62a52ac3c22f02262a540359188aaa316ec7fc836b1c8a5382aa5c0572a95102ea8c806d29aa02d42ec9551085a541c205957f997e55d2205d51929aa02d40369551085a541cac185d929e23924049840b2adf00e406355558cb2196c5b5555186662d4432d8ff8a9ab546403680b529aa1d4c31a957f2b0e0f1ca3751998e2246649d654d5aafe55bcaaa9551057617642eb946f077655d4a6a8288aaab55fcaaa956eab0b0f24ac2557faade17e4abf5587aaa255baabfc5d90bae1f4cabf842d2b0e0eec15d95510d320a2425d8ff90012004402b93d92aba087aac4cfa105c23a5aac3d57f06660cd42ec8ff905c619649ec8f9f13c610347245583a9ae55d2abfc33306520cd44eb957913f954be071952eaae71054062556faafe55ccab74dd785c6375aab7d57f078e55baabec2fb05c63a12ab7d56f16721a5c7f295832af95616aa989baab070cc426a8b6eab033f9c1718f98aaff55bca3792070bf255e2abdd57b2afb28bc2668a26aaf7135462f5579857655de18a95759ff20b8c7cf55738ea655c61e38634aadf17e4aa2556d8f961f14a8e5543842a550c18d555589d61a5c59ccb3913be0c945024b39864e0cc459c538780b2153423250f3889e43ca1aac35504324e1a1aac7d30f9e087c1aa83a4a8df51bc50c5505864a304a903d505250a277a233c6970fa6119c90380112aa905a60b48f76aad7196c60441698d3e3e12036c06d02d2558aab4d1eb2a3608c404155678f8a1f3c3808754aacb)) (q (ReplayFast.packedGroup 6 0x13ac856d04520370c542fc82ba82d305a45e1431983420aa41364169a15a06c4036824b2a2e1a5c0b481e500e24f742758318870700b4048926727310c6612583192a3d0576304815c86330ab4a8b8319062a01c434b84a9060a00b414585ed0fa6094c422885b21d6410c5dd844f07062efc9cc822723f9079601687d3270a01f4a74804b04ea013415c81e50bee0df20b4d5170d2e13ac0b4426d805a01f4a74804b009a4e6498c822d276105a60d082a9056a545c34b84a9060a00b414585ed0fa601f4a74803f009601340f2816900560954422885120360dfc1369016a0370f3c80d50ad978606c4036824b2aca06c41e683cf076a406e5e28a630fba0e9c74fcba10e221cdc4928829275a27aa254c4df09a627ba1c1c871010e0254165863d220106c61c181b11d3e12a2778c40905a93a7e11a954d255112a60d8838300da1f2c25482f522aa0bcca81950529ae0c5c34b95431d3e46141468ef120362d9c5b7847317061604a8585a126b9406e17982f522aa541434b91851de20a343e58b5316a2133c2398efb22be2d62254cbc3163601b414d83830362549c06f950b046e04743e587c509521f743ed8bc5178e1bf4a5044a9aa4e1a5c9538bb9177619e480d84a92a7e3ed280dcbbb099e11ba254c4cf111e2244455890709521a8424b85f91dd1403e2d887aa99c315749ae4805805207e46704001805200040fcc80504a906c60d883830bb2175c0fc469d889e43da0d8c06d0d3a0b7417a82f1070617642eb87c52a0a08dc0d88299051a0a6c80d802d0222171c807958903d642b481a500fa076535c80741b183622d6a233c1ab26d64e2a0d8c3830d3a01b417882f505ba42f4a8286970bb22d4c8f88b51099e06c4233802d0222031c049904488cf2aec5a886970bb247c45a9823701be1f2c08f84672a8616ec2c08b590b1e4432233d4d70bf2412a0d8c69716a608dc06f85d70fa61f2c05d80bd036243540f081eb16be087c2c0953102e22d642338b570b1a43ca85ec2372a0a037c34b85d90fa61f2c81d8e49217a2dbc8f88b6721a211cc5c181c10b02160c1fb821f0b42152492e50bdaa0a1a5c2ec87cb16a642f48f88b5121a211cc5ac81c122bf16ec2c050bdaa0a1a5c90990d6a037381ca6b8df68d3b0e0c2ec85d70d3a07e60fc84390d3107e680d87c503f2546a856c0c72a7a024c8db94f0a0371f1411a84370bb2175c05d81e103d6406c9429372a03708d43e2951b01be46dc8af469d9786406c03691bb05360a641c185d92a4e1a5c5dd84d30d3a4f045dc91f115a64fac2d18bc108e642b40888e228d3b0e0c03691bb05320a6c80d95270d2e2eec269869d217a044471650d581be175c3e98229017602f40f08413043e06c48c1501b978601b48dd829b051a0e0ca9386971776134c80d9509242e43529f5c2370f961f143d285c70bee1c140888bbd0b2a397a90bc2370bb2175c38384111c8a39242d194f1236e0244a9e800d0385435656983fd2a4e1a5c5dd82370bae2f1c20e8bb90cae4b9c5e081c1236e40640888df6a0371f1480d90af242d406e1c1806d2376549c34b8bbb09a608dc14d828d0532092c9f58ad32a4e1a5c5dd85d921aa100c5d8901b022212cc5dc86571bee3934a6b847304d22f0280dc5d917f6534480c90170ef6406a86ad0d5022253e49fb50d5a9de43529f5c7db2a4e1a5c5dd80df0bb21f4c33c80bb017a06c45dc91f11742195c26786a1120e21dc9f58bbf02e2087c0f181b72a2554262eb95089133226423e501b8bee406aa68c7cb0f8a53429e0c23701be1f4c3e587c5017602f40d885b125da1eac3d2811103c207a438286fd043e54d40b88562a3770e0c3e291bb2a362c6a8c1d531263107e68c1802d018e06849e041db83b607e40ee51bb87062c6cab980a123762adaabbc02b04a946ee3e28235086e0ff41d385d90bae0f241d984390812292c58b8699163208840af81a92306139402e85c70b0a46ec0ec55738f8a08d4aadc415086d54962cc84a2aa13037c11480bb03c2103c8db9318a9231d5c47852978ab22c8a0d8c7d322d24ec410f9319036209f400e50af8f961f14a48438380da42bc1c1828d252e0bd48aa82f329ae3a7a94bc129255a54244fb81930d2e2f7406985b9025219e494b8add04460f241e58a6f17ee558491055098706064c34b8129255a0ccc19b89ef0b720a3433c94fb87920f2c1d995372706279c3ee84210e224f6c43b922111e2102420b89e90eb253ea0c5c739124a20a40c3c18b03f6061a9f2c55316454a5e09487c51d8f105494b438382520e0c9564ce581522c721c1d5092a4a064c34b81290cf20f241e583b30812105c1ad8383164e2dbc5638b89170e2d045a582dd0b721f6499684210e224f921c1c1930d2e19e41aa954905ea0b748aa82f3066a56746738ce529ae3b1c4f189d513a61f7474f8383265a4f963ac93e4aa93273c58f94fb1632292c5948b17044616e406987db083e06a43ac9238aa4b542420a8128aa134884094550385e20bd41798ee4a36f1f2c3e287cf2a9646da857c1292ae604a43e2929701890d561aa83332a110d564e08335156d064e59c9549164e27dc1958b9a8253481ca818bc2816b118c073831a80db17643e280b500da064c1aa8129215e546c986825d2a4a371ca74840905b154963e29524a15f) (q (ReplayFast.packedGroup 6 0xa6c7924b2daa9a2cb44d589d913c227042cc87d9044202b449c93f113a92cb61938a4d16662cc459d8ab9044a134405585990fb2101449c8edf08122cb2aacd4d10352200299ec4152679553659e832713c554fe4d6832b14bd54de59489f906562e72a9ac9c306562b32a97c9fb06562e7aa93ca7b064a2962a8fc9bb06624f7c52c551387924902a84d3df29f1540eaac833306522932a7cd53706660cd44d554f782ca1502a7ac7a326e5537ea979318939b273456354d797120cc451e54d1923e02e2a64c7c50f9e0f2c3aa49cd95ba0cc44e654a393b60cd458f4cada7060cccace4b6f970e0cc451d4a0b87660e9c505833116de2e245a08b4b0b721f6421093ad0e221d646564a0b8766277c5058a3d2b0a1f6414689409f2b105c3394ea59f2a3a2416e8ea49f2b0bcc1708f94a90327341938ae8a8ab21b406353f78d4253cc39c53eba77619ca9e0cba70aa62ea28dfd1bf26e54e163e281e4a6430f1c16044ada64212b2458c44f24224d8446681fd116212b29b3c1a5068249329b0c16124224aa68e28188a54f0ed41be433982be0eb419c80b8a4cf51bca8b521d89a613645e4521782be113c38b8543119a2344458882b25aa07f40c4521384e60ed415c406d8bfe01b2908c161230d46ee1a580d6a36f057c1c351b186820e1a8cdcfe5053639528cbc5950945461e227870f0a85460e489891ca2bf057c0c2510d9e720b7479450eb8fba53d286bc7dd29ed43562d185809c97081425645d58b621752660d46f2a2e2f0a137d5052a4e2f0a136c1b103cb0f1ca8d41b1952a0ca453a4169aa86087a036ccc10bba01b40d8816904de0bd416e82f303ca09b415a8f0d055253c403a80df0bba17643e987cb021e024c724915b0372087c09883f70bb25622136c24b0bf209b2660c5dd03ca05a42ec85d70d32139413785dd00da06c40b482f505ba17642eb86991982392c07095869c970ad42ec8e4aa16704b40bc504d87da087a725ccbf2095079613785dd00da0b7417a824b02d206c42fc82b903ca0ae416085d90bae1a6427282371c964f4a823c711075a1cda81fc5930f1140ce0d48e4da6ce0612137c26f0bba06c4aaf85dd02d209bc3e2951b1785392e084807500de17742ec85d70fa61f3c34c828910da456c8b483a117f704d410f486d81c2392a423c71102be466a19cd197031109be2ee826f1c9a0ce41e381b0867317740d882a9056a0e9c0b4807900ba03bc145806d0bda298c81983050d2e0ce45dd886d09a6211c12a802b08de2fec0c350338bba05a411b85d90bae1a645c884e5243a32fca64869f203e0c1c8254e4d8bba06c494f85dd036201b412585f9057205a413780ef051617642eb8e4d229604442728699060a17642f690cb1daa51d40148845109a216c40394c3294640cc859831526c139362ee81b100da092c2fc82b90f8a05a4a8d826f00ea01e403785d90bae1f4c3e78a63178a0eb411b8ba104e64f9c34c80db09ca4874725c091012a46c49c384c29c0b2fc432b8bcc9bef399472584971b6509be2ee81691982037c137950a998317642eb85dd2ad605a2137c06d036205a42fc826e97f720ac44b4871876a2e82137c5d90bae09bc182956a896714bc8b885291efe049c89543838a5e43c2137c24b05760a2c2ec85ed17f612cc1c18cbf172609bc66085ed004a0954422884d10b62074438903f0926333c823426f8bda09bc7038e4d0c0645c47348df91ba50e0e2ec84b304c217b418a83831982009412a8845109a212442d881d11f221c481f860300721114826852f230e411a438c0250c7a21c416580870c0600e422291712226031c2948f6d038a469c8824cc19c0a392c438885b108a095401591711ba10e0e2ec84b30bda09bc1c18e4d10e2216c660426f804a0954422885b222221c4825419b8312465c39a416980da06c40b485d903361a5c137915528de3bc4a81426f84de4f7c5e1419b80da05a41258df7033543460bb83a2833717e4275806d036205a40cd826f13ee2f7426a85d70bb21a64182828b0bda3be4a3a884910de0cea0cdc26f13ee2f7426a819aa15b213c12a426fa7be09ba80cc7dd128109be137824b1bef17e49e9426f8bf240642eb8df72a2e1a5ca6f84a917760c1414585ed215a4344a3a884510a213ac80b826f21d54346a8b869709524342856d5170d2e12a4182828b062a42b2868c4eb1df140666fb95170d2e12a402e828b0bda19e48688629055a2f143ee86a1120e2244236901910a2330280cd5170d2e12a45dd830504de13ac80c50d1aa2e1a5c254819aa037520442244538d4211462378889121909be229845104dd37de1258df722aa406ca374df78bf237da85ec6e70e7137dea8b869709520c14145824b0bda0aec18a8df7215b13ac77c904328ea4844a614df78d2e066e275912482d3066c0b443839c0e0c546fb426d8576079618a904a83371f1476380c4831f5154424416982d251bc34b84eb00da06c40b4818f04da092ca3782f105ea0b7418c81e500e20e0c34b957b033509b616e82f5049651bc34b84eb28de1a5cabd90ac831f05a4a37869700da0b7417a82f10362092c19a8a1109a642f40c781e500e20e0c275819b805a1f4c86b904501260c5c445917a831f1a5c3e982a904da01c40cd818f0706087c2758317208942f634b8a1109a6) (ReplayFast.packedGroup 6 0x12a6aa495a90d1a1a5403688b1095218b4a7c86910d2e53ec3388bc517e2157c5338a65282a29cc2a9865708be1a745354e058a1245925f8c68d0d2219c428d86950c5a53e49b68bf10aa616bca0a86970fba570411b87c50b8e487433c8e9f27821a5c13994f1230a1a3434886711c0a444489b95b7092a044478655c1979256fe9c18bcc97e31a3434886710d2e19e45dc8553282a2fc29b6c7cf074e4514139936d073d2fc690e87dd17e24f063879383278243aa5f8cadb1c0a2fc489285990b7644daadecbbb27062efa8fdd16723f556ee2d8841b0f5556a621c84a8aa1b16848f25415a82a55b274fd21d0fba3a7c387938321d62f249e0c65717c13a7e9e08e0521ad12a645886970cf21f3c25495bb17763a7c531950d1742156c4f580d3095a2efa74fd5bb178a1f7403686950d2256a445887cf2b66569c74f5383a7064842addd3df116156ce1da95b2ab73247c9bd86e3279956ce13995b28a0b1f2c3e785050df61b82adbc273076a0afaadac03502b156ce1a7839ea9131f143e783cf291156a64b785eaab4f45145e2536d869e48da5fac58317e923ae1dd936d04e623aaaa3c417086522c6458953380da48ca0f1c1e3018d4a5e1a783a0a4df0edc98148b18d1a4a5c4588bc29f6b15745f24e41805a0202458c68d00da1a5431892970d2e298caa3806b1162156422f8fb51c82157493748b18d2e4a5caa38bbb09a601b4531806b0cf22f14a9988b1177e56062a98442aa931574a7d5547a52e2c6aa7dc06d0885522637a8754a6f71c5c0b287cb0f9e232c43b937aa52f569c21c9296a7071c3c4639488a52f1a3403686950c621a5c33c93832a8e4ab41d394fb077e4a5c2ac954913ee2f745f68bab2ac3135406984acaa930cdc4f789f3242e279a94bd547164e528c58b9217252d53ee95692212706551c0418cc321ce4e0caa494fb13ee2f7411280d32ac153ee661833729f60d9c1468de8aa932c9c20b8409082a0eccaa48354a9f3091c12294f0a6f715049bd84ed06821b82a62c70f0e6d4e0ea7c8a6ea1cf4e0c5fb4441a98a0a7c9f4406d8bf201b487386070bae01b4220868d2b522ae42af935d088a0b0415d800907820a223c4c7892b01439e27490e6ab631f143e594a0ab5f157c9ae55ad8dce1e12ad5c0ed043d56a622095a78f8a544aad2c32b13d9568e1958b18aa6b54d455b55a193e20cac590552faa5e2caaacfc4e90d7d567604b82d6a6872f1c60b832516bd22b698888ad26851e2617a8788a59f0364256c165095920de41b81d6a08b1f642118c4d15e2314c62882210b6a1d5c0d581610e1e52127f3c5530b42117c2418c0b1812303c9678c108f13411416e8fe68e731f643c48738aaaf1c44aab80b8ab3329441928a74895b113c38b84acab2f2d741928c14a1cf439c0365583851a37d2873c5ff0d7d29b65338a6514d2154c2d08a6b0906439c536552d94ce133453254d5824e3822220c06d088217fc2fc86bea5eb154c5df4441888213a403652a187662c5a596cfe5051a405a500d2f52541181614a829b1f1d1106acb844100da28043138b2d143a19ac35f860500da280431386bf099654b4ac182f500da189c34694d4ab2f2804596844100da54b43458a11141e197426685ff04ba560e50095832a59539ea7395929c0f0b74703558380da189c34685d91ff20b741799583197e3c3281fc7d90dce40faab5c0ad080a04fcab546058f961f14302552d88822cb44f553bfa6c254b2220c06d14022cb434685d90f961f14220832714ea097494f8c15277e305c3358707215e10443d2951505aa564e8aa8dc6a77f1a3460480ab0d16302c26880d3044a1974876c06701fe203c40688cb1146484460790ed0947164c25150ed8aa63032220c06d165a280431387cb0f8a11045e3866b0e0e565a220ca01165a01b43138a6304ba564c5dc868b1776019cacc844121da0e9c15c82c1009e01f2876c2250aa65622397c06717761344112855308be56245df8161089e43b439793beab332cb40368a010c4e2ef437385930bfe1afc301935d0b76398aacbd4a10d7d565609f81daab272f1494fc3cf253d2cce1da8b32ab132efcac2c06726c11e268c18788a5a70f1c4744181a5a60602302c605294134466888734aae71c44a124e219c4224caab5c65d0b32076c41b8788aacb135426d8bc8aa9b005c00980eca9930f544744b2da7be2806036868d14022ae655c8b2d13d60c944fe4b2d93ae2ae655c833106562e4255ccb1b064e2cba500c06d0d161a340419573267a2ae45968325135e28044e2806b13fe031426680ad2ad636cc2fd9188965b01b434695731572532499e89c113c226ac11089d9018a02b459695652a9a488432e85990fb2102449c89d4965b532499e868b0d1a194c33586af1659443609f86e722192cce1a591ae957301b499e957301061a2c3468327066229345998ab900ce135405380c51b5a1abc3039188ab0717fc82286b1209555ee0bb83a4aae7020c036868d267a5324a9b80c52ae654fca9a957b2b0627ec3359564ab0727943ec92ad0766279cabfc263128155ee346832b00ca2e4c26d80a91b5a1ac46d95573818a020c3458a4b139e2c7c58e8ab72a8e13540548dad0d5e16ecab28db10b322caaa64c625299155ae2fa86010d5e466aa64c7012991559620b90aeaabf))))) (q (q (q (ReplayFast.packedGroup 6 0x46bc370815b04262efc27680d727f62ec4ac288d0870f14940798137095225941c38ad29767104447943878d162ef409f838692cb03cc09b8525176e2b4c2748bbd0f9e12a44b294170b4608dc0368221027e1a243e587cf176649ac1da86f9069e280437083a502ee573a5d7c3b5175d2ede09b868b09522ef4569813f176e0e1e1108b9117762e8421180d90b72057c0c2882110ea1ffc1c381a503520d0406b8bb0976f12a455c83b50f9e25945de806d044204fc5d9c7cb0f9e49ac37c9297069e056c0bb86e1030a2efc27695d2974f2eec5dc847317812e665eb8bcb08e62f8a47ac20d0b8d149607981370d1612a403687cb0cf21f3c47a83a7228a2e444b78ad3177a2f1c211926b027e165c37387d9252e0d3c1098177177e1c3c942852526b22f04276841d0b0646141fd48f581e62b4c5cc80f3026e2e9c47a4bafa52e05dc2b14ba78f9e12a44b2822100da2f1c5de87d9027e1b9c68d8bbf2b9249aa5ccc0f315a612a40798137173208dc2748ba711eb23d409f8bbc91eb2f1c5de87d9044223d25d3c4a917320884344806d0f9e25941da934314021f645de86e724d60d3c1d2813f1a3605dc5df4b9984422ae41da8bc70fb22ef409f88f58dce34445d048f38d0e1f2c1a995a8826f075c5e140f3a442105c47a92ad074e48840eb84a900da19e41e383b308122e9c3438689173e54d4a9782210fb22ebc20f87590352154c5cc81370b6e1c3ca1288f311e2208410494d101e606225d7c9e92b462e3a5d3cb9b17f22c9c5d587d92afd2e664f98b2306562e625cfc4e90cea2e7a47ad221082e23d25cfc6330d7d23d692b86890d1648841fe92ad074e12a40368679078e0ecca9c836b06d20d9c14188f5282e16145cf8ad715c22b645678ad10b721f6437387110eb250949b44b9f874e08845d38b9f17c22fa45d78bb7084616e406c813f02be40ca5d3c221074e1f645d386e7027e0e9c688955925412e9e1108b9717ae2e9c5d984230b72524247ad53511ea54bc110813f0fb21b9caac8b171a23057c3888d10a4af4ab425483c703264eec0eb92ad24422f941e3806d24ae2b7409f8bf90dce0dac1b48f868adb11cc0d7875b23be15b427683412929574e8e293faaba3169c8f255cf82de144a901d203019200c408d55c982ee4a5a436c1b510d925964b695cd076a2592adcc3a1073e05cc14255b7836a103ca2a55a9a8aa0fd4ad0c1bd05ad556e10c811eaab33ca41468f2ea923057c06c9558a6f74deca48554990ee25bc5d0926b02be56e41c38bbf06821412a9cc7c5081251541058436a9a353444f354558f960fdc12492d586a649aa47ad5a1172d2316a9f8a4a83af23140eb953314c52316254953903ae1f14a8d83c70792540a0ebd54903ad21b63e5840f275e572c0f641d782f654e434d84a90fa61f140eb85e10bca17a434c80e1118a09bc11b84e50b8e047c08e806f00ea21b406385af23fa158a462d539046a23143e2955a918b54e411a84a903ae178434d85e50d3203843e984e5023e0474016945483af1a6c03687cb0f8a075cae195bb118a2f1447a95a717422ee433c95b7178d075e4628bc511ea569c5d0871102be1a6c0368ad325aa2f1cae1893b00da1a6cae18bb904421f743e587c5177a165409f81851a22208c371882f0f4e39141fe85a303ae06ac5e052d58cf256dc5dc48c5aa7212a43e2951b2b5254e49dd87c52a72546c1d388f5095219e41e388c525aa5724adbc65709b2435aad4c3c72b514b565c6832d162d4926320866e91eb54e425487c5249256dc5e288f50452154c2d78bbf0b8e13945c88bbb01b248446b392d4a1e706d4207834b07ed23d6254869b2b6e09bc924806d0f9e2b4cae183b526ea154c47a8bc712771c24ab648f589522f145df81610e1e16dc036869b0f8a54e4ae18bb904421f7433c85990cae2e4421190f30b422f043ab81ab127623d4479883911aa233c6ac80cb0ad6150c5dd8471089a139426150f3977e08dc2e384e51776118487955cd848a09241cf55cb8c9632faae4cb1d065a2e4a462cb2b065a2e7a386c7cb0f8a1c32292d3fb0a4a231446453598b6e1f2c33c8597250a2f04ae48bb106964d62ae4d4250eb2100c9b4c92d0f094a162db92c90eae235447a5249a49253c292bc60b0c5d4926a9c869b095201b43e987cb0f8a1f3cadb826f178a2ef41da90d1235e494c9b492490e160d942d892ed24ae4a12924cbb90d3649243b886e70b26195c339913b0b7613648945249a492106c5e3536989521a6cadb826f076a46bc1a6834b06821f143e987cb0f9e4344929824526ea2ef403693690e160d942f5868f24ae168c28b8463279d4da65d88ad3044204fc9b487c50fa61f2c92982452b9249229b4c59727fe100c0d49368ab932b4c09f822100da0ff420e8bb90b2a1f2c3e28bb10bd606a432081d70f4a20b42d1887f23be2f02ae3c5bb1ea55716305862cab6f54e43e295b6a4931f143e987cb24a609140369249178d570e3208670ab830eeca8d55b78766546aad4cb9d065a2ca28b7c69322dd56160d48838aa7312a4933c69b03264f7c93344a980da12a4a7d855d0d1a25cc34b8bdd0d222fdc338941517f21f642a98bed2a7222c49c154f182f6158a9e0c55b14dd4db62ae8bf69d3f0894ac24bf18fb21b9c39a4a7389aa12b2458c3a72ac5) (ReplayFast.packedGroup 6 0x2ecc601841f0df230243458c0b0b721f2c33c81c507fe06a40628b3d181a04fc0e9882d10fe22ac46987ff0ada12ac0b08c1108e2303c2d1850f0af52cf660487c50b5a24ec35785c71dee082c2c791e518212cde506850512ae27f2506c0f30a0a255ca37806d0f961f14193895124d61be45d98a0d0e720b1459b85d5138d2cde036895124d6283c07987c5038a0ffc06280ad1d4e2a4450985ad12763aac357858f0b8e285c10591e4952302b409f85951cda3aac1b787a32b2529b6239903c92cb30541938a1a92af105c91048a581e6141495688a50d0e488403687c51d8e54e41b387390cea0314ac948a5878e064a419cec729020794563469d9e2a0b8c79345258a0a03cc03687cb0f8a1a6c19485250d3a541460a95c3181225941d6893b17fa29b441995bb15c920ce079832900da1a6cae1893b181a0eb45fe8c092aa6088409f80ad0b2a255c0ea8833114a465a536c97b0f9e133c5d7916f1815259634e80f30a0a1494036869b2b8653ec1948c092aa630543ee86792ada1b8c26c93f692af06940d491bb18051a7629285052776499a292c50524ce03cc19483330f8a149459d81e529d9149634e80f3065214149338c09182e19643ee806d0d36492433c94fb2b8a136489286a10aa613944838c0f0a4a302a34ec7c50a0a499ca8d80f3078e1a7239cc64b05a91a763e2951b074e0ca41998679167a2cc4aaa869d166a1364875870f0aa62cda34ed22107fa546c1d385930dce1ce2282c68d12ca141454a850512ca1a3434a869701e601b44ab95c50d3a570ca0a84428d3b2a349248a990cb2110c2a98f3715211416346806d0a0a29b4a7c95c3282a53ea282c06d01e62594282868d24921a3434a869718be31ecae284430aa63154637845f0cba1a72536c7cf01e61a344b2850518f204a40368a6d246e2dbc34b8c5f143253ec2a98e9f18dd2dbead9944c8a0b1a3403685052b8624eca7d48f18d1a570a282c0f312ca1a3434a869700da492428288f129f253ec2a995c508be2dbc6318c5918e2196c34e4b6f8d1a571432c86950d2e154c22f85af0f962dbc6369237226e16a42c68c5c98db1a5c2a9869508be2dbc2d787cb21ee44dc227858d18da381491b4b6f989a1a7462848f180da1a3492480f3066a259434a86971422287432c88f10aa6571479b8a1491e31f2c0798965066a141450e806d0d1a29b491b8b6f11e2283a5b7c40116de2832478c0f3066a284c50e86590d2e28442dc806d0d1a29b491b92470fba04a43e586790f9e40fc49695b316de2824ab98a0c8a0b2594346806d0a0a53ecae2806d0d1a492407986950d2e23c46318c590cb6154c6388f3788be1a72478d4f900da1a3492480f30d2a1a5c3e587cf0cb248dc2a9845f11e22bdc34e8af291e3196420290e1083a1bec1a986e10a12149c89b85990ee71644629450580da1a3492480f3066a259434b87cb0cf21f3c923812914da284450e89c70fba48dc2dc8659080a3cdca9586fb2b6628242108711075a057c4788773083a0d4c37085050a1228549bd8a168ee743943b990de91e3168450b92e7141d1dce38884210f9619e43e785910ee6285c478850910ee46c43704f378fba1b9cab58a0e92cb10e44b2868d01e6547ca8489658d1a259495680f308720f1c4b74b05809a05e2505cb052421259621c92ad244201b434695c512ca1a5c0798679082e10241b383c70106282a68dc7d91a3537ce17a82f31cfd259621c89649a37088409f8d118dce34424b2c68d01e60cd419986970cf232bc91092ad074e0f1c20b94a313a62594269865921ad32be1d992ac995b1b9cab54bf584424c2a5f0d3d727a92f5e17a82dd1e6d2dbe2078b6e976f0d6c1b182c096df0d4ca7f45a98b523812536c995066a25424e6c247048a09249cb435586aa27324b7ccad16dd2596a6b8333066a278a29fc4d500ce14fa468c3cb255903cea7d855d01e523166f9829b1f151cbe0d58cae8a7f113c42e930e895f182c31840f3a9f6157c07944ada54a046a05cd18d017112a63e587c50d5e52821c3c3c92559075e0a381a28313091412182b681e703cca7d8a630a36075c537868b14ce1a2434384a90cf2154c535845f0312505c274952d14d9062652f80d9135a231426a93b3095a2982079c0f329f62f142548b9d03ae2fdc3458bdf01b21f2c33c92ad0aa62fbc0c48adf0b5e2f4ca0b84cd2a6e12b49d98bac8313113c0b083a704420e1c410818900d60f1c594438781b216e421188ab118e1ffc257853f034a06ac23884ed17e903ce0eb84a90f8a19e4079822d29f6154c2d785c727c605544368bc30d161abc49d8bc70fb22eec2dc8b91177e2ec490884230e1e1d64582415bab4a2e4a09bc5e10bca1a62079c1d7095201b43e780f3070e04dc1d388b1228a57345c88ad30d16108c93582211776234494b85b901b2056c0bb8801177e14964659210826f04dc3458525282e16b42a98bc70fb256f2292c13700da2b4c29284a9157201b45e387d904421a2c5c8896f177627ac211926b01b223443458bbb0b7225bc935872f2a922e840af880091a306940d5950d17811cbe1da834f235e5622292c6890d1625bc4f5926b0dee55b4357872f17710e1e07984a900da1f2c3e781370d1614941c383a7228a57345c88ad3177649ac21180d9044216e437c834f252e)) (q (ReplayFast.packedGroup 6 0x2152574c13117f505b60de816c952308dc07095689417026c5054a8d849204d48ad4a6d8fba4fda526c0e10985015e02b8884941b4dd49f34a0b8c960b6a4fec5f92b8926be309845e93330834a9148ef8bae23ba4cbc65721ad262e106955a91e717d4ae248ef8bb21a62442c7d30f961f14136486d8c92121a41dc091011e087a419c1a123d505a63e98315062e05a2416c7d30e7256748da40ed8012002c07646d380aa118a31bc70f089e392c2a141e38122078a2d4ce071bd515b632582d68a4b55d416e82f52095141608b80df04dd0d4e04d821e84db494c14441d7a2ce075c00e41d3aa66074a0efc19d043d07760ef80c683a703cc28281dd06a6074ca81952683a703cc28281dd06a61f1413681d286a7074c07981dd0a0a0d4cacc86870d1201b49dd8b9e86a707740e9850500da0d4c22184e90d0e08dc31b94170d1603cc03685d50cea149481c878906c6090c4cc4525951a13345454353a70a074a0eec1d30a0a03cc3e285250b520c941a981dd04de2e1c11a8437106610249dd83fd04422d2c5c487d90ada16645b341dd86a601b43e587c503ba1b4c20d95c3201d1b4e0e981dd04520d4c07985a90a4a1f140f28c79084614140368c7b0fb21b4c0aa886d188e1d6411487c50cf216bc2a985c718de13942db870f1416317a369c7c503ca492463c8c7b18ce1b9c3ec87cb0cf2315432e85930da631cc2da87570f0224b441688ef08021c4462390f318691b4e2d291650da644ea416c87f0fb21f2c33c85b50eae23bc387871118de30d487983b5235e311c1a091de83bb0d4c2d485250f8a074c0f28c790a0a0772397c20b26bd1c3610983a083bb03cc3e281e515f6088403687cb046e0774ae18c55127602b463d87d9080a166432e84670ada31cc62385a10382171c784858109ca19248f841dd81e61f140f28afb04422654211806d0f96319c09f870d18f6570c62a80ad0b2a07743d587a70b461be4639916f0b6a06ac62f81d501b220b4417883b11a605840af931118de30d45998c4683bb03cc57d8c6718aa1654056813f04420ff420881dd0e72311c41682c5035221fc54883e312ca1d6c79a85a318e51c364d78c548b6713b4a0245ab8aa605e21a9c3530e5e1a1c34580f30b52074c282806d0f8a4cf4adb8c61132e312439c926b058a16cc9cf841b0df216ac3868c57090631d43578a6c8b673184274941718ae19d447943538e5e1a2c07985a903a614143e288850b66074c2ea80f30f8a074c0f2872f00da265c935868b0b661a1c2828a0d046e505c4cc867506a610742748637207116ce397868b01e616a40e985050f8a16cc442c3252b2e2b245b8951b26ae4eec204822107662e2c5a68b43265e06a40af8d59110916ce39786870d1603cc2d481d30a0a01b43e281e518c2265c93585b31766262c62482c509d2505c2d18c57090631d42668a6c8b67074c27480f30e5e1f140e981e500da265c935868b18c21a1c28287cb046e505c31b86750b66315c4fe84cd083a40e2506cc61099a315a397c1d30e5e1754a7d498b8d0e0b5416b8411013651524b2c035018e254600b81588e5f074c39794fb12ca262c4a88afc93172594a7d872f01e6074c03689511315266629885272929262e343868b15e613a4a0b85a10cea2bc457c84830cba11cc266910092cb1a1c34481d300da1f144b2951a91e71afc266903903d6455408d91cd1b8d1cbe34386890b52074c282806d0f8a505c2c28999173e168429885530a4e0794110868b01e6108c036867911e6262c6318c5918e231dc2dc80d9099a11cc0b0872e931701b411081c50d1603cc33c87d9208a15b4056865d08ce1f2c4c58c4525aa52524ccc1d3282e161411b85050d0e13a431b80f30b521f144cc951b26ae0da450683fd074e0c9420483c707660d9c5bd8b4f168a04fc162815f1e2a0bcc97e4a0da82e1f14a8d935706d60ff42c2822101e60c943ec856d08120f1c1b3910d169126660e994170b0a03cc282806d0f9e23cc5068999268631ac935813f175e30e41d6815f25fa02b462c4a0d80da03cc28285a911e6074ca0b8585046e1a1c2748637044207143e587d90ada16cc2b2898b24d627f462089af188527f61a9840a93270eb468d456da65e06a42b6888505f64b5a4c5c2470492264c205898a91e71a1c34483fd07fe10144cc8c4b11e617aa2d4c5050b5214944fe8ae90f8a3b1c60949fd8b52149428289fd185a074c9dd8c1293fb088429285050b5230ac07987d9183619742cc80ad1272301c9f88c12935f1f6465649518b5e505a2d4c1d30b524eec4a84965878e2e7a4a8c1d30b5213a4343806d0cea1afc3e2951b0d1201b4452c3c70c6517562d694168b53074c282806d0d0e1a2434584e9282e3f9c22141d38b52074c0798327064a26ac28293df0a1d16a628281d301e6143c4d7833127be2932287c9b3064e29d20e9c50503a62294287456d880a4cbc8ae941c8a1f03cc036946f0a1e0c9c4a8926b143a1a2c50886870f96283c33a865d099a15b44e38443141e28442d485af142e120ca88456d8cba07140568599018a3c242dd8efa8a1f27f4079946f0d16259460580d3182e089460484d10cba02ac87641d38a0a03cc036895728de283459b897b24d61a2c60580d3044a1f2c3e286f91812134405581d30baa2b920e9c97b24d6) (q (ReplayFast.packedGroup 6 0x35ac2fc860f088e002401c846519d6151407b8d8d09c2349c27d44e18bf216e445d88b709c21a6c3168555256d568601984470bf236722cec1cd0b3913ee2da85b7024e13ea46fc479111a237a225c5350895566e3f2843288fb18ec23e465f8ef617bc32f55998e72335426255978b464dcaa51c4290e3e1f52430c22500ca218230dc7ed25ba13a4a5191d322c6400ca4c9039295116fe04f85be80b7016c30d558988361eb2ac2c6250c3e17aaac1c7ed0d16171c10784c6aaff01b48b15579801e00640615575a28e0a22ab9c81f2ad745c40f7461b8c36118a368c7ef0d1a1b4494d9221255a0ecc1e38417081220f4aa98cb52ab154d634691912a6a0c72ab4c5df0bb218caaadc5db0e5550ce2f994328da31b442eb85d90c4e4884956868d07661024aa982d92ab30c748bf80e7050d554e00880e3050e4642a9cd1852a72121a452d09720f6125c75f46d78db61b5c3ea46d1a55a1d4c3f784250da252e445246d1a4421a3495686d10ea654b48c8955181c64e461f59390aa9317fc2235547a30a54e6071917eaa6f14ac978553581c60b62a99d2450c1e1b4c02d9190a7df06849f7552f8c220a1a368c31d22fe014c15586112a5a0efc14346cf8da21b3c3ea552d855649b2a95d2f1088617e494d55278ec60fea0a9c14902a64a2aa91c7e723a54aee06c92baaa3f51343dd8736aa3b17d431651c5827e06148e28540aa231c6c38c85eaaa1b1fac1e59272aa131f9c94887190de61d52a83c2370fe247aaa7fc3d1079a18d2a7dc3c525ed53b6271868b29af1fb436154d18fd6546a9cac225272952fe3f283cb2a8d52963ef87a4a75f103c9d754a381be38faa50c68101a223faa48c5f908912cbe5978b5aa5434a84830448b8c8a122aa40c6170fa951e6a5c862ca84b509431a4b2f965e0cbc4eb547582560c8434b89aea8e7508c00e928b009e0c82805c28d0532402aa30d23d0645015602a846086231a0418888652899515688991390ace44caa26c7dd0d5118de33f87dd0d52241c48688cb0c6d467e39891830f0522ce0b581a2828300ac12b919f028118de4598636a84b0adc308862ca48f2f149238c78a82b17843694d878bae361a9fbc67f2ac14fc6232805509894f9e1118405014e119a9eac03b08894e7e3268482a72f190c33753858f961f0435e537b8f961f0436053758c4a187c8fb53698c42189c8fb535f8c564d663f386c2a687183c318533da8c20942997c2ab29dd4c4614d92d4a61f07340e88f3ca5bf4b7c760530b8bfe19b297ecabb16be100c5a352ed9d820b9c8164e3d8be638f28a2d593228931863578c609f171f8c7c54dc78ec6371a5b7c22516dd43563b090d491e71ab447952eb8e4656ca8dbc3ad236d4b9e342930ea5af192ca5252d58be251d2868c72921a14a7630d9550a4171254a5f48ff89be23fa383c7cb0f8a182c80787070f4d24ee5a88c57075630c2256d20b095a24ec9ae5039805a044494e47078e0e40e2950d005051e3eba807c6ad201d4a7697680c6a52f2d4462b83af1515455e11b85c6a2a700340098080a28b454c8a2915705ce3b0a942c0332a413cde7fc8f371e192cb65969086a4cf003c00a8080a4b300c4064525784c64062905c4ad221b17fca1640c98c020322256c4ad221a477e274811aa36351cc88c5197846e1394905518d81be045a80ece5f1fe60a4480e50458c2a0a0a302c605208945962959446a2bb0d2c93851558a521122886d10d127608dc2569507088545168a982e922ad450680f8ff90522399289fc8ef2b854436256959b2b85440609985149d3b3a541488e9ca1db08d420b924aa1d7011c92c50e59fd63c8c2908ff68c0b1814ac18de8a1af0eac5d050af86fa0e341bd4f8f9c2637e46df4df58be6427a14bc2971bd238ac1478df4852f42bc14b829d1f1d42be7df82912015411670d8faf0522401281fc00d28f1403636486ee9c6f38dc7e78291201940f670e8dd905d237ea81cc6ff0c6540ce07084e5046e047a817d08905d2409a256c4ad0f961f14a0c951d263512b663086af0cd612b2807c60b0bea18c253ac32d14e91be63e587c50f4e42bc37c926a9fcf1a3c8f38a4c9f1716b42e34f3785ce412a5a2c3150ad9199618086648dbf1b7c5a24efb9bfe0ba46ee4eabaaf20bd477d82f32af1381e7558e069e6b3ebc81682e921353c56ac980f29d9f15742214eaba27e40bc1728fb09cdb408c177906a9c970bac8a0902e9c0f408c83582e91f493816ad38a62961b2c3426c84d315fd2c3658384cd161937ae121825b0039371e20883f89ab3432c1808fbe9a373b8c1808fce995b0ffc6204c758fa631c6099851298db003c00c80c698c717cc0e68e3c98c3190462e4267824a099a62ec5ff0ce131262fa8670988f24243514c458f8a1f3c615c6ff0ea909ee1da95cd04f520161738804982349c4ad0924c906f20dc3c34a0b86b20dea42ac60910a90b6e3e9864b05b6282c04b821e981f169c3d24c0b9d9e03d47124271808e09c2603c15503e9300e2d687a89767169497547738ee631625d7c2c107220aea5cfd1290b7644ea5b7c221138d2d3e16082b900e20a2202bc7d300ae4a741444b4989aa31325a2c1390a2d2d0e2d187a48e1b0d2c38683f6967b00b403e4b37943626cc1d68a08966716bc9954af3801e00640604855808e) (ReplayFast.packedGroup 6 0x52ce06f8320a95752ac222548f8c8e3922757c16b2a61392e1fe82ed1d5e392a498c3fd12620bc4a6e493192623ec417e8ec2a71703cc35e5349a692273c03589aca69301a40338a4aa4e31ca4abd524b822a0674a7445738c9a15cc24452318c4a54428d0c2872486014c8bf515d8aca16fa641d48f0962111c004800b1906118a65bc8b909fd32ce2fc87fc956715bc28b4ab184e60c82557c71f29f5119e2c8846688bb1a2c22e84c695571fac8d04aa785a60394acc4a9796be0cdc50e4a89860e530a541c1f1196e07b2419c231106529562f085db0c6524e649c89bd14e20cd455986d1152d292636c8358937316ec0f7493988722a5a440c7db246114de29b932687cf0f9c1ac48798be652ca0fec00b2a91041e09394270b9a52da080c10103fa041a432c42102be20e2186c77719660a54686430b861a2abc11c830b27722952185c30b137221e44328aac90f329a41868aaf04724ee452a8a9d061626e49f18a49014e088c26e865b26910c3643c8aad061626e4534830d27c629240538223153a4f7c32d934914a921e643c92d314a921e618589b910cb4f8c5248a69014e1b4453c8327018a0a2c4dc808300d2369a1b0c32701a2040a186c36115621f6418589b927c6292453480a70446488454e893906190d8618589b906c2220455643618fca132c1b08aa7232a0e16a7a922086c30c2c4dc84d115390c2e534843908622abc18582c327c6292453c82c5151257949ab8269155a2aac3ee868106520d845588865080a19649c58c4712690d869ab8aad0d0210c455787dd06160b0c11a87e522ba1d8c938924b03ca2a0c1a08361074e295413187110f4e0e143298c4710f157961858a79058a0c329f6cd87249d10c611a93ec861b1024544430b846a0c2c8f78a6908620ff41868ab110ca0c2c9f18a49155e1f641d9840915124cb443f892d283a196455693f98fde546a218c30b046a0ecc218430d882e0c2c11a83b324950c2e18593bb15610c2e534830b155a0c34194843914f121969f193f914910c36541830b155a4e3452a86590fb610e453c82630d020c3443286a2a7f3166454e538d8fe20792185c7ef03ca29a49c687ef2a360e9c9ab8a83046a29549f6840908722abc5448a790e22098c185538d8fde10e40f28a79064a2952440c4dd15390c2e2008759058a0c2c101820507c64fe41c4486985a6219e04b8352861710041628759061621a4433887711024e341c455e3876643424acc95900394f2e3228488a167188c31485ea995342cc10f4971848e45144b8462fa7962fdc32e8ca88bc7178c2ee862eabc3179c2ee866cabbf175c23255dd8bbe176431655db88561fb434687d497f710a40b78bfb2bb31c7c1d055d7869a0e72aead26b0d79574e271932aa81f08f4020817f281d02de01381cb016d573e2f891c725a94b3e34292cea61f4c3c73781cf1d6d519e11f80890fe5516e35a8672a1d708f4875501b8bb246aa69bc5f31a6e4032429c03528cd173e09385210d9213fa2e5c5ff28b5172636884ea859702242e785cb0b92214c16545cf84aa406c42285cf10b60b2a80dd01b04a957363f786bcab931e0c3dc86a2ab7b06dc11685a503e156ee2c4893cab6f034495a48d5841a47aa2b4c5691193235446444e187961382ad9c42b0d2a1f5249cc5990cba24e2ad4d26b0d854dae1e392249c9f0d948d74a158c1e117a0dfc5a3231506ee0df81ba917700b445d4531a6d61e1225fca150a6212fc3f487e30a66180c3854a15897e342437d84be8a63285425f85311c9d285625f8a150aa6342250ac4cb26e6455c2db8a1509b6314250ac4cb26e616dc50a55818b8e08cc2b15371876648928d0c3d7046210d28ccc1e51579460e8c187309c9f342425f4e3f8bee1c2a0ddc1bb0039330e1d69198946b50b408d4a2d842a160a270c417086912fe8d084bf09c228b471f85b50b6e323c2db85b50b72326c26c84db194e330c51a4a2da34216d42db8a2d191e136426d8ca7282e28d2516c4bf099628b49b88e4e945b46845165411a822171a3b2c7650ed217aa25fc4e12b0212fa64ec5f30a3a1df480644bf899612fc9b98c9d0b6e136426d95a922ae2852ad4c5b70fda31ba64ec5b718a128b62dc85b7190216dc2dc84d909b63274a0b8a2cab4b038426344e78076112225fd1a10b7216d42db84bf2b4a323c64d84d909b6329c2738a34897f46842da85b7097e569464744bf897e56962708e3f8b42110a25fd1a10b7216d42db84cb193612f42de84d909b6329c51a84bf0c8a1b0225fc5b70b6a16e464d84bf23ce38faad1c09d09115686a5c85ea82b3003c00d815892a3002c4a854b58c1a1c842f551a189c256026fec191107535a601c8095018133de67b84f88c7f14a4978408d8b7216d4046863f08fd330e34592268a0300c46fe44e189c217e42ff8d990bf2176c6618d890a024684a908d90998714a4222935d001a330c28a84690a8a35a28d0c4991a0d1b4e25f86d29c77213c8dc44798b7216d423c4d6b824a0e0471d48b78b6a22da27cc5b50b6e1b2427c4d27a96a469a683c5b50b6e1b2428e8d07234213e2683c5b50ef214742cd48bb812a007245bc7790b35138627088b70bfe367c24e849919d6333c6ca48b789c2110c952852f19d6126c6ca4479811611e2270d1711a0e568466284691b3a)))) (q (q (ReplayFast.packedGroup 6 0x1f3c4e6824d049e08543e585850029099638b95ba802b092412383fb0036005400c800f1336257c4c68953134e26242dc81a9044609944d085590ab626a4b1f895884cb092412383fb131a107c4cf85e9003614f40b285151072160c46e893d1349093e33c801504861774122800f0aba157c2a995c500fa181415d896912ce252c5398962849b091c12280bf0636508c10780cb0f8a19e48eb937f29f2090c1268af3271e093c2d695e1228a25cc4ad894d01e625d4054822309ba2202127c00f0bba1122126c7c509d6177400785c70b5e112205fc0bf12f507660f59416830f3a2c1708f9683030b741798ea682b301940c340f18ec21ea205fc96d017e4f7c4b040bf86ea25541cf897706ee03c41f989791292006c1218247075202fc0ac81d92a1a06044be90370aba56d20c0c39f12ee0dd44aa83a9049a54344ae8417130e057c1f98979048a0dcc381897f027e165c796829103010936a86895d06ea255407882431f860dcc3818f19027e25fa0acc3cb017f0a2c1ba895506ee0054121800f017e093441b935702b2253a126c0bf06ee0914123824d1ffe0a34811424d849a093c4a483f312f20ddc1cf8977017e0b2416382dd07ea10641a2834304c91066124905087eb0ddc122900083b309241218245048e3edc850903107ea402205fc39f12ee0dd44aa83a904860064123800f082a07641b58419046a02fa0ecc37512aa0ddc20b8415130e07644ae439f87660924122839f073a1f0c46a4375849209141ba95f712ed0dd60e483c906ea25741f9897922ee261c3ac8985046253344c187dd06ee03c412185dd0bce09144b6866f0cb21e0c496887f27fe178c7c883811f81178e1bb898504620f24a6689830fba03c41f9897922ee261c3ac896d0cb21e0c496887f0bba179c33783751302178a1bac2490486053420a8374930325b41f98979048a25749ff932d07020b7480345e3848e40d416e90628833090c122828b299a178c95043f585920b1c1a28343049e093413240f181e20dde1f9897912da10041ff8987083225720acc07b00ca377a078c0f112ba1b8c12482432a1a10544c2837b02aa25fc3738419130d03c63718249048605644c383f512aa105c1bb837b074e0f1c1d9813d12ee057c90d896112aa0fcc4bc8015001e253c03d8065197603c470748378486178c7e743f582b245dc4c34159838a0fd441b81590aba25fa4bec24904860de20acc6e30492090c28d815907960de241bc1c907e910de3ed941c87eb1b8c1248243130a1b9c4bf81d912aa05441e4837883b307642cc897c83b308844c287d907e625e43ac81a90492090c0ec8961078e0de409e896d106e19744be41d9844226143ec83f312f209241218245075e25b40ec83f512ee49c41d9898106f205849a943f587e625e44c287d9044225b40ec83af00d64d3a0ecc75903522084411887f105e244c99681d905de1e1a0c0c221030249fa1f9c249048e10241f9820b086e0fd2b0ac22d0b5e07ba939c3b324e50fde3e487c3081258541fb534b889e4d2ab02c611055a4952700d4c51c0250223a3c73d0e8e1f52ac2d2f10d794c3eb028eff092e440a943c7670ed65612875c60921d52cbe9879286936f3b7c86981cd1ebd24a64948b2e820f072c08344cf89ba133c4db54f78bea19b277dcefb1c5947be38b94f698571f7c61544338fd610cc1b191eeac8f1f2c3d452af8a82080495756458b763bd2b21c7c90f5159061d392acab7753dc46495baa90b16e4a42563f8fba330ab1ec54f0e5553de27794f6ac7712b4a5956398d161af205fc0bf2c6b3a94b1a5637a0423e8c1749062ac6b40847d182e71d6958ce06f8ab091ff0cdc47f56318fde49ca07fc80b01fd4df6207937cac5f1fb427486c0a4ff100c93f54858d0a5212b16c44f25cd58ae1e49224a06f3f0c81b82e71db158a638f839ea66b08ec014808b26690b2e01482caa38f00942f891c704a9589e25692e084e31824138562581560402950cfbf2541588e38487ac8c371a3430d5621881e4c62b0fc40f05b1587619b80d30cfe23fab0dc393050d586611593b8ac2f0d9c8a2541d8cb25072b0ac20b0869566e20b959aac270e4c3ea44378f8210dab08c3cb2449583e3ee88609cc73c2c73180f521315836109820d03e1582e34584c08f5f03ac3d751ef877e1c7c1d0820d23dd58263ef86bf09521af2b03c5d70bc2187caea5605a5e244b236dc6db0a21580e98d93d503dd5806115841503e13a0e741837cabff1fb494d47978f2e1e3c3ea55fd8bfa57c2419c08303262ae43f78832abf71b5c28b55f98f2220f2afbc3bd24d157d63f8883290bb217497355f389d2535a8d2cb93163a0cb45e8500b8c2e1c746924fbfa01646947df46418c82190c3ea54f5a9ea09baad5c83b2b5553d609481d32965439e34694f492df25bc87355f1a46e17ac323917ea09b0e5c82655efa6a208a410f811d017645a2af6c6410c8e4b8237ed37f10da1bf2af5d391085e1f5237ed18506391bce37986fd0bd557a69bf9184abcf30341968c66abcb01b492454b78c8e52da609c08b016524a64948c130656286291dc4152475566607080db090d55ee29e84fc9f7f402c7df54fb8d7e074c33a94f58fc21b0a547d499018d0c2e1858a8ea9871f0c3e786c2a96f32d416a809706414aa60b092a92811) (ReplayFast.packedGroup 6 0x3b7636786d906f50b8e17894dd05c63a6e178914c9bbf28a451086e71455122e17894dd030e191c24585f528360bc4a6e848b0bea061c32394591bbe19c417894dd030210ac1268fc908d23f14533c5cb230254ca245cfcf05e3299c17a82f109163b724aec17b0a36158a03dc02d055a013c9cc895d00f5299e178848b05ea43824aec22712b9129e0bc821e8917207c0c08fd10d1a3e5c32382f305e20934770953523224dfc74d82cf042a083c146933b238e17d435986b514ce4cfc2f5860d0c1e476c24584a716a53b860c08fd10d1a3e5c32382f305e210ac12691c70bea1acc30885eb0d9e1b5c7738ee10cea1dc449091a90f521c8cb028dab004a0a6c69b8521255639d28e3c2f305e23b8a8e1d345252146f632391758bfe19d2850d511241d3f467cb864718b93e863ca86ce9f2f0bc485042e38bea529c0c342df98aa0ca460441fd807253aa0c0c18103fa537417182df05f242f47d042e3830207f4a6e8fd105c642f47cb514f851255d40da93b69d0b008c6b1454d8a9a11820c3c18705be0bdc74241fd903e06048a782df05ee07f4742514f83023a2c17081fd1f2d45367e782f71d2940ee2eb82888303060417a82dd05e2207c85e903a83030bc417982f51dca07f40c050bd997e17649524edf8bea529a08ec22f023907f60fe93a09dbb0bcc9518ee49db753a40efc19103bd129e76e8edb094e3b7a850c81f030141462fa8d3d9a7a18b2826c97f12c540de0c890319076030a817d24b29d229ae0c8821e94cf093431085f50d664cfc2f5477f8ef21dfc83644199f3e3f6c74a8fed08323fca530ca6114be299c9678a6aa0473ecc8a6909ea0133e9c7d68fab102e3a1a803d09720fe3b0c40b9090800b001442650019d264f1c7d6417182e215427ffc79129713f9e3b2857a9f871f0c3e786c0800b009c40e880700092a3604d8a8c9f6f04c40bc4f99a89e2a527c8cfad20560ba484b4ea797c23a9a796d0bf039a3b42754c5f3299d00062f880009d4f4f5c83148fd91ca23f20fcc2f303f13a762f885f31f11304e3bc8d3683f303e401481f91825393e098821e982700a460948998c76226260bc32d182d0dde3c4837692bf4c04050895f1f520b9c8134e438fde544a557d2f7155e1834319437586ea10722bbc577129537a63b285808833009c20c4dc1884e4a1c3ea4817824e07340138989102e05124d3c08b134d360e7448fbd039a3c620dec1bd23a9360621387cd0f4a10726bfd295276d35f612e8674946b28d435f92a31af3516408d4a35903e17fc51a4d6d841e4c4a6afc42922e9356e0a3814f086934e611780df043d28b62408769145a132205fc34b081202fa68ac2cf037a4cc48bf4cfb8bfe57c24d4c5971351335e204962a97f714a49ae46fb8df657f21e2c115021a05ac1e29289043e390c5fd904d2802026c0e14cbb884a0e4c1c883532bd528361da8a0c981f121c242864d0afd2bce08991e094e717d44909396939b0e9c97484411c3526a63ec95ac8a6306a43ac85308e270f941a58dc089eb13d43898540934f46e40149452934b17842ed863093431824421499b8a5e52aa11fc089047e01044cd499f802e0b624cdd3631511263600482849313223445c8676930f009414e8d36930b0bd414d91c69307184431848bf8be622fa4c0c1552c012286008807e8ad717942ed867089570024a3e44a1888a110c00491bc88e706ac23984a1114222ac46984ab0f7215aa07fc22501fd1c362d1915687ef0dac727416fa42609cc975825b04ba05bc91b9380817f0ecc1fb870d07421f0405f497f8e021bd42f5497d805a2cf400e810f107525ee29492b692f30c3c3dc932280b301649bb49778b224f9a4bad35103dd25ce04f865105ad25c6074801c92db4edc08b45cb8c8a17fc30784470012002c2318465091212f4a5a876523521f5431687df0b9525a609384fe83bb00d404881dc92cf1af44b1c7cf0f8a1d524b0c23b267903fe069816100ce4d2c07f4745844a019c962944c8e77184412285f70e8a1cec367864f0bd5184e3099480849f093c8f7495f92be0b74754495f9f320b84747495592aa453a4aec42b293247ec9cc4959862a3c524aac2f305ea3c424a9c02b0d9650ca4a7d27d1bd125361248245077258a24a5c2170fa910de20084368487090c4b849498fba531249ec761181d0fce02e92fe82d305a41f9430da3860c3222ec0e908b90f9e09a83e690f300a443c492d8a663422270c7eb09c105be0b795d691bb138cac148d581264e4225fc4bf19f5232625f8d7e910312fc6be4839897e356a41bc4bf1a7120b625f8d148e2f12fc66b4615897e36022f4c4bf1ad9179e25f8d788bc712fc6c14435860a005494544198a3e482a1facfe72b490fce325882c873f1f6485e40578c2a015a1c4c3ad27590dde8178fa886eb05540f74345891a3ae21a1c2631be10b9675182e51d0d0c262c788ac859308cc2e342c78fc64cda104c4bf1abd06be388815f084616d40d78209247221ec1848388849b17740078446817f083421a40199d3a36ca00ac0bf048a091ca7c942326fe475c18d824d002a006412185b12bc255e44b84019841e1f149c74015817e091400c86fd017e53e4a11824526fe091c8eb831b041e1f1400a938e849f232449e4015817e53e4a11824526fe091c8eb831b0196)) (q (ReplayFast.packedGroup 6 0x4b040718219042a1a34182801508560b843cf807728e6054c3f092910dae1b640cb813a8f3f00bc12e91d725d20b86017825d23ae09dc960805301c6086410a80cb25ba4afc3468305002a10ac0c08bb702a6439c3f086690f221e8c3cf92910836132ca9c80c50b021b5c535813b086a37ac23989c705e60b8407a80451f35271e75682dd186911ce50789c71422285c056858f08e529ae1b783690581054e1828015005e0974960818114d610740a9818114d61074017825d2582083c10a868d18fa1b0c40f89b898fb1fb40174bfd81f203ec6d182dd1b4929ae017825d23ae09dc96082150d1a0c1400a842b14d61f84a93929b0db24a42535c02f04ba4b040718a6b0d7e31f45fe94e698fb00bc12e92c1042a29ac94d87c107f62edc0c04a6b805e09748eb827304ee4b04071868d14d62ff4697933d00ee51cc10a8305002a356c1a88c7ca67b29ac017825d23ae4ba696e92c100a6563263ec3fb06f217f45334a99879a4ba2535c02f04ba475c13b92c100a6038c10a8305002a0604535860106c64d5c6f54a6b830200bc12e92c1042a0b041ad83fb0c8645d2533c6430e271d9c2f5425d860a005401787130fc24a6c33586470d1a10ac0c087910faa0c6499190e704ba299ca9a9151196a09dc13a95f1268a29ac65a800b00fa045499e4a678302104438942f980120be23dfd3450e4a17aa389c02f237a57fa34ec71326c5143654c8c7c84bb1c5412e4085881e021212ec02f2bfe09740c0840f291e0b041b49323005e1a343f6822d13721b0a12ec02f2bfe0b0415d802f0d1a09743f685c50d85097613b8305002a0c4c67d85ff0302097432383cd04ea09cc017868d085614341e794fb005d143635b9175268a104499e45078ac617142a7821e84bb1e441f594ca84b70c1400a842b059e0fac00e87d50276141c286872a805f00bc3df8305002a06041b7836304ba096c533869c97fb0c1400a82a517fa0c729abc35707f61dac2f54df38bbe37ca3dfd3df0f7d3b3676b8ecd09263b4a943c6d722011e6e3cd87d4a37f04ec6f5517b8fc61e92727c3ad18611efe0c0802f060a005412e8a6704b60d8c1b78e4f054a550c9c0832104321efc09d4e4f805e393c8aac55f288d393e0c0802f06ce0c1400a816f1c9e0afc130866f0aba511a727c181005e0d9c15f83132a164a1c0174bd787d2078420e49598c26118a34ed17f042a086421a915502750c6639387230bd500be017831925590f86182801508560b3c1f4917a86330f1c01742a9837616020c3cbd70d3900be15483e11c9e061c18c959326ae0ae413b827304ea25641898305002a10ac0c0802f00ee065c0c8819d043e026c9c8801d0e8e553a017c42b030253a403e9391001a00bc3a391bf06f24d8e16c85e506b14d5e1e781868633061c72782a906320ae413a856116794be6a3f80c302f220ea8f0c64d0fa90c6615483191c9d061e1f093d303a6393c15481869c9f0b041e782bb05820aa41398261079a19ba579ca1d066a31ea154c2a907c24f4a546c8ed05b10aa6579806f01be0c1400a842b021e4be48f0809322b62a3472782a9296601b4a164e4fa8320de2546ca8d1c9d4be6182801517fa4b828dfc305002a0f94168897f06f12bce16083cf15e53c9e01c93e095e70aec06f818103a6542c970827501be10aca4c80392006044c57992a5018e17640f5937d1c9137ce2f2872a90f71bccad842fb9be639ac17d8f2687c344341f0466fa48e3e5c773887a87c3060415d82c104ee09cc13a866f07aa10bc21683d303a60f842ff92f9257e17248df52f9860a00542158647281a17ac3c8840d268a4cf21f0c3e103ed19be15d827705824be42ff95c3060a0054215866f0c861d4297cc2c1074e0aec139826125f2491c43d83cd1f2d21ee504901927b6057c50c887b10524e5297cc18103a64b8497c9300a6a752dc18e534f8c8e17aa99ec42b06264c8c65a821f266f005c0bc4c359f3e0b8474a4a0994120cd461a51bfa37e0602998c7d507f61b64395532d8a9e1f52991c3e9013632d2989c21f0a9e05e2980c0df2a154be697c948e87c30f8497052ff8f221e643ea47518e861d443ea52f9882219ca69cc42b22ce34e2974c20f0432356c0d152c5818e08dc41d52958422087408f528b842605b4434524b8c8219d2535d24b14d540de932903700f91a0e3e387d30d7905163418144a5131f8c3d443f9849a05b41fc528784ba4a928fad1f50ce949f63f686bca473096caa452138fce25fca888754a41706340ca821e83031c540c051fb8292500a8edc6410f2e19d28ead4d329c5471e0da82d2a3030c849c08219012e4be416c4c15982a1f24615514d8ec630527e8c72b0c8130e64b1941e953330e41d68a989f9f1804a064fc58662029c55d4f998c32586a337d0a10cdd3e5e4d9833515293b9e7cc8335166d3b8613087770db20e6474dc6410bd50c9e507832718113a361308777043e45a4aba4c158dfe1f7c3d34bfd80da299a0d8c6bf03623e64194914b182a0eb45fe4a6783a6522491b42f9802651ca178d56905b106060c092a314ce0bc47fc82f91f9d299e40f81808917570c18e42f7842a083c0f842e38f921f043aa4187a93253920c0c2f129ba061c3238e9b0bea506c74d848b05ee0bc4a6e81810856093474794591b460b8c2348a671d19) (q (ReplayFast.packedGroup 6 0x4c8ca21927a855f06c4017852524b24f0c9d089c6836314940c081b108820abc37a86830e011c86016955d29d24bba380c02d018a030c0f38dfd29d11bd640f82ae86e31f8439087d4855f11040d88525005e060459f86bf0d060abcac9927d0d0e1ce42b6959d07d240ba157c1b1167e14940c082af06e230e46c742f586b60fea179d00105ea0bcc7844441836211040e995f288830f3c0d881c7005e149403787e70eda0ae422082610eee1cf43f387010dea1bfc92595d48edb06c42928181055e0dc44b184e926bd06c60d8855d26ba1492194c01506522652220d2930eaa1c7c144437788120b4a0d8c71503622cfc9e942df8c9e4d5a0d8c02f0a4a06c403c8441198106c638a876d05be06c429281d303020ae4130877706ed1db616f81b10a4a00b459f81810eda1f1c3e6836b2a421e923b6c52503020b7c0d881d306ef044408790390fc63e2c41d91570ac6153c3cd42df8a4a00b4017818119825574a748b3d084a222c93241b18e2a0b7c9568b3f05be00bc29281c705720ddc16e82610eee0424088806f005a06040d895ef083a0d2c3b6437784c21ddc084810f005a4a2c65f80931abd0b7e1e3802f0a4a0424088810f167e074c0c0835b1b360ddc3c48995206a532c9aa80bb03d60b7c8ad84cd22ae1f043e381330afe4a942ec8c5f23ce489a81ac52502222cfc1bb8995005a1db60b683fb0f8254848ab440b8eda102a6cdc02f0a4a0604123809305a6456c207903e967f443429242dd967e40d416e8fc0967f0bd459f4c3583ce4be24b5c83b018d0c9600a8329064a25aa098c1b9043e04c41fd45259b3630d412681810a4a4c143f396070d7a01b41b38687242514966cd8c35260a1f9c35e8525005e30d4ae593d2a60b366c61a8d8f83a649f261ad305005e06046c78ab9082e363c982802f1572234461a533780224cda61ac715005e4c146c78ab91b361fbc61a91eb045603149cb4c359b3600bc9828d8f1572074c3f7818106ce30d441e842d084a4c8c32394a92b3a4d5c9c785db043e58f43ea53978302102499489c6a71f4c8cace935726ef087c1cac3950fa933d60f0883b19ea56aa390c61308ca1c84948535787d60b528dec6d70a29363e38a8181103e0b041da91bd0822363a8dec81f23794c166cd93052b3d259e3f38966a67b084410e8116a37b46f44e35305903e477c6cd52e99f8a20f453383faa5070024aa452698512463e2eb92a49f8b1074a6593f89b37366c0178fc527be2ce27e2cd9b0302105c33984091f8a10940178235133221a485ed53b2b25363e01782bb1b1e271a7e2c7150302366c20a881f0072031c049852486ef0ddcaa2869f05ba412a746c05908c937ae004955d228d375e8a382809b371c546cd802f2a0a0ed41604d9b8e2a00bca378d9b29a6541415d89c700e6542a6d2c22903dd366e38a802f103e42f42924d5f8bbe3a3269cc5d9088d34be9299574997714a4a2345a98b520bd46eb479b8f261e6a039cd9b041e01ca63ec1130216087a039d59d0bbe55d2017c02f245a01cc63e8c35903e271e4e382f3186931f6039802f245a14925dbc20f1ab645f250bc3190fa90cd60c083350fca1e441f0c42b063a45fc029825c866b361caf295588667014c14342f9866a0cc419989ba82a7004417c407380e60f840a98a16951b156402c8460942f285c9e94a6b80ce277a50bd53b030121ee2168cba87c301cc1f08441818a10540c043e1887201ca1cdc3a306b60e92039c07302a657fa039c02f030204a406f839b045e1104982807307c2285c43d8d5f01362a3250bc02f0252037c21581812a86077a43dd2550bae50b2220c02f02520e6c0c080932ade0c1400a81e1017a34e21cdc02f0252037c2158181073608a422094db10f600bc09480df07361104a6d804f279121eeaa18c7c8883024c01781290736037c0c09621012600bc094839b017a0c1400a82290856037c0c081e1043e45a4a9885df2c3d0e6e017812901be054c0c0839b1e4e11045db8a170fbe4f0c9c8887b062a528c8c7487b860a005419086950d2221ea50bc441005e054c79381d314d64e6c9e44441805e3c9c220439b805e0e6c50b8bb7030210741f4842b0252045463ed26527912edeac5812894d753d41ed892b25062f8250bc39b005e110698081288737060420e82cf2add0dd638f83b918550cd64d5833514b10b863468305002a10ac3f395110fa9054e0c08647005e0b8420887990f22105c65a801102a60dd40944153860a0054215868d0cd6054ca9a43758302104465a80e300224c8c3c88799085612b4a5b87d524a60a1c1cd8237043d0b8633986d1107a19cc0c09323005e0b841ba840f044e32d40718d5f2aa50dd617086470cea176c339868d030220f4991842b083a0f941f58a170d6e1f5411985610ab61cac1db8d5f062649a2170c6470cea17f40c0883d0ce64c8c01782e1081e32d4a47953501c6554c3cf86b7005e10ac0c0822d043e552c1cd81770b761d541ba856285c30b840178083030210741f586730d1a10ac50b86b70faa191c33a8601005e29ac220860494d7285c170802f16be03145a889d7157629442cc8fc500ce16ec6d84a178ce61e7e34694d6888311041c9875107b50b8630d867284bb494c14341538faa494c18c8286805f00bc368802f2bfe00bc12e91d704ee) (ReplayFast.packedGroup 6 0x1d4c9564331806e01b455c8525030242f4017806d006e2ae40c095691de10bee03389c0855f019c4f041878bf249b203cc0790662294203cc06d136500de01b8561005e00dc3a992ad06c601e45f0802f055e01b47cb8187055a462416ec17f10e60bea0c3c02f06c60bca03cc037030e586403c418785ba0d8c0c0802f006e01b42158721056e0abc7cb8093030e37bc0f4855d12a10d8e12682dd005e00dc3148181054e11cc91b87cb0e7e1d241b18cbb0dc111ce2158321063a554433340858856175418e4037806e0f34157802f010a18442fc862c810b060401782dd03a600dc04282f3a8b20ada042d1cd054e0dbc6b68320806f4f7c0c08037010a564c16e81d3005e11cc155832101c64e449bf82af00da3e5c923842b2bba0b642fc94790b860bcc7554473806e0214ac981d305ba0abc036802f03022f847738273056e0c84a7482192bba52bc1ce408583020b740e9802f054e0c7419080e301ce0864aa1836f055e577416c83e5288e14a48df4037a7be060416e81d3005e00dc155831d055e01b4aee8e4900720212179c06d03020ed42088af314121f646618a1109a6286201bc2af00da060401782dd08561c840e98037056e0984139866e806f0a9c01b94eb06390b76157806d27be3302157c02f28b20abc1e6802f055e0ac431086270a1e0aac29291890fda06048eb919123a6138c8c280cb2a86132c3688369049a00bc95b96150a5e0bcc6f482dd15162a4c2c78a4485bb01b40338472855f0b74017850f0c56074c313862103021c5415b959304e609d418982af256d0b76017850f0fda10ac31581d30c4201b40c094991bde030c01b82b704e60b742ad8d6d258223543ea872b06531b3c19442dd8a1e01b43f6802f0c56074ca4c80c3006e0adc13980c5030200240f081e728fe37bc368842b07fa1a0c0c382dd1272103c20d8a8514fe2a2c2868a490eb21c4432e87d906f21b8c8cf46838856235418993130fa9143e0179459005e189c919850e8c37157c95b450f8a4a00bc31581d30c4e143c38a95930fda08b436085bb10e6111c0f7800b238d143e292806d0e2a4624969850f005e18ac0e987ed0d8216ec292959303020b7c313862125a621cc95b844705f6154c299800b02fe360416b8ea70faa17941da872a878b066415b43258c4e18843e493690dea107217ac2f5083901e6062806d805e060403c861b00da047419287132a090c9621294d10fd61d0434e411d8bea4fb4931879929ea1094341406d8eda037c2158525005e1cf48e695930e0201e430d832500da0c8430892550f120f1408e47898e0201e439e802f0eda186c036842b0a4a4734ac9818127864e44333476d8a4a00bc39e91cd2b261c0430d80790302541416f842529a201b43a7473d8a4a4c04292933d0e02186c03c802f0302541411a94d1022e0d9c3a080db2b2615b4af54701805e186c03c86348c37186c292802f0eda1c042b087010fce00bc312852500f213a439e476d8d6a35e239ec11b0d82480c9e1856d1e291a0e34193ec8e2757b4624469d8c823122341cfff249d12be48f88d680db01b425745578c3e3704907841c87b317d4ab486331ffe19d2194c6d906f107663ee873680f301e41e392ad00f307641ec819903b2149498380db0aae0ca406e83d900f208bc0eb43d983b2149498380df0aae00bc98a82b107b21a74aee959d2b2506360c6896a8aaf076403c802f030218ac31081d30d064c1c08d933d01be036c35a86b90e260ac41e0959305be0b5c3ea85e50e56155c95b471380f208bc98380db01ba062498a81d7829e075a341c02f03b2060438986b5079a08bc03c898b252a20ec94c88531ad9076601794590e7a4cf401786830bea07640c0876b0e7e1d3432086708ed717d4a8e8d870f321e44a3c4767ab86199a39ec81f0d051a76828802e8d0700bca2c8525260200bca2c81810a4a1c54ac982df03b200bc99e86830c52199c8d5856c8d07564c01795dd2b3a542a049c8d501262d1433345d591aa199a2d4c34b08391496951802e862b024cabe943e85a30c5415b41878b520b740bf818683d71d9c3b590b283b3060429281d903d61494017862b03a6189c310818118da1c4c35a86b305a2158ca0b85d519de3f14341816d0e5d0b4635993b7207e31b431382d1282e33bc8ed854f12f90b4635986b5276e31b43138621252a1cbc16894b3056e4e8c1ad869d25d11c4e017862b0e03074cb1746f5884e1f548ee87128d3b4da48e1468394ce1044a5492e906964cc2168c6b30c4e18841688fc51242470a168ca67235252d4394828905a24b720f5c525005e06048e6803709d24a544c5941703d64b12292c23123bd0abe22391d90016003434e853306f108c6a2c802e83630d34a01402f830200bc29281b1055e00b4341808315725574212823125951a0e29281b1005e1a0c37a95f52a091bd63418525055e04443f6856103a61b0a341c1b10a4a0abc0178111005a06049e191cb0d064dcca82468383020abc292802d03624f0c8e59416855f14940d8802f055e20ca220d1b510d10abe37a81b1005e0abca8295f50a490abe22082af030200bc29286f5045e564c34186bf021a06440ef83e910d11bd629281b1278600bc15784412b2623b416b4441836248b2157c2af045e06c42929259005e06040c889c72742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x441424b458b0614ac6f4407ba54601ea59fc777051e0a4c6864a17942e1dda59cc7e70ea92cde24b90b095e70fbc1bd49a7892e269a549cc31181231449678c4c950b04ccafd4a7f8cd61f8494891f726892156183885494e70454086821e8f7f1efc3ea4a67a6ea1d3a3a0cbad173a2f7c5e9874117dd28d621487e1078a1b021d2c1b107491eae3f087aa942f35141468d0e9413027424249cd817602f400e43e5a6ea1d241f2414f8bfe19d4223876100164f2a0a3c14f028e00724e3c5350a6642ba4cad0d71789187618c861c92fb2f141d78a628e174d44385495f9db2127c8644939aa121c6c61549318d0e1a24826492184c20a0c47ac77724a5235ea3888d687f70e348e083fa91db184c74648d7a53a4ff422f48538a525252419c2912025205e8509276823308dc08c47eb837615f21f8c51f102d04d61f8813506b11e267458fc909363f323b6d265094d1d9e20e834b24dd1d0626692ce8b0327349f445278b02160c29385148e7b0684950473b883a0d2c1fd4721891e3bba174c2e906023ab2389d16922ce0f6a1cdc90b07351c2e0de841c8e07449487b84691cc91c0620e835b08150e6e9e19169073511ce32782d4880311cc576840115f91bd621d90ea8dc33b4c1808fbc8d3b36a46ee83011c591a0e3f3960728161af43aa868712fd19be30184468bab3a541778f9e8aaf0044140454d80b2153410f45259a720b5a287c7031a1114360178cd11aa60c046864395872a10a416f83e926ed0e5621482d510d2193c1ca434985060d2414044e982a24f52169c2d520360b4a176ce4b005e39b4176448b805e40f2239c40507fe312a1f2c7e10f4d0bae0178ec105d640b2172c02f07ca0b9417e82eb1f250b9601782e48867402478b4325a8860c921f2c02f27490f16334866b23ee285a1b1c02f12623e9475b830120d50d4e3c886430ce90cd638e8178866313a451a4329805e58da193c7e10cd656a2192c02f1a6a4e9c66842dd84c21ddc14495f904d9096e01791e2830300bc810906305de3ad208eca8b18ae5024628407b8e2a0b02036c5f11be900de5458e4f197900be0c0802f00da00dc2fa807b05ba2ce4903811d04b60c941df95c306690c9612d82dd00da01ec0c0802f006e04749038b390fd647ac107900f22fd0b76017803700f60c9416e82ad0bea096c24542dd805e0c9415a82dc864b00bc03d8037064a0ca40c084250ed60f54193432984b601ec01780370bea01b4a3783290556122a194c02f030201ec01b806d28de10ac3b58325064f17d415b8a730ecd0c9612d8037005e0a9c03d85f5091606041b382dd80f601b49568cc084b700dc0178edf00f70b7412d818100f600bc21280370d661d4c1ec42dd80f60f1c12dd2ad00f5024e18c930280f700bc439807b012600dc01786ad0d6617d4126818104b60b7496091d70432039c308926d2a5e3b841e895d884b701ec049802f04b64b048eb820f04320aac992407b812600dc01786ad0d6617d4126818100f60b7496091d70432039c308926d2a5e3b843a995d880f7024c036802f28b201ec01b86b50c56096c8eb82a7055609cc4af8ea517fa2cda12dc02f012600dc35986b51022096c155919105c3083c2e3425b830200bc12680370126096c31085f50c8e17ac359842b0d5a0ca212dc6b30d5a10ac2fa86210c8e17ac36c93230c560d9c153803d288e4d4c8c891810432039c12d42dd88561ab435985f50c8e0b749c883eb00164d4c28692090c2249b439d8ee107720de216ec42b0d6617d417094b924ed08c62fa8674812700bc01b86b30d6a08c404982111022171a049c09300da2ae4017862100f600dc35686b30d6a17d4126818110220b742f286d72656171c192820b268a15fc1938715088e257c004800b17fa133423284890982284216ec06d005e2ae4310807b006e1ab435986b50bea09342f583270e2a19144af8bfd099a504450841df91ea0e72049c02f006e17d48d593a080f3183430880792b6502160cb83c480f701b401780370d6a1acc0c095150b8e079c062407991aa475a01bc06d005e00dc03c807b240e072431a407b80f2390c1b18079006e01b4126802f03022ae4215868d00f6187c3f38625010a564c39f866708e6155c9c88eaf0626089c1a940858d1a10aca4c8def0ea6021416e8093258101ee1b181df2b2601e403d803700da2ae4215802f030255a4219949d01c64e442fc86330c1a576a0efc07b00f2067c01b806d157210ac017818103be37ac1db952e83bf01b401b802f14aa01e403d81a1157210ac0c0919123ae23543f6855b2bb652e45db872a80f70d8c0c0802f00da00dc03c8ab900f6564c1988313085655a4219920b03be0f92219c09b2a810f9601780370c2201e4757823303450cc601b806d157246440c0802f00f201ec6ad8181005e00dcab4953508220d8cac983e514aa01e41bc85f705f3157c385407b8d1a0934a4c8def05ba4644308807b1d5e494406242dd81ce35b4016807e80f300bc2ea8753005e14940c08037066201e42ea843300da143c16e82f888671fac1b3920923d61024219800b041e4a0498c45d5806e00bc31a850f86621b4403c450d85b254d4308955280f300dc292836300da020c8c4807900ce01ac4eb42dd8106462416e8be086c700dc9164331866200dc036802f1572) (ReplayFast.packedGroup 6 0x132234cc6990fa903960728970a3db50c42e651e3898e03949e551e18f8a591a8efc0211a6d47765748a48a0231f0cb2146998eb61a62148ce47052240428edd4b9249d475e8fb87a88db71d8436d4b6b83963c1a565cacb0b2e16545b54acb9596164c55e51d3836e15f209ac1350eb5473621195b6a39702a408051c98c8a568a1dbc3b701013f367e68f1b039a3a2a4cfc64f07de267c5244be197c22d52656ccad15e1471e0088cb4a38b2aec05489d68ddf197437747a7a3ee1e9a459c2331165470e3f086f90d81470618c92f6a37f1b3c7415035a67e40d28dac63b25c946ae30680a4a34b5674220445f88be11842ef948c942b2854232801101d24f2c2624a1b9436275a8d0c0f30d81467e4ec806714a541ae9b491c884cb2c5c5958b1916422c941328b22986b031406180111869419e91192e6a07b40f455e80a713b139be836906b0ef2419a177c02f1e923cc41778e6ea327026410f518995a602a44f54d11887e049c68847058dee1c142f551818b5a588a288c6d70a2145be3678e3e9437286c4d9429985320a7c6f2515380121192557d26d155d43de2fc84e6a1d74fc450a439987320de20c7c18f04a926564ca8b1aa1af53f459350d39b4e011470b50bd95422c064da84d71535272e58080ad0156272a580cb01014e2882858c65d14b941361d58a809ab3356476a4fef80b641327cdcf9b1d220bbc7f750a1a8ce2112837c6970f5e03aca3050638aee087a82fcfa91c2a0a7482d4c0ba46a302c82d505986320e8a826d0d108be51c430b83a2a07b02b405589c0a0731a5c0758322a06b4ce42f54c3d875230f2817c6112341408e2048439287d4086adc9242a03738746ec83011b4d3ffe7ff8aa08de3546462a46eb95d20d622e6c6f10b9a1baa809c6590fb625da803d14725e53ffe32c8aa49a57180c6954fc5805e196435249bd80d226f2736ce290ef238b2720d55529c1346e8b784c099df088467749539a364382063c0c708c91f5e2918952818f48ac309408181060cc43eb8081018d1f5e06394591a9d020621287d70101031e04080830222043c0638b2d8fd2333c2e3490b8056304a3ebce6d1c81078e6679372818f031c040802d010604449b9810f1c82078c93240c781060cc4040810f1c824994026805102120444016890b278639b4198863503c6031ca9e93b1036e52ec1fa881f26361c546a9897d0aa6171c3eb8fc51ffe2cb48374fff899a2eea7e2ca65179256fc5e94edf86623b7c1374fa583ce078410f4f9fa75e0d627cbc40f15060dea53aca5114ea2a527c9c02f2a0629ba559c64909052a16a6085e5156515de2bb8a849e6b4b7c84a4ee78c9212225d4c42501e62ea2324c64923c13ae64368ee69c9f03cc970826e9beb0a647f24b2d965a218a670c02f23492ea697f921a872b00bc727437788521c7c320408181062a441ca84cb0066242c040935d06ee37d46708553005e017407994f502a64ab41d383b30e82298475c87dd08de224c4918949208e2ea275ccb9b17562fb49678bdc9cdb09bc079815286ef020c886803306ee50b49ae93c30bb2146c8b895210a523cd44528e6d093e124c75c4e6da00e3d22248ce6d12e5123e7c9848f09223b0a247c49d091e3ae27c9cebb20f2125c8444491892241fa7c8cebb20f212548424c078b5e301a79aca91090d3c5691083da9de3434c77b81cb1ee93b9e8f687d495cb2b9457d4ead895a1e5a2b9c5730fa90dde1bb92ad1d593b7e07994b29d5b33847564eb787da51941ac4eb5a57e48f43d74eaf8ab204aa756cdef06ee37d494b863520c10e568a99267010600cc1ca4eab96b6559c63c46318bbe17643184e6da75246122d4c37d0b520de2579c64f27222bcc16c4ba3abce2d521bbd22d28b20ddc1e5910d27a62ee21cdcf410a46422a1bbc377221a48b41b1922117710e56a01958686ef4f0c7368367221a37d41ca83b306ee45145d18bd314ca2e4c5e8925716390e56019808324ce454ca0183db07361f0c3e78bb9046e0e548a2437786ee0f6a37ac6cb024a022431e86f49cdb020c21c83db006639b2752c4391bdd39b68a993c3049a51cc3e7839a9c9f27b458e833717a131262fa86310bbe3122725d16f098d381e91b832085fb3b047d782fd20d12b9655d832d15c937f682e8eb520b2417c1f88f3a9beb0cc40414def805e2ee267dc24d19f507e624881f89b831f9c6e0495592aa408a6f5c02f1f2105be1da816e81ff135407f453f8d0a14fa65ec7d9197937a612695f085970b9c1654c6d844231b26cdc02f1e69053e322814e80e70c4c0394d818fba504a6afd4232701356e017938a8c6f134c31b4d53805e381a68ac02f2a2d2cfe1269192927f00bc49f433f805e0cfa19ec02f06790cee017833a942f2cfc50b4a2d8d1e28b2386c0e31a291b763f1870c826b1b7409a456f8ade14ac2ec8489002e176c28b4d398cd619a447ac24d0bd51d6e13088f4835f1d6c0d74d118046503a687c43d266933be2119484997b0eb46884c6d82c24712083c02b020d312e18095ce98730cdca5046f9849a1be2615cf171e620b9c73740f3805e03ca0adc02f02b52ff662b8c590dce313a50dc3af14352fbe0178f171e920c04737497d92fa2c6a5f0cc33075631a25efc7ef24810f9e1bc83e706f9228600588a0976f389414d8fba975b)) (q (ReplayFast.packedGroup 6 0x475c08981890b76170c2a9852902f21cac091903f0faa3e5c96b8d9b08162f322e0c3b500ae1c542e0837b01e60aec5798ba497af175c2ed914f06b12e96089810b15d203cc2e18a49231e453a579c11302160dec15d818904ea52649708af307da31f47db85c3265917061e783b500ae1c5415d85c102261dfe95280390bae54f4aba45c183120aec079810b04ee4b8403985bb0b861e943ea8bd70a0e154caad92a488173d1c84a8faf211e102c0118e090b2234dc82f440b9f5e094c42288b9211e521c8d1905680e71f2c46a92e080af1c5415d83a729a6015c1da83cf046e451c11b82bb09ca46341b18261099606241988e4f0aa61d045308bbf178640643ee93831749015e980835b079e0ed4a69871505760cc411b84e5022e55d403985d70bbe4514acc8057081e104420585c10b76110c2a98bc915fa22922e0c237022e177cacc8def01de16ec57e8fd280af534c15d82372aea015c6d285a5083617049158d2e80af08dc08b94d3057655d42ef95990c32175c02b9143051610743b890d50f361dfc221851b0a523d1c804909d1a6e423a3bfc2bb046e045c039914501de1dfc6f78fd30b1e2f02931c5ad0f591dfe0178ad28efb1df43bf909ea077425c3bd90988f3b1e745e34be1805e06245314ba3805e2ef25b2c6492b31231693188c48f6f1edc39946658be2199496a441988323c92309c61308c926be31a8be1174641824a5c4c9013a26bc4a54b6196d22d9c5b2863716c111f6045847c9ed3143487f4e4fa56e110c81d82ba91df0cc47274189ab5e075c0c4418d806a0632117d4470581075e2af931a831315841178999031245c40d14189845e045c07080dd0ab6046c2e18331031218d406f933d0abe05ec0cc922d08c24bc42228d09088600342eb85d911de46f4142959d0c0a45147b44189845e045c06e80db13320f340d1818903ad4a86a4f91a29823027424349af8af212221f6c09b15d20fb49b1439d81ce488a124cc11281906c60d8839d0742186450041b1849206c2191c12b064640e44d75299a59e2efa94ac60728594a4e29a81a2a3af01b47d74fd39fa63c1a3b4d405247a0b643b4857a9fa73fcc89b850d2215375e21294d303ee375a7b4c8631ed13e3e2ff86712b863574aa4864500124e7279bc6731aba475a282c3310a09175624f8b0a85d33cdc2ea82e91e6d1c0617a8701273d167e0e6859e979b37ec6ec8f8f1c3d2f265e68bd317a218dc5e44e07843e2ba47034f69a1f243bc7b489191fa503f610280fc85db585c17651cd844a4732948d2ed1f5d4a2e0178bc48c3b19ac334861d07892ac60798ab1198149ee139937ea4df03cc660842b0fa9492e6ae856b2b861cac97f51c1a57624bc50f505fa10242642b3909286674b04199831c9fa300bc566832b156d3a6e06880d913dd2ede76e872b1d352c9621283b31fa1056e0ad8b1c915b2c7458a8b19163e22b459246998c821a62049c09323810a6682f8299176d37d68438df5217548263ad82889dc3492c93d926e81273b840494e4b8132392a615c02f18550f1621483c49aff35fc2554eb79a624822703c09b1d6d300e3f18c02934f0934703450d8602269a0b7c24d02dd0c96192850c80e7085403943178c960c5a1dbc3b5076d403e123934e902f403c40b43fb87f60a020d7c3ad035d453e213914e968b10a4af747658eca2d121e2c7e107893b861248ee08df7093437d423f804208fa3a2c4df0e8921560178854864f0c9c35f4de186623782926c67b0cfa210a0acc3af02b1429e76481d1039e39ca7a6c32126a6085492641f3a6a207ca778c02f159a0cbc56e49b7936e3bc2764cf4d214e0734764527b81f603e46d84cad995a2ee292cc0a913e130463238c11265147264cf87d4a32703cc18e8cc09ca3394499b93ca81e31f8c2d180f0a04b57a44b94317862e5672728d1c923264f2a6d6c27321a120ce91b917e84f70c6413d46a18fba1a82148c0331fb60a444198044944b159c5124c779b5a011472842e18982130c3e282e09417003401d8a0a8ee71dcc5784b01945627242c88a2495fb31dc8128afc899f133c580438f88520e3c3205233898a130c3498464a0c717fc767502ba0c6148c28e8f7292e345843d7897087370e6c84250298bfe48ca63bc58f0b3231da701c70f02c2380c2a150258b1a2be2798cf31004e00ac7474f319e3e00a473b4ea39e624094751902907e240aa8fbc7e323ee300a4dbd259136d3dd683191170a423dd2937ce1901ee3afa933d08d1e8a148484c50639ef6447428f9122856b0ad446b42db85b61322517c4d9099a136c51745478a92151c83150ad805242b20cdc71102be066a932c1a1079e0202904c24d28f622ea46bc1a1010119b63f1915680b7016ca174435a4e2235a1abd5dd0cd9016e95f805a81cf51d407380eb08c102d659f83570869016e904805b0bae02d21ebc3d707a618d2931c295051a379292cc1cf03a239da92bc78b0f2a51e292ad5e919a9494e0e681d11ec510d621a831aa48349047a2524fa9a655d2925d0851dee03d472952419b9e03d473d45738b7a15ca91ad37f296613aa911d2bf0b7e1eba909c3910511483e07a8e98a4134afc02d8b3f282a0c6a903c2730575480e14483c3050907b610a820f03d9466e8cd9086a08b1a94a7981d892e34a74140904500a6) (q (ReplayFast.packedGroup 6 0x1cac18286c719fe1dc42088cb5025a00bc169825108310b4e182884910de0cea096d14308663a8c17e82e7025904d635786b7049a0dec76e85ff2a92110c169800d0aa60c5409a8bb684cf092402d9171049a099a175c55d0abe0f6a133c6af0b8a1adc2ff954900123e643ea835326760bd202dc24922e2099c1da83cf0546016c33985ff0886154c925405b8b8616ec2e2837b049a19cc6ae84eb1e6e47843d490110bb2267c02d42678492170c62e95490c8200247cc4249849248e415d424984921abc35b917109c60bac1ae836706b618148a185bb0bfe552422183df06a6002c28d855d0aa6157c29487d529260f6c393872306fe403c18e8ab91d4610cc1dc8c2b05ce3b141338eb287734d244318e1086bb0bac1249171049a0bd627185ff0e2a110c1ef855d0abe0bd41ed42eb8492171435b933b082e33fc41e83cb0bfe45d4221855316490926124824d0b76170c15d83670c023cda124d02918c216ec8b8824905d60d9c1ad8f95077249c48a186050252158c158851b18ba14a433986470c8a10cc751877105ce0bf67628d371d790bae12485c31f2a0fb2124d22102520ac483482fd05d618041ae82491e9a3f3a1f6c3db0e86190462e438fa446155c244436d9cae01146d8434995fa1dca18ac37b1dba0d6481a923f10790bd61bd86af0d6e42bc1c7861d22e90b4e807861923910a0e1c9828285634d2470d405b85764afc02d82892aea014c4a541d5844602a40ea427d8de219741f64157a28e3e620a5c999022e037c43440f19c82435a05ec0f102ae47540ab824d01e208a401a80bd021602ec158916918fa4ec49a8827d10d20cc41d9826f036e132c27291ff245a42bc6a98605163a052c456427d84fa537a158c157006a062478a415781e200d4114841503120f6c0ab94d31371055e05e810b01763e94126916881e3055c9108157006a06241ed922d06f642bc1a586051dbe0ac493180f129561b7c84742b1a5fa41a20bcc0dd12d9055e01a8179082212b411b815705a6037c17a811682af13940c4841707b612b41ad836725c223bc0ab82b12286386c7608faf1e8e415484d902d20ea46e4092843b00864282158c4e5046e06241ed833100724b644b5931b02ee0e442d6860516c2052c84a4179806a05e2136cfad212e41ec2868ebe83bb4dfc34b961282f30d6c1b38189066208dc272826d03ba091c8c282b107b610741f483eb06920c544cc8117234a036c06e85df0bb217941fd8447088649c4302800d0eca14645b0817906a10c5601c83148693037c167956f022d077611b84e504da0d9c19881dd076610e41a4860506da0bb458e8b2b164e195c84d436d846e062401c93b7207e25ac2d5931a83bb08dc272826d06ce062407783db06da534c38081dc86db139411b833100724b644b58177072218145b0814b06a316ec84a426d866203cc13682b10a0a09bc17ac039151d0ac621c840905a509b6079802f06ce062419892e111de3e4c1d98409069218145948b19162e2cac55b8b15164e2c7c3ee87110eb206a40af8cee83bb3b047d7907d0a1a426a0bcc351093e124c7774157a53a10d20a5d09b092641f2096d09d20fa3d1c7d78df92059044e11b8f8a80af1f541c9826c806b015c01a93d5049a052c0ab94032a1500d602b8113049a08dc01a898b023e47ec4b5411380ae0db41da92a303ba042c089812d049a00d40c482bb228e00744e68ca90aa6254202bc0570ea6015c198905100ae05e45e69197046e463415883a7076a0bd41b19221256e154c55a42f5846e46348cb811b09964adc8c09221256e154c4cb41af8fb64fd20bcc05705622f3415583b5079e0f1c0bc84ad2966104419885f90c5a1dac169860d228a1e6c198811b256e132ca698411031225ec11b91970aa6462c08b874114c2032c6178b9117862e845d88bc105ea08843ee81ae82f3015c1e783c705622f3408d817909ca0cc4aee94f72a16037cace9145178a4adc2a982f482f3046c27282ab01e652cc1e3811b09962664a698331079e57741da83a72a16265c06e959d248a2f3c3e485bb02f12f3e4bd8550979b4a8c02b4ba5a43a13345ee4997866200bc6f78741178e2e445e18ba10d02265a579d5df088d1cbe77c8fe51ed244920b4c2df02d21f5234cd0f908d2399a283d02b1ee90fb632d8c7a86a344c48888f0d07e23e1202bc3510e2a015c4c5872f023635fc08d82bb076a49a21a8c05720050b7600b83511969015e198805709ca1c5416e83ed227e19cc3f18d5d046e0ed41bd8507249e0aea283c10b0576453c8ee43ed8e2a015c19882dd01be08dc90386730fc606241e7837b095a2ba4970928d07da4724601850685bb015c19884e50ce61e643c88d5d046e1c5416e918d06620aeca698699072655d216ec057066219cc38a82bb15e61e641da841b276e0b72579c057066219cc20884ad291e4b821efc4a10aa60f7a55ac33105ea1d023bfc62f1932196464a470d83120cc455a818906623ffa2e0cadd0b2a2f92205cad51796162c5e742f597862eec31b8bbe82f3369417a4057878e015c089810b0e2a05e41bd8ae9076a0aec01c92a5048a176c5eb835904ea1c3400e4179876a015c089871505761dfc2e083cf076a015c38a82bb05160c1413a827700e60d6c01c953d09ca00e422385d923e231f42ed931b0a36) (ReplayFast.packedGroup 6 0x1e2c33486ad1f42568212fd2a32c2906e627191948357231412f40d783564b1a064c0f3283e330205ac601016a23c49a940b5807a180405a864701921a3433840c98c0202d432380c91abe06e416e80d71af90c56a5183348093012452083ed009229041df8ad7062a0ea41aa841908d50d560248a41077e2b5c1aa8419889e18621aac88f11560efc56b835515ba0c549738acd0da22b4a1dfc049148206244e18ad509b60efc1aa8add0fda138c20c957f088510ce49288cf112a4aba20cc04914820efc1aa8add0ab62b6c38783a90312270c2f28ad30da22b34068846f020a223c0fd88c7295615021aacad315aa0efc56c8049148210643d987b908662b842c9865706aa241448987870f020ff43738aab15bd0d5656a843315c2195c0248a410d360d542ab86a4886701248bb8a4088330124520841903922b7a20cc7dd0092290434d83550aae0ea422886a886ab062498f835487530ea41dfc0490abe29021d4c049148218641df8add15b216ac1d48049148206244e1841915be2b843738d81124a248c453890915aa195c25180f50d491066024856114810ea602483a914810efe0248a410312270c03483bf156d0fb62b08ade877f5084569427b8cd219ac13d43a9a2ee2b4a19dc71f26c905163658125028907960b0939480932b4c11c87f1244247ac1b581e5077e53c419d89c306622b743f481e515b6012420c83ed086a0b8c3aa94a3159e0ea490b8ad709ca569480584e5046e2cb48cb43a9959e0ea42194435877e4ada1f6c33b086a270a19dc54306762b3403383ed01a21a3e11281050bcb203c448846e877f0efc2f243ed9de23f44a648ad2877f0efc4e18067044a0cec56681e515b605ec30e8add0fda1a3c7e88ad32766109411c83ed26c24aa456b844d09c62374b0591950b423942347c33b159a0efc4e1861d15ba019c068822503ca2b6c0b08ad307da4e5456a882709b64b6a30ec0d10d020cbc3a243bf86762b340f28adb02c201241988add077e2adc2ae8adf0fba187456b84e52b4a113470083ad15a62b3c3f895c08c3b461c2698d672c590efe1df85e58aba2b7a1dfc33115ba079456d8049075e1f749c18e0115ae113427295a486772b4c02482390fe21b4456e833b15be0efc4e180df24420c848bf91eb04c221ec80c8ace877f1b4456e833b15be079456d960f156e23acb1f8ace86771b4456e823902f601249dc8ab70676270c1aa80650796489426f8ad508de224448386a50cae30bc570433b885653443a893bd046e534406f9221077e0c84040832d80e6375a0f2c1e50ab22b7a0f2c33b0bca2b4c56e82390fe247ac30e81e5156e0cb421c8acc8c3b2b744e183552c7e0eec56745e58aa60cec3f692b725e2356a19dc33b0b5716ac19889c30a87136c56a43ed874e23a219dc17b06760fb44e18067044a2b4c2a18add0da22b340688685020a2b5c40784e3104a0e2456793b3156e020c1d983af1c49150e4e180670e5a05ec34d963f0d022b3c56688eb156e020c31a83af076638aa1f6c33115ba1a0433f8acd15ae139456991f306bb5164843433b8676270c1988add289a241c42b891f15a60cc456e87dd208e2b3c3f895c1156e01ac1a9c3af06a60a8219dc067044a2b4c19d8acf2c7e0e2456e88270da205d493c8acc86772b4c19d835384c2578a19dcad300ce0cec0688acd0da223ac56e8ab7289a0ebc95c82a086772b4c11280670e8a041456e880b0da247e41a940498cf203cc1f68adf0bca0cec56e83310d161a344e18ad7159a01245208067044a4834407880b104a232c8fc8389242224bc5678adb04c2578c569404986762b743468acd0d162b5c19889c30bca0fb456f80f30cf21f3c2ad8adb0e1e113cb169561115e22d456788cb10d620542a1892f03f60984906804900d22ada19dc5e507da2b7c079833b14820d7431b86198ab62b6a19dc6191386179407983ed15be19e4a26890d1026019c1128745241a034419d461995a6179407983ed15be19e4a268907123e1f740c48a41208e2b3c42b87c52b822adc03583af0542252413095e315b50fb61f685e5862a2b5c34585ab95ba155e26c8ad4862b1354269831487db15841f6443580d610ce55b93bd15a50fee069920d2696202a1f6c3ed0ea64ab456943ed948210cc3488acd0d1e2b5c06c83fb15ba03cc33c83ec886729041fd8add01e619e421986950d262b3456b80d907db10642ac8c4515b62b840b0934b0fb6240c1f686a68867256c4bf87c50f9e1d5420cc3cb15a50fee07983310d161a344e18ad7159a15845208067044a483440588ab2c5a156456d43ed8cae2b521aecad714821a5c56684230d162b743ee80f30cf2156c56d85b70e1e45e45698cd722ee2b443ac8ae086a724bc566433b959a1a5c56b431595ba0cc44e142fd8102046a08fc1890102047a17ac36924410bae0c4808085a71094214892a82e31c740b842a3a3da3aa2133cbbb17224a645d0407f8102062403f42498052095209ac1350d6a092462442519aba46b209ac1350eee09842148425221a17fc38a844305760baa09ac1350d6a312409a82498d6a0f3c8284135a21a016a096c389271246da02dc92d103e45c4124805b04ce0ed41e782a3026a450c14584e30d5e16ec35b869b0bfe5524221852906a60024005851b0aa61d6c3ea80572926)))) (q (q (ReplayFast.packedGroup 6 0x202332ce1b01ee421a2bcc5ff29050bf60c482fc894f00940158dca867b31543ed8c58860f1f8c3cb85c6853f0de4741945c84a317ec35340b38166186c7c340b39f0e17e42238009088651646ea80b3053e3e241838f6b08d23dec2ae8250853f3e1c2fc84470012110c14f8f6b060f183c95e429f8e2a3ca42f88f870bf2111c006800b00124a8c740844328b237540598d0508d23dec3fe85530b8617142ae8f8328f218d431695dd0516184496a80f91e5e21147b88851091215e42438271096a0dfc25340f9892e022c96a88990c76125c18082490b221992059cf87060e37547a5829f1d0203d4010802f01f23e2434d87151e520a6c74e9311109a2124403886f067a0c146598f83093e261440280b30c723ce404382d6853f4a8c7c340f99e9603e414583071baa0a5414f8f2f1f0e3d6c308869481f303e440f8e8081f33e1c19880b50d6a3d2c7bd802f01f2273a183d10d060d1b1ea2c910d0d7d0dde027807e868b00cc03f4323877a4862183cf4b01e6516493e4153806203cc040874302a601fa152c04f054a01fa172c02d2b210b2e35a8c488527125c87f40478d6a011a13dc7150cd650b405a8331058204d438a942d05760b0422380090fc2093436195a921ce1bdc442838d10a509ae15c875b169d077e0fa82e4831b0cc420d80c4816b204495b86b50d66171c108820b26e64cac356828b0662146c2a980b503be063436b86cf04d61dc440f871528b23b844f5802f211a3afc84c8e1923be3eb2135c6b50d66171c108932b26e6082c2a981df19fe063631586210bea1acc12685eb1a72063432041df8d6a1acc2e382110c4217d4356824d03be1b3c8fb8cfe83bf1ad42a986b30b8e084431586210bea09342f587150c821cac299827a816b14cc126862b0d6a1acc2e38211016a1f240ef826b19fe154c05a81df0c561884395871504f721cc953426b8f4e300a0efc62103be154c35a86b30b8e082c2fa86ad049a19142f591e504d5077e05a85530d6a1acc2e3820b26e64cac31586210bea06342a980b503be1ad435686b30b8e083c262820d26e60b24315824d04f637841658293006e31445458c571d3e3132165ce05178a2efc5318e9f17750a4e0178f9101560d120efc6b50d5a1acc2e3820f098a082c9b9932b0c5618842fa8331031a37844f5802f141e28442668f90831b1f2467f94a90e761caa05ac24d0d661ad42e382110d5a1f542fa8322812707d402440478bea0cc4842802f008e4fbc3a9952d202a0a4c40f8ee1139e0f1c4f54047a10a00bc2fa86ad0d660cc412680b5008e063430f837701261bc20c6c047016a42e484292ad005e17d4557897c808f02d499590851af617d435686b306620934145935f0c4228d4956818d202a43440ef86d90bd6403c06287150c8a410477b8fe321d60c1c165804721d106366bd82a710e616a4299916e816b42e4842802f0d5a1b1c9af80b5255a381205ac6c70c421ab499590b9210a00bc6bd85f50d660cc498689eb10d6222c05a960525022a647708de9258206348df40b5816a0c7404291bf201d222e842802f13d635ec2fa8b911742222c80a8381060e428c82086d9201d21ae1989085005e1acc98689eb0c4221ac9948b9120820c1c80a888bac0a0a246988ee090d71ab49a9960515323b84a4792c08d8f42e4842802f0d5a0cc4126886b17be265455c873f1b821b1a435d085005e0cc4378c0812692394a363c6f126a50c8e310871285270a4c14a90b927de394a02ac12b20720154191431fa5820c7c3638288848309046b2477d9cde1df481d4869805e400475f8301212d206e29a935c8fcb2cf43e7c04f0a851e9e2fe82dd24ad1e6e2cc8f088f0f037c08f44198072564204bc0970831130e07393a8862f130418b84c28ee706241f646eb806a0b021accae90dd60d641cb883a872706241c98f9905060f6c9db81f68ed7191462e40afa8ce02ba3b2c22114c51d1699b886685071f243e1875b05051d0e0c48ab91c86064a3a0c6c91bb50f9612683e48b6316c460a4727a6fe3132391c26121a11aae0b082210b16035c09f86aa84d728548f1826a8e3b105c1ed47138c8647d2380c6b30bea09348d494b9246218ca378d52f238e40ba363c62105811a9e153898284af00e4a3641438d92049c40d8901201a050c37687d902fe38020cac5f3004a0a7412b418d832a063234ac75324ed18a60e68048881b00b4aae88a111164b2a1f0cedf15710e163f287e10251055e1c2921b081a055a1c2c1350709055e0ab93bb1dbd055e0c4808101e618a40ab88ef0c8e392411b850482af09843bb921b175208d43f287910726055c1f089208c53062404090ed11de191c72491512a150f8699183e08c473b9c00b95fa8b6309343ef86230c521e9a1acc01d04f20d620cbc1970101106e20d85b1125a56220c7c5f1031d1a4e22184450bae454a348ca0f1812315c62a861d151518665c98bd1065e27b2300c54b11d917962db85b5191d10d638484348b5717140168111206d155e3d284510ebe1d74859441ba2e216c420d881f03e9150e15c808088d74afc25d805688a30b8c3d244358dfe158a124c0291a52092220cd391062e1f521f6c28b010216021dfd201141207ba1d4d25917950b961728b2f00910d5611180a725610cd608880350e2631f216ec7e10bee) (ReplayFast.packedGroup 6 0x166c8ae8f32843b24b4059421ba442086c6f78f3c8437207c73a85ff088614cc2978f61093612547af8f5d029e1dac2bc86b70f5103f60338829102603f49ca41db84464b440ed42178d921484093899c84232b1c0538b26835b14f43c141a393960ea40244143989e31ac32b8c66824b28cc5188657144103567318493093e3bca05cc553088901c621e808b0fed010606a80b909961094215804100e200bc3e687c708521f4493784e30aa6099a090c70116de291205cc121285a048488694591b2e01c409094490bb2035405c84e509061c5429485350a6614bc08880ef0516146c092814319d2331c665890b19b1050e06a8121022201c42979449084a1c5407785d909ca120c0928041093e37ba092cd711a2e143466f412181721c543bb8261043a084415d85f908a9035603887c70422514205cc42b0eee098421283e1008101c603880410856109405c80d51252020498d933c81ab4adc38a877704c24d7415d40b9a56e1f4c3e3958480e310ac020842500e21ddc13083e080e30f340c4821b042201c494994590e2a01043bb82610fa61f1c2158425057224a488686bc80e3062402087d30f8e10ac2128071125250acac240718e2a1f343e38429085650ac13540418e2a353c0d18d450082355412b836b064a33440208d5522e2084410b8a8300e101066a78d0d22e233cc2f9802b034635143bb82d328ee3aa465c88451096214445c89010082350ca2f8d4d0d92049c2908d370e8213f4a1e87d9028602e413840419a1a45c467982d31d52212c480884d103a211445c812110a21ddc0d18d4528ee32e402085f3005632ac09286cb29b20bcc6a685211a6e09044b49437234e1d04a1e87d9035a050c11087f501aa0572179c77703463514a3b8cb9008234348b88cf305a63aa442285f90be600ac213842b0a52515c2248cd1064a0024687943b1a96352466a843b28ce34d2169d4590619068e1d38d4f05e60b4c3db81a319e51ede4398d4e8347353ca2c8cb9074e1ddc10d8211027a05fc0d187b71976511c6a6851b1a211ede3bb8261084e087404394bb289634d2179c7151a9e0bcc6aa83a710e633cc39687771a1a285c2f98ea9108a212c09089010e823534a2f8d6b1a850bce6a787491a9e0bcc01e946c85e70e9c169c77704c221cc17983a704360844a2c81a305a501de198833280e301243db8cf2803b01c403b801c82931844810401ba8b2062406d8081038e456a009c01b002605244ba41d190ca3d9473f81d11f0121ae034806b13692026210948a816f125c05b4609866218d405e42cd8086182414a82cc818340cc06040b7860618ec0459215101202da07dc0fb13ed219643281cf03963c22432cee5039a437a42fc85f039e0734771485f96d64372421c12725411fd64328927208d101e44384068f6f072c6a347219cfa3d1c7bf802f24a60122028c05100fd174621d89a0894f129c78f80231bc914f63d887b688eb47641be437780660dda1c1c293093a127c01f8475070614f4641911f223215bc221453da1e2116c8774475893a127c01f94ab070711d4641838288eb14bc88f429385261c5474a4293807e096477c84991e0e0a4c780845b8ade14ac224800b001a2a12149c293125a3c3a149c2931cfa00ac12c8ef909323c1c2f8824b007e194c37785210aca16fc17488db109a212c390881d1202469c8e7900c8527096477c84990a723c1a12cc29308e9000e0018258852700fc6418ee904960a4c9ae8db3008624b4a55844508863c3c780800b001a17642ed856f090e145478384a50a7a116c3a28ea888b7211442587f51202116c2e8894685270a4c2998f0f11b61c842948f008e43212c48086c9128e14bc783429384964f6201fc459007e0a4a23ad1711cf900fe2dd803e88b3333c01fc85f0be208ec3908497092618ec21e8f07007221ac98d91710a3614a429984b31efe44ac89c802b11b61bbc364884508ea210c45c87f309fa00fc29e845915e643c2435c02f2129217e390849310be1c547f9485f8e42125c667885f0ff91c864358eef093e442c39085bb21fd21ae43591711ed921ae43587151fb521ae98d80392832444ca908529221644143bc86ef0b1e38f2390c4cb05264c6c24c852f22151bbe2f786c90a42173c46188b9109e244437788da8e1b1c340c4833127890a4e149849d0e410a4e1498ef88aef085c2bb48538f0e280240bc94d102d090621f824081f317c407c4097843a025a06bc58b01ad04c62138130906708745b247c18f8221aa2f0c7e310a506e63f681b88a9f0cc42a74245850e178412285d710660a02148c03d0521222e01e8a0a8aef082c2bb41f3849a07ca435c7cb133d214e3b08b42902f1c7c50648058d8602d436043338d8604d435e40798d1a01e419947a7a07a012467289ce8e8b36cc760829b1d291cae2448e4b09051c06110822313651a6634c91268de342ac2348e2a8bfb14746e6456ba1ca15ac794851f1fe115ae28e85231e4102e605c91b68a9f153c6ae80df0ad633ea2a7c673265210442fe854f26521d8c94446cfa14e3b2476981cb1ea9153e2a7864705ae026c8dd93288a9f0624323944305ae153c11b87448a9f510c32382d71d5a153c11b88668bfb17f4a5344738c8e091c2fa80b50d5a510c40b87010c221d8c9a984728d4f14bc9b94695878e)) (q (ReplayFast.packedGroup 6 0x110c95b92f12c0651040fa800b0bb208540da83fd0912132416d867901e6182417486dc80f306241a380790abe170ca9584ea80f30bc40d0814d068e16ec11381d703de06d40fa944100f212dc1df81890abe156c2e180c7083604d41bd836b079a1d0c22082ed0c122e644f8826500d2384a178c14d068e16ec0eb822703de157c9ae925a80f30d1c2dd814d044e062410a821905ee07bc457814d068e16ec17b8227042a07bc10c86f1031213ac2e185610b5649441bd937d079a1a340c4833305e201e2063c7010a2212ec275868d018d12de1a385bb0abe089c25b4347ab5e157c95b855f044e0d1c2d284b7836e580a1a3c0590ab6157c18bc167036720642224167a95646c2063cc752a9a144a02cc55f044e156c02c879d0bae110a02cc0590b7a156c20d85a5036a031c004952080b3156c11381b300b2085425c85fa80b3156c0d983170b8605342af841b044e0d1c10f854d00b2059c25b88870afa4df406343478366170c2ad841b036a06dc063855f068d06ce2ad855f044e0f7cb018445088608540d981b70012176424492328dbb2f2c5f18be9243e2f92350c6cb2ad10b6e3d782da8bf7016423040558fa63034b20805486a71024b08405598321d1c53c805514060d4c03384db0ab230840f2882702ea1b720e9c1d310090d4e612805514061a8460f874714f208941a98c230fba587459a85fb18190d4e612874714f2015450180670d42307c06984d5181a1f4c21e880f104a232c42b838924222ffc61093b306a62cd23e9c02f172d1d1e1c38c0c8dbb58945cb46a18d42308c271868b0fda458c22146a180aa280c60686a1166a01a419b869b0c6a4ab41798e1a8d4330942fdd2ad00aa280c1dd83d317fe58fc53c446da6364632218c64f0e8d0c6e30c87610fa50c2e3ed93f285a336fc7a48f2b01e1050e1989459006a18d202ac14311e210c46068bbd0662319c017805518d619641858c5b05a2156463242d18662319c26982d08617156427284c280ab00bc1988c67095a313c32d830b0ab2139491393a90dba16fc02a430b895a037c62d855918ca113c8bf80e70a9e41da168c44f0662319c0c4830b0d4a241c44888cb08da4c240358c3305a22d520a1c1890616050c21c93df166a0ebc1988c230fba062404093bb184e4ab491090330766102460f8bff180a16e433f9556828706241858331181a319c3ee890305a230cc823901912460984484937f296658ec62d867909a6050c35042d181be09cc97583b502de52cc18d89a728b217ec168490385d64c6c98048f198d210e461248ed851618d416943f1a18e430476b90b507e23d62304d2670c123d0c28e80b2918f03cc8bf8cc0918b3fac0e68f208bfb397405985fd1b9d1d3e5e28a63178658fc5d045518e9e1542304d2670a3e148c849428f9ff20a3c80f40418082182245ac0411db50c7e020831e86b301041ac46eb80821baa183c041060d0cd6020833490cf010443348af808233d2300c0410c0122b60208a8c85bb010416e446b808211aa206c041081916ae02085aa8c470104311405b8082016a01ac041006905a602081688c27010430941dd808207720a5c0410295015e0208056817b010405e48ab8082381a453c0411869228602091c88a8f01042a348998082476a2b9c0410ae5225602091dc8a23010428847c180821f02447c041200d031e02080c6910f01048de486580823b9a41dc04115d11fde02091008feb01047d247d580823ae2324c0410c911f4e0208ab28fa3010453347cd808229fa3e3c04125fd1efe0208a728f6f01043df4441808211023b6c0410ed91536020854c8f3b010474647978082482a1ecc04107b10dc602083708f0701044ac425d808209723bbc041228d016602080588b9701042e5474780821d1a3a8c0412b55190602086408e9f0104afd474580821e5a3a0c04129391cf60208a488e03010463846f1808220ea36cc04129711b5e02086d88267010409946cb80821d3a362c04123f9199e02086c48c3301043ea421f8082087a302c041250d14f637890ba8a1b01043f08761297112c652a8e3e88bf2c8c5938b1f0c6e2ca222ac515026f010409b86d6887b089498e4401880210f2134c269058e4d6c21ec79d009110ee60b8b5e885701043334429951601945a844278442457a052c31d0fc20294a5b929a884b315c5078cc3186110662a98bfc87c301043a843a984462a2c0c48a0e82b70ea40ad83c71bdd0ea69568dee872b137c2698a1e82b70ea40ad8ea507290ea60ad86d11bdd0dee119917c82b737bc1bd92d306f60cc4017815a86f70dec017861886f733849c68dee864b0d8c5978092862f12c422f430daabe374212cc259007e426c88685ff20fa207c3a284950ffa425212cc259212a116c4cd908e84b33ebc186909b093e106412c430d8082443402d858085a70a2c1698081061a1cf2028c03300a10c3694a82d285b7335416d42f98ac20be2181c0412061054e14582d3010206847df828b02a60b4a179c28b11ad0b4e38a860484d70c0c90a42578e2a0dea120d3a912e60c5a07ccf6325463d8c73a80f928b2371207cc7151e36086c7b280f926223cf207cc7151e3603e414d8f3c81f33d8c2fc80f90ffa3d8207ccf63109223e442688e504363d9438a8f1b093e03e47ae92b70a3624b405987790eea) (q (ReplayFast.packedGroup 6 0x15e6424886f067d121684c8f45211a425c7d688a50dde1594242451f82b628a45158a1f136a288c7a287d902fe4e0a284d08d01ea3bfa247ce9301ea3eb20e9c92d196645ac00492a328b225ec315851f248a123c1b687ed03a642142349072891f4a8c95b897b196624b48b5800b0a3e02d49bd8fc30662093483586270c56188428487ed1666074c3ea857b091e2c02284d2a3256e45ac005851f016a4dec7e187150c4e18ac31087ed0d4e576c0e986c10faa123c284856d228a13540dc8bba8aaf012c3fa45398dae17aa296c331005914260ad80b521121c547d486270c420a2c126869b2546476495b8ebb1e82146c62592d50ba618e431d863d108a17ac83c9027117216fc2b2850912d2420a295c1b92309147e05a81b88a2700bc80d40918fda2012016c02d0121023e04793988947136c21e88a909450a5614d82951e25144624a849f220d140e3ad8284802b0c1400a923689f74de455342dd8f161e5416e889889f30bfc69944e785720b040279208811b023440444bf811a473225bc08d1c99120e04692b488ff02344004479811a1ffa224c2b91a460b021dfc7df0aad0e6e7d490531e820e6c036922e86e302d482842e79aba17d4a8e82e58e2610aa152c645049a19ac152868b24d6120c4368c112ba2002c22442a58cd6191412687c72a2220141ec86c2854706dc4c0426b81e604a41c28332847f1d54171871f1f3d08266f38f9d1fd63eb47c68f231d26049c11f4207a2d600242719244818705fc093851f28790246061808f811e024445a41ff892a056a0b1c5a5036e08b40f74145893e056a046c92d028a058c04692b719c502360a28163096e05140b1917119920a940468ce70b6a1c5466686ef02b6334a0b1d2a3199e4c6c38a852903fe362410381631b21081e0468d9882c70a940b18d1c83ff45c49518d0082c716d43778d06828b07fc152808d0c2a081c2f382e51102051425f852d02c620b430384e6828b148c15185e90ef2127c2cf88e311f61dd441b809f0ca2239448a81cd004e17bc4a381450ba620e413594af0411058e24f830105ce12fc2918005839a00140b142e790e62322172c1ff054a023430a82e5105a081c2f3845b09f617a2172c1ff054a023430a820722ca179a103c20713362202103c49f1a0d07fe0ff8511077e0dc41528715040e13e41728ced19fa11e417342e5854a0dc41df85110e2a07fc10384f905ca140c294847e8a070efc1b8808d054a16dc3bc849f05ce239c471884f11f6058c3ba85031a150b966898d7319f20b9c172816289f314b49ea420788b614ac95b8d7483ff14441df8371054a07fc6b784f9118622f442788e105ce35cc29c871519f2058c68941ff877e0dc41528513040e154c0ff4207a56e52ac6c441ff811a17841df8371054a16e42db81ff1902327c32e8bd883ff1c5464180a10b6e28b427184e50af207fc5118a390cae28da0ffc7bd03fe081c3da85b70b3a324c6438c910ef2168447f8d851a3233dc96a459d81522c4c32b8b108af316948a4822d2ad5144e2dc85b50b6e144c2f28c9b09c6329c32d8bea8a2716fc2a68d3b0a261dd447e82e68a9b154ca5545138b763612281c5bf0bc232342818c928a230efc1528371092e16e423d889d11c622dc8b984f90b76361427d8cbb1a3113ee2dc84bb88f638ec44f43bf877e146c2dd847fa56e36421dfc51b054a148c1df447985ca46e21dfd171256e34021b8c3710a36023495b8d9886e302341b88d988547022c2dc85b505450dc604688730bf2340c3fe80271b2607341b842a3892a237c1514371811a21cc68182a512f6362c69384f885cf127c45b42a38b6a12542ce414f8d6a17d4a228d5d2b86190c333408d829e207c15285ff05ce0a8c04685e911920dc46598880811b0a9440f814f05ce0a8c6308715011a347435a83bf288902360468ea911b60a2c01782cb1aa102362ff85b90b6a2114446808d0d6a35446ba84bb011618e423f408d90962404422888d25e2146c2ff8c5d0ce6529c3b885cd0e5a57746ba808d1a7d0a8e38b8ce30e2a1ad4a2292b728b60b2c66695dd0a361dc4145872d05450b9e173844b19910b9e2ff85b90b6a1c548ec84bf1a0233e467686b5288a0b2c04585f3294e18e41458cf108fe0b9c856889e86e316d424a8479113a45cc4718371097e148c2ce437189ce14b428d84f90bcd053e2ff876b0af2053c97884470012002c00793cb2926169c345837111b912ee079802f0b7216dc33886750d6e093425d87610f6e138c5ec44bb8b7216d42718bda896f14a466d43bf8c8610acaee42e5909e239a152c2a51b3e0b9440f8cea85cb0a946cf82e51aee178ca318d9c85cb0a946cf85b5089617fc97887150166146c68f83bf092a3654a9b8d8d09f6041c45e8d61113652b40468d40854b0b9438a8d1e806300c41524441805e0a6c12a42e585ca33ac9518d9c85cb367495b88730a3602cc1728845117213ec2948d8c85cb0b949888d5685cb33141728ceb1aae056c24f92851b290b961728d77199e365424983be85cb178c08882e4877f056c6ab434780ce10f498b818285e30bc41d7904c85e330f455142db8cb6426a132c3a7247506d67168e25093a36a203cc03f2249016611381890836157c2ad814d00b20d1c26585bb0b8612dc063807909c64c6c38a892d088a) (ReplayFast.packedGroup 6 0x55434183a702aa082420d922d0bfe1f9c8b8917519fe143c323844706f2003411f4155874e58c4104824d077a05540b985ff12fa48b4017821320b2191c952929084270e9c1de815502e64344109820d0ac614bcab94173877a0e9c0aa96310412502c9c283a321e608648c8897d245a49f439c8d9a82ab0e9cb1883bd041205549168215270a43cc4be87ed0d7a140c96b817300a6097a10ac41b02aa45d4aa485df13190556916868d041205548bf8215041e0d3c3cf85bb2ae50d3e104927c82ab0824346927d074e0ef4189827f069e46bc2b181550df60de21a7c34f19f5097e8a287f51aa5082612f83a70411097e00083a7077a17e4000824d10e655a4936905921a2084c12f8562877b0e9c91d892a87331c5423a42c583520b144bc41d982c2089403383bc8393000435f412d83920fec150833113920e64523822503b22c0c0968abd00ca4aa4226872d1d3e2bfc43088dd0fb2158c2d68b0a87332bc472182a0861f113c26a885c854307240968abd160e07645818af1061e2724b0782a1148d0c3e0e4872d025a2af40c48a4702b60c3a096c12d15e10c7e2af831e825b07243968399148e11fc4e4812d160e108457588eb0c3a2b9a096c1c90e5a0e6452393b3025911fe0e4872d0732291c3f895c1025b04b4575442183921cb41cc812d148d0feeb208af0863f4f5445941d983b22bc2187c63500d609120ecc31f025a156c523412d83921c440ad83ad025a2c1c80c963f03b209844e4892312120c3c57380df06424dfc33c8b0d28990c3e0e483ad025a2c1c38881d915e21fc448d887523f258fc4e49159233104b60e4815f0842056c19889c9071208940968821068247e41fd87b30fb22bc458586d115ce0124068830f08f20b0c16281a52a4e2bba1fdc1c90662330c4e443d78aea188a0e4cb090392157495b815b066227242b08a47044a019c2ac8b0302c20ef4a768afe87a74dd421543bd89aa0fea0e4cb09160e2bc411c81c909c22c2a1cccb0928420a820d6c7db0732247c0d68733126a1eec62343998fb6241c49995c8839308e49dc8abd02b6072452383991392541c040806b0ea6386a1ccc69b0392291c11c93b9157a1f6c0ad839900d2089461c8ae726fe4ab4997824487331f6c57f961d0ac20894523431f995e2baa150d641255a2c1c0c489c902b60ef41e983d715d62af4388806903b2249c42c82a104c20b4a166c41f0352120a155c54f25c109160408e1a800717cc3648c9d0ace244448b88b9109e000c27f42098a1e069c8318966840f091416941d3806a0ada0d3c5f91d9d063ea5183e124120af2026cd31009a155a0bec55d263503d69ee92450d79035642585d30ff1030e26a8c7e816b0de4207873c814700ac05140af9312200c69040899e92010e84880230085017e74b8e7f1e22450c0518f02808716143048f49213e028c7d8400190e6516431380b50c420a2c198824d0e2a45ac95192b712f632cc49691430a3641ac0e9805f01ea035406180430a560004288815b1456424c3bc909080030cc412680430a563f9c00080af0112127c3bc8a2a815f125451240899fba028c7b74043a28a27b44fd85990b1a01240b189f4800310fc0598955024e0734000909f02b6125488a8c8321f6010c295904f011202ba000c49f02b600047d940c3851602d4a2c88730e2a45ac951897b125a4adc28d805f01ea03540e986b10d720934659906b2286189c310869b02fa063c78882070185063e0c781a71d2d05f673c8e9102fa3c12061c0b5049a41ac95b851b22d6002c95187150c4e1884145869b034e02cc7628e991dd6056c2f8849301863bcc4af82ab1d421bf442a89731d61069e1988779031e3a1c01789fa831f028c5f7818e81eb450c07a8db51b5e36dc6098da281eb011470b81451cb5035602f81d30d621ae495b851b254621cca2c8715228624b431380b50c420a2c06a80b317de069c78b80f51cd5069e34d85f304aa212447c818f01ea069c7a4418f8be609544258901049a1a6c73f8779031e22fc31c85391ce1035602f81d3016a24b465992b70a364a8c43994590e2a450c4bd828b0d3608244aa831f07323c447628f05040e17c40ad80c31dd655dc06a895f108a0aac4288ea1059a3ac42df940524a90e6607a81cd00da5354849431fa41e3eca104c28b04120c7c09386c907323a1c74b815b0ef217bc47b89470b1e32dc488439981ea07347d887790bde23da18fcfab01ea3a42104cea9109223e4051817d01ea424418081a78ef2127c331417d9d52212c4808ebd1e061de44a385d3005e063a051cea9109a207442288b91a6e173c2c891a680bf4adc28d92a310e6516438a9143125a32cc4bd916b016a0a2c434836d0412398c920848f0a1217cc754843f024e1b2448c8d371c1250cc422822502fe017c0be87d91172258427e81a701460334a628cdd123e11fa104d2b70aa6157c0e980b503721c544bd8cb3125a45ac0048207254651641b686b909960cc4126906b001621cc315828b0d36147c24282091e463e0473d857925a9082605a81b90e2a21a4a2c9143051608245cf8f0b225e3fdc87a8497087e049c2f895770086443c422918528ce4122104c0b50e2a1214a2c86270c5618842ce8e931fea3fac24b843f1fb21f546079185042a0824a968399063d1676145869b1d52))))) (q (q (q (ReplayFast.packedGroup 6 0x42fc862d0c2251648b5803d056e0f1c01d8cc1031b32cc19241798bf2000431686112bba27f40a992a318ba21cc38a8399246a0f1c66081578b760c920a9c5f90662516431a862d0c221c540e94145a17a133c55484d11375045e0f5842a81f700bc34f80fa820b0f8c4ea40f7a162292a03ec31702ce5484221856f0ae200342ed852680e7034408292c3268101362f883010491008e02694350045013694286e3009a443401180210e2a4d74753852900fa01cc0bd89191f7a3a247d181451f81021e86380a31f8101f682e8ed12182051485f40738066516438a8543009e01f408a83ed01024d74294942d0bba17642f685d70a36013488680230042429427280870246005c2438dfd07e201cc0ad8e091d9a073459b40878a86013c4ba807d07da3a9c8ad8087004201246c1823b0056094c42288b91e5a10fc05181270d9242a43f9845709f901ce7de8e891f7207fc7d1404d82224a5495181d70fc9008e0118e2f009a4a541be404d804638bc88690cf00e6432494a803320ca037485b945926ba50b40ad85d90bba257c8f891e702221f9404a8eb7009a22ec25a81bb22ce089c41d850a81bb124c0ad40238042008c03990c9219a4a8c76c80dd039a03dc85b84951a42200c44688b9256e25ec28d90c3024e19da07bd0c925463b64832815b093e518c86740dd805e4192052c28b06ee0b4a039ccb32199008603980212b8d01ce7ab8f3b00e639cc7aa80211ea602947ac86b502b612543b58f50814b3cec0398e73028a3d52039d2a31ead008601085ff014900860108e731eb201cc24c8ccf1ea9029601092a51ce500860108dc3221a0292010c0210e2a3c62052cf3b1eb212740ad4021804217cc10e40219e760a6c7ab824d01ee0084220846903f221247a78f5110de172c7ac869f067d01ce0ad8f3a80a7029446880dd022e014c0398337014a4ab40178439079226b208bc0530d36064c0c4950281bb02943f88ec700a61a6c05280dd00e64ab40bd808111da1fc411c80f302f20e4c30c83b3244208e4196828081bb014c0398337014a488495683a70d3600bc4b787dd082a0ecc02489e7044205ec9a4884680e70294956922100a61a6c0178b2900e62cac0a9808101ba2c84373811706d618d49a48e66822f00bc59480731656037459086e702a6020405292ad00a640cc58f867f16520e9c34d84d301e229b206ec02f02a6292c040805316521f7405292ad074e03748198b1f27064f9206ec02f02a6014c59487dd014a4ab41d38a4b139e0894594855326924674591407392ae0292029c0a5005e014c5938e4300e64ab4910811701ba1c7208bc0a500a600bc0398b17164e390c5258331139e2cac08b8b290fb2330a08bc02f00a6029459386d1162a4ab47218a4b0662273c3a9855929da2c8c29f8b1e81bb0294acd802f00a62c9c12680a501e6055c3e895cc80e732bc0524053814a014c20492210149014e052802f00a64f8c024405380e60714062807301ba029472188d1005e1b440c681f700a6045c4fc41f7805e54fa0c6d2210fde06e41ec94ec80a7088405292ad0fde48841b383a70da208e4721802f022e27944f489ef1d3606a40299349277d014e01789e5084608841d3808101e627c41b4813f096e0c3410a816125e6223c9218283253a27cc0298577279d045e11080a5255a0e9c368802f065601945ca8b8f01a6107c0d4811702be0ecc5c640dd805e03745378153870e029206ec02f00e627dc1118bb503520294468896f032605ec1d78065010203749bc8c0b17ba034c0178bb5083e054c08bc479196103760c980a501e603748bf8321247a4ab4910887b12e213aa06ed393032501ce0e280a511a200bc1988189046a020453787f1255a01cc08b81f701ba18d4476815b072601ac14288331aba37da039c331014a488495687f1038a234447693b7076601ca0a9c15f07662eaa094c4112299029609480a5031202042ae823726361412094c02f014a06244be8081066209bc12f88ef1dbe093407982372066400c31a8505230a056c22c9499219648b498d803928320f6c4e3953d06690296052828d043204a455c80f32ad2061c2fc9535235618ca052c219070a04a455c824d01e61af4334866b02a60f1413f83190149054e146821904d600bc4ca8129070a03cc35e818d08362ae412682950f9a054c941828682a7039c017937f02a60b9214ac38501e61af40c6802f0836012414a937f014a054c392861705cb218c3d38eca852b1d6c3c8878f08961b3a146c219070a04a412680f307a61af4199893884330a345d1855d04310a3609482190fce2ae428d952a8433086428d812915721fb4a95427980b2012210cc2190abe2e8a10cc02f12fa2e8c10c812904f2273c5948a4b09c6154c58f8e9f164509e60178ba3251608fc3ec89eb14c6218497a423f805e2f1a10cc12904f20a340948ab9043208fc8734219907a0a34094821915710a360948ab9049a03cc9ac86250c3e0b94a9142798fda468212fc54f11dd08fe335847324da295459f4219a4ee1e7a10ac2951b720a346dd407384ba01cc1404209871e25c20b9c22514c505560aa820902e60e9c198871505720b0413c958c82e708541d3815504121c540b94215874e0554104940b270a1fb4aed82138e2a139a0b9d10d058105561d38209049a) (ReplayFast.packedGroup 6 0x8b4181402ba636157c2a992a50bae14a440f8ccf22e21c5401c866f2546000c062841b0056014ca75954b05a6010cae98d9b0771010e169805305620b44078848b008637aa02fc03f226d00ae0f38302800b3d6404390ce8007000c95285d72636154c1ef8465000a1394255400587be000c95285d72636154c23280e9002207ac9c385d9199e00e48b880c10fea08b4ade85c723ce07fa001c05f000a000c015852f29564bc4898402b805617fc223800900e2022c3cc87910c261e0c2a587c70d16570a045c02b0bfe111c00492f1107a4af2044c647295209ec338407180e200ac2ff844700161c548b8910d22864bc428d805f000a24b4044808b015e02c42f98c9d1ac6245c42788791cf902c60598f0f020e15949e59454815f24b438a917100be00ac88680710112022c978821b21c6146c02f871501460a2c71b89c722c1022e0fa808b1d163f3409684950f12320c7e3408b9e4a073c0968e95093612547f28c831fb5022638a92f10a363fcc86e91390be63dfc09394271e0d01c6002807100be44aa038c05f000a3c0402f80050112126c24a80708113017c00281788057017c0028003005644c202fc193256d00ae00187152956064c7fc94ab0a6a1c5428d8003125a00ac2a681eb000a064c095914100be0544045815b0111022ea5581930006126c24a815319064442015c005000644b4a558193226d00162a285290d25000e001935d0aa607aa001c0e1125a000c98d8443088a52ac95b85d7001211942a280051e021c549ea931b295600ac25084a5097601c68828c8322310016496871501c2000c98d94ab256e128425284430bae111400484650a8a44cc00585d90bda4f5432980051d223f846418fd70b76125c2b588c51fd604b43bc916d191a3e6c20982d8800b24b438a80e100064c6ca5584a1094a110c2eb8445001211942a2854b00164f540388ef5097643f425e85731dea074c2838005222d01c6001931b29564adc25084a50886175c222800908ca15146418f0109764412015ce911fe23c847f08fcb190602dc7eb400381c21c54496852f000600ac7f48ff719063f7c249815b1f6500ae38a852f000600ac0c98ff2805714a429780710006022c95285d7270e17642f6853501c21c540158c830da647c405887f5206635a2015c00301c21c540158fa901ba3f52015c07100724a942eb80af07be12e401540af8a5214bc038800301164a942f685350a361c541ef84a5015e378c78e8e851f8d02c62538f1f1ac63f22045c0e10e2a3fac7f08c831fae124c0ad8faa800701c495285d70072064c29785350a52146c070892d01160f7c25c8003005754f401540af89260852015d3870b8a087a001c92d0a6a00ac0018256805724b429a871506f9000e49680e10a3614a429a852f032601c4952808b190617b438a80af031a02c401580f905fe327400189171b92213c8e8402b8056358c051828b240a38da058cc830166444c249815b016241b20c6c51b22721b2486e82ff128a245c42791d111b6373a057d12b015e02cc88490db016300ac17f9468815f1de40578e471b9a38cc01584f8815f1de4012910509f24362045d119224e1c5488f8f772336028a038c1930a5e14d40708715125a06340e88071223e3be40ad908b1f521de40ad8c631e8101c60e8818d0e2a14d48a181930a5e14a428d892d19060f7c25281ed043208740598127039a04b48e982270116159c057898913460c0440180711bda0184058422782b6420210ec15b0a361de410a8fa718c63cfa10cc15b1d8a3bbc10ac7790ace11dc44e88e30b3507b67838ff323722114446847b22150746226892d0e2a0742002cf731fc2001488e41d383a6124c24f8eed19063bd20e9ceff222e125c6419102831b11340c98382823308a44ba40e183da0634265855307be074c070811903d750b42eb8d2483a706342a9812b0326157c38a958f0576063429784cb0aa6194c0c9821507be1a9c0e985350a361c5449684cb0ca6130c49491d703d642520f6c1d3031a064c29785350996194c38a892d00724a942eb938703da1afc2a986a707be04ac6928af309860aec81980e91a6224a40e287f51f5a42647a2877d1c7908560fb83de83ff1f1426241f98d4e31520fbc7ed2c7107b695285ed03a606340c985350a361c54496849902b607ae7d78f47213a028c09387790d9240341698911025622e4abd41d3831a064c2978529211e056c24c912a83a3146c29485350a5e064c7f683831e023df48959133000b0c0400241938bf2183c8b580fb00121554a1c418da9564adc22280090886175c2328545263611341c1817982b6423a0a9c92d225244840a9851b0a5214d488d80a31ef1054e22184452956175c0048d2d2235054672d8dd31cd2028c73040fb8c660004316403da54600f40a9800101f648b4029818d02a243da0a9c03d0bf218d431694ff0c224554a879429056d00f62fc803d1a7a03ee47992a30bf200043599277245a014c936881110e61b640ef825707de52da01ec153254617e401e869b00025164916805324da0d8c9a48e1f1c3a37647078da72372212447c865f0c7618f470990251bf500f60a992a30bf227f431a862d02f245ac0c986110c1a516401d803d06420c7412b92a706c607b445080490b7a0c944db8da101f607420c9d2a302a6)) (q (ReplayFast.packedGroup 6 0x16c895837d07ce02d42bf840a80b70c04780405783fe443404a87150bfe110c223892d00ae056c294802d21a60cc42af80bb00b607a202bc1ff125a17fc22187150ffa112c0168095221a015ca6986eb1b4a04b42ae815b017a425202bc44b03fe17fc3fe802d0432056c22384430a52443449690d300121c5404a84eb0b86157c2a980bb05820aec04492bf04364c2c924864300ad086e27585ff088e00243c8846b1f1d08660ad8b2f03ea0a8210ad4971ecd0016002811a83ff056c01285ff0086110a0fcc657061507be1128a9483db315426f8a0e83d7192c32786ca83d3000416041e787220c4c10f41e3878e014a064c0c900a5065e224819683c31f3cac641d38d1a1a243458bad10d907468fc887f0589073e0ad8e0c83630e5464284d5144d06be20d812c83571c54b1a4193805e2e820c3c02f14c5008e8b8802280f710e4029818700f600d411b9419231901ee0c3807b00a5061e02980f3055652cc0c38193005e58ccad38189126e516419891710046452c5e1419388722f820c6c1532559061e2ae823726ba11b203dc23700f646320bec7dd178505e60008d8e82cf2ee44f584dd1785054e38a802a82a30624040806f0a01052e3ec8e210f0900ae1e5815100560cc4ab8402b829600ac11a811b29a616ec1e3805305ea3d1c760909503de18a20a5c1e302220012015d2210056408c0c483c7010200ac2a7823506c610240a5402b82a2054c015914482a70cc49f5415183121a520a7c4cb0085050e2af80832b1a013c94a82b881f34a14a2c942d0c06438c88690e10f5a43743bc9171005a03e486e8ee303ea217c2ea413b81e60c92093c15b00490496029802481f717dc07d411fa7a2254a087c2c100021d242fb9424804b421c4bd80248217466c0d5810f0531009608580250a66422a012c10b06ba385401287151f52065482d85351e82047c75440258e2a3ea42f9835d1c2a00944258901109a207442288b921061b24085851b0a6a14bc7a0946b2109047e145919b0356043e3a9818682174adc843410985724a5415f410783ea368409640e9815202ac02440e58d4a48a48e540e18bea03ea06fc5ad25e1037635683d28183184407d40bd8c6a4b7a05dc86b233d02c62ef85d901f5025695185f923b250b422387150886002c0a780950662000435886b9125a1ff44bd80b100a60c948699391228a157c9a440b188561b6407d40958bf2110c2ae80950bf24a8c223800b0ea602c40a780fb0bbe18d4305952d246a24b40a1871505ae4514a7f83c7076a1d3c4f540b1829e1c542fc91d9254600040588d2b06d602de029832481631d4c01e85f90ea603ec35c86d9088e0d6c00083310c1e54b40a7801f00161c54a1691d92546014c9c891450c364d246ec8e1d1b7e369c70f8df11c22382c6fd806d0de902be2fc956d0885025638a85f9285a5092045c49d0525021e021935d256e000c496844502ce110c9788699001a176c38185150a2e1afc2ac85e1010e022c373809509b6136451d40959bbe137c64a408b824a137c26d8c88810f021c6ef84df192d021e26d84d91479010e0388331010e1a9c0218b49141d010e26d8042810f01c4297800311b901e628182d280e314bc00186a700e2455c3e295a5011607e42698c4c80e3000c038852f05c21a9c38a802d04821dac8a2807903f2137c4f6407989b6136450c4071945e0e540fc4043899a2842016c043005a04449ae800300724a1429492a50bb217740438071149a4a8c88682eb00de1fac03c81130d4e0cc4045815b06924252045c4d9099a317a03cd08700f2056a038ceb723ce0bac088807100de06ea043c0430a5a010c95285dd252a206c01c866f005a0bac08781090176456c41d8379008636f40168109021e4a942ee82eb26aa4a1440d81f1000604449ae852900e20fd42ec91e70176456c41d803900de2d14362828b038a4a54886866f25464f8c0be91570f8a103c190943f010e0e6c84a808b1b362f22045c499091a41fa043c02f02b62e94133402d805a010e40f8043010e106c01592a30e2a160416080f100a6426a021c08700b200ac9518715058205540214087800a0312021c05320c1001640f92a3007219bc38a86eb00564ab411b817d0312000c04580051316047c29e81b112550016045808700564a8c38a8581007219bc37592ad02fa40cc1989171254a4c6c667810b0bb2177428d852906fa47c400285810dd606241988039014224ac755929706f2010c1a58459213629d421d8ae5035e2d1a045c08700564a8c38a8581007219bc37592ad02fa062412680df22e24c6c667851b0a520df4045892b008616a2045c331000b03c400290c0810f00e4337881f0fc600ac95187150b021bac956817d20660624198931b199e154c93187a511aa021c755929700a60b6c4be408786620ca4029845e80e315fc2be87cb012a5694607402b807219bc0158035031205f4038898b03c60f6c11b811f0072333c95291570bae17743e18853074901c601580390cde4a8c8b895490179010e05d91690fe900ae01c9521018a010c98d92a300561c5415d81e703c21ddc02c81e9049a00e42948553114e2ebc903838d0fea04ec072875080870314116802b049a00e433792a30e2a45c495282bb2c1a0bdc2ed93b106b2095a015c03922e2333c01580c52c1a) (q (ReplayFast.packedGroup 6 0x154c5f241559786078cab140df81be1ea2089c0e9014e2f4207fc62f034902b6053806703b5020e056841b015a161404180ff036e08b4b014105882a077207fc08301fe2dec2c38b8481ff164c2c68b74810702b49f1810501fe02b42ae80ab02aa020c4eb8b5b09ba154c32b8b570e1e044a041c55d00b23aac32b80591436020c31a8a5100ce19cc7324155815a016407f815513ae02b402c8a510b0a574c5a985530aba02ac74f8b56820b03fc056858516be1574055805914ba278c2a98b81255a0e9c0f28e9f10522dcc49295d30209077611581b722e207c207fc0ff031a07742c98b5483bb06345af40ff8aba063407f411380a6411207fc3310c6a2d6c029867305b62c6a056c0ff015a06345af80ad031a166455d40ad822603fc2c281dd15764dcc2ae80ac83bb044c07f85990aba16140ee937316bd07760568b5e822703fc5658ac10b322dea082c949171103fe3f1858501fe455c0c684e50662044c2ca805316aa154c2ae845f0c6a077408282da83bb0cc45ad410580a6207c22592de81ff044c2c785950b0a041407f9597255a04d414640ff822616545aa80ff0abe294207fc1130b0a16542c780ff03b90a3649685e083bb47142ae89d700ce157c0418635005a36ca07fc10516aa275c8e2855f0aa629445ab80ff16a6138c0ee410596ea2774054810526e62d62082c55f051a138c5ac855d02090a364ee855f14ae2db407f855316f90a1e163836b0bc1044e0898ac10b0e2b14141c92d25e21782089c5850abe28fc2ae80ab050e0cc4089855305062b1c2728ac30fba4e0c55f42878abe28fc4e082fb1576154c9b98ac3050e0e9cacd4287844a02ac1439361158e138c55f42878fba0894033919c85070e9c8768aba840f0a2c10341fb919e204c2a0820503f6040a118c0b104610a06033868e84df09bc093427f925a00d2137cbd113da2e4c30e8bd2810f132c043404d892e0132051c51d0145004e0068012847b08f42e8421b8f92086a135c2210751097e01780a7044647a2129c0810771092604082b08487093479b4241862a186211dc02f06a908d6019836c84530dc41ec4227812a12ca10fc02f2521087614790ca84371f0c30041f98fbe11420fbc5470c09079e175840c83bb1d84345936f03ba120412686f70e0a143419341dd8fc21e9415287a8834b1dfc5e940f785263c32056c7a70abe069405589ab14ba28fc52582230fb2101407b846714ae168452980c5015a1e6a07bc0f704350696029817b0106031405681dd1b4e05ec9a480bb00ce19744f140ad815a06943f886af0d6a0ccc95641dd80a63b0a0d2c0830ce603c40d68db4815b1a6c31a867301e23c32055c0ab034a0772055cb5d015645dc5c540ab81562b240c489e104462da459481a5170e02b45ae81f919ae2d320d2cb69165202ac56480ad16ba0cc436889e11676088c26d8361101a228c0d28b8b0cba54920d2c1a522ee2d720d2cb2901562b241988b69015a031402981a481572da4594805316ba016420d8a5b171619740f38b8706621b444f08b3b015603442518b790b5e154cae98b7f03b22dc20f3c69b00b207760828b5c834b296c04182af1b4d041691092ad011b020431a808d00a6386a046c4170c6a02341698153074e014c9a483b322c241d403589bd020a01a44dd410580d226fc4d88469020902360a983a7035a02344d58a5b09be0ecc20b8a4f14ba014c9a481058e221964822408d82a60abc033810502a606b43ee83a707661c744e9840913c602343ac89d4820b054c0d687dd085a10bc1d383fd0f761ee433f86810e6e246c43f806713a2276c95f937f0586098480c89d303ba079c1f581a5020906b65358a58824f086c54e81f7154a049c5508a650ce619640d68a53043a2a8c31a86e7227a158c5458239043e241c48f839f074e0bc41fb9224843b2a2c0fb8aa504362a7410e812d0b2e29940d68127154208e410f8905122610dc1a98a86843f049c55081f7154a19643ed815b1f8a1a8c26584df0d0226d43c38a76843b543454541ad951608e49dc8a8b035a0ff49b541ad824e2a8455181f7154a086c54e86e71516299432c815b2c8206b210dca8b043607dc55281271542056c95683a70aba154c5518a9f0e1e411432c8a648437049c55084df136a063454541ff82a6546a0fbc9571515074693d8036824f0cc44da8a8b0da229dc06892d302b602ec093950d2c2204b41fe840914ca2a1c49f81d11015049e54592d3066202ec0ad8245012a0cc44da81f71536135409341f795164b4c0ff856309c611740fb8a8b25a607fc2b183310176020c52986d114ee056c97995e306862a020ffc33101762a2c3688a77136a154c54f830f1536138c35341f783fe07da021c0430433056c0128095011102f60ad91c08087132c02192b7017a056c0448087004902f604480050112056c05ac02500864d72044d1710e2a016c0ad8089016a4ab405e82c120c222cc49d40bd811256bc05ac71503c2056c16080bb1c35022638a815b03120fb404482c114a641847a3817f1c3502260c4805702b600b41218033250a020408a806f12ea3cd4096407d812a4adc021802480b724b4001855d0ab24d7495b82e300b616ec03e405b8aba1564222800d0886176c28a92b7125a1fa43aa871f05c6258ca55802d0e2a45c402b8fed2262) (ReplayFast.packedGroup 6 0x4d465181d50756061465287d901462c3c111884683ab30fc6578c66836f1f6443041a5a59a4d34906418598ce105c9108c66826b234463340e1a7be319a051d3e318cd01de0c68c66802b4a7c00a40718f621ee435440359fca449c88c80a3223d00ae01a802b00e209ec9784071806a0cc409a803500560004a6187ed0c8245d201ac5ff125a19cc01a87e31022090a01ac6730ce2529cae187e30f46191401a866d26e6171c10788c7098a009451781b0806b0dac0158135221a00d2015c02b026a01dc092807125e101de07087ed005601dc0298087030903863f680e0833f028c77a41858d5e00920bcc5ff029e110a00cd01d00321254148402b866200ac40f82fc8057207c0bc881f05961c54015854f05a6087c58d417985d635749809283050905063af875d21660b8a061cc4f0186063451040c38186050498f8126828305e402a8141191208e4061861d2772322a0bcc2390fe2050464480c311d64ee49868c3b191658fc093414181860504a108c4e8283313c1988a21024e089403380c30002056c47493b329da0e9c61d8c7f275a135498b920c8187030c4688c4e818705040618e43189d030e0a0815b018600945b18331144201a404a8244818705041988a210186050402b81b88283313c0a081270102056c5b1818d1442019431a8e1a8283062462788d102b628845b1863500d21fc4a89824481db40a435f82330fda016438a8e43066240a493e940b270a4a6c34381990b76000c496802d0ab6157c254813b08861114a5585db0012002c00680ed0fee121c3a0857b03860fa40798767228a081c83883cd10c503863a9822901c100760ce88670039048e2fa95c305cd03c60918140815b03c4056937116b503c607880ab16b602b4b0840f1968202b40d28771033e29640bc8b770fb21b9c4c98711075a2b1c39a8185123a2e0c48985890eae03c43c04185834a06144ef819f14b208940bc8b77197a04f4ade40ad96b6105405641a5834a2d6a0d6c5bb1cad06965c4841b015b02b4563419f833e0164563417982f206dc0c2855f035a06920dbc5af036d06962af8081034906de0cf8ac6834b014c70c419f96b602b60e2818513be01ac10888d1015602b40cf8b890fb22d9c062867301e2020c4bb8f090b422e0a0cfc18513be08442af85ad16ce031404081ad010636c2056c8d1015601ac0c289df16ee02b41fe83ff080a48945a58b89074e4dc4b158b4114b22d9c0af813f17ea020c410882310ea20bc8db936703a902b65bb88d1015607140c289df0422088c0568b890fb2165c37385311696067c66b8a58833f2e2446880ab132610249b88b40815b2ddc035805316ce020c0c289df015a45dc52c40ad827e02b20c2c18d16b505e60418b6682e3284c26b8c5a829701640934131805e0cc4035807b29a2205c0b88bbb09a6099a089c23f0dce4a2a070c71502f2044c070814b0002014c04a8025056a04c419893491c1e38740628da7093a2f54496877b1c3d05e60708753046103860008053012a1d4c09887150662470c35680e10e8a11cc062887303bd052e04a8753033e052c8e186ad01c20c1a0a5c7530002157c258803c82630254659932a8227354c1b18113012a4dec65f8fc32bb5044e6a981eb016102ce017815480ff507c0bc403380664a547fe404f82da04c43b64033a8b200b40898f11009e00cc03f828b2a4244ec8b880b326ba07340c2404f805a013c125814b05e6516410e414b903602cc788814b039a206c059800922d64d7408981858a3614a4a6a913482974a1489d41138be244f2070c60d01c1041638a910d0dd502fe74a829d1b65024e42f809280d72f0c0898bd1020a02fc2ca81b714de04fc0d28bed04420584b0894bf08122fe45da927f106220940c1814b13ee4ef40358b26829706945f681b714de058408280bf027e088408994bf17f22f442ca961108122ed493f8831104a019c0c1411397ee06dc53780bf034a2fb45e1870f020a04fc1108161116231b40c284ef10522fcc4928bf117f2105cacb9225058e063409a40bf820a07145e881a517da06dc537816102aa052c0ee89f702263ed45fb83ad075e2f0c5d58b27017e23ac5da8b9b0352136c25f41dd82962f949b681b714de0ebc5e1938d164d052e0828bd1036e29bc0d28bed02aa052c4fb806703ca136c41381752395052e0c68bc2820b01240828bf72a1a2f0a082cbc30092106c5fc8bd104ca04142c285930b1a2f941518bf2820b01240a585a50209052e024841b17f22fcc20a814b0dce2f940168c068297012420a936b164e1fc49398bab08362fe43ab87d9034a2fb40db8a6f0e1e05849e68e030296249448d844d119e21d49fd91ef09ea4f6c8db84f717ca098413184070b5e2e6c1ee9373031a41bc2e441b7836e06244fb84db17a106de13c81b717f206244fb81c503ba031408981550b763aea0eec55f038a2f442e08189018a27dc0898be50ac22fdc373892d1e1506de0d2855f038a06244fb8113018a2f442e087e3036e2f945f68bf309de07740d9964483bb08cc0c482c9018e3bfa0dbc55f050506969e081a517861fc42a9841b0ab206dc0ff89f6836f2f945fc8bf70dce1f641128067033649cc5d5419b875a066a0d2cbc3255a06dc5fc804907660f2c5d58bf7132606920edc3ad084d06de4ab8bc2834b)))) (q (q (ReplayFast.packedGroup 6 0x6c0474119823600b46d581191c1e056c24f85bb1c6902b605681488233046c718802d0231046e0898e38823336ac24e815b1c1d042e09f81ae80f3044c9c28078820b044cb0440ff8226502a05ad09b213a1de484a401b8036004c05a40fb8d8e0cc404a814326b903c60e280f081df27b40348b1c81c324b407087151d1d038677e80f9049617cc0778ef51df221cc73b8f311d520384422884d109622e440e8901042d03be4bd8ef881c303e42978529033e3bda06dc75913510366000929a8123044c35f407b899601d608981c880df45c410a8dca80af0004a76401b80f60634017833100d6004c016811b1af206240778057003600ac0a889371df25514048884510b6449480b872f151225cc821401b805a00bc198806b01e6004c17e811b00de531c6bc8189046e2a4400d88ad08c6086c7f78e0522960c1c6c3401b802600b408d95870036036c548824d005e0cc403582fd00ea35e40c49295286a45c4007914b06f20d3409c81311c09015e017833100d6134c54880568083511c9ae82c0806f049c09f812c803302541694013802613940208095006e006438a80d9022616ec2a984450886002c2ec848701fd00660898715006e0254020810b005a139400985bb0b8624b4070855d12c61d5417184452956110c38d87190e3e0024005800d0bb21454144818f090e0062070c5bb0e2a03640708037012a0104016818d09ca004c0c480fb01ff0b0407f40fba30a0b0408240e18b76004c02080950e2a036401b80e12189036604a80410ee500de020805b031a0cc462a818d0312046401b804102161394265833102b630246268c5701b203ec391831082330254020802d031a2ee40d5854f0e2a356208ac17d1789044e496800e8083004c13f80408223106c9da876e808301043f4810b005a139400983310b7615642ae874b0ea61c548b88443295611142eb85d90012002c0069203090e115400c815b021b182406140198032020c9874041a2e224b4020410b805a08dc009918c820b0ba44be4041802600ac02040ff8106017a07dcc5518a218dc62640c18bf2030207cc7150516042ca2c82f31be902468dc91248113009402980f30121013e1678147006724b47414031a2964182009c10d006250d4a2c803305d60f3c4b1917f05c6004c1ba87df0425004ea1a803328b20bac1e782e3038e4ef4018806f00ea043408a818901121c2c009841d0e761564027401385d601d4a2c8033079e071c9de806f01121c2c3df943505c6258c0888115031216ec3f4801304810226175806f00ea044408a80890b7607ca044c2eb28b200cc1e7943500620b8c1fc93bd080203e202bc02f177500ce02b808900664ab4198802f02aa01ec265805d251605f45c8868108a500ce03d802f0062516402e818906620e9c0158153126e0edc5f08033083601243b28bc5005e05f4825901f108e4cca019d435006600bc03d84cb02262e8c2a984e504cd02fe01582ec8113015c175943528b2041484d40578ca6015c088803101120bb412680fb017d022602b84ad0ca650d4a2c80ff0fc616ec92f831b007e022207fc111152102fe02b93bb0836012401896270ca650d40888a910996178405f40fb80620bac0b68dc6817f2e445dc8bc117760c245d840578ca600c408884cb00ba0cc407f8057252a451403587dd08de224c4919047031a02fca948218817f0edc5d0405783121c34093403180ae45c40184057822a0434175807509ca46142e185bb048e01bc0c483310266456c4338549160a015c28c92eb026d015e12392e305521f2c327963305a900c62dd84e5230a0bac03a824700de1fac94a85bb0222091c175806f00ea04642729185031a00c42a780ef00ae056c1a4826c80af091c175807500de16ec088811909ca46140c680310a9e516457e805e806316ec2a794350f5a00c416f917a806350d42a787ad082212b4175810d022a51640c48331246a05bc49b80310fc622548b88378801f2044007910d005a00ac0bc8057012a1c5497895490a5208d407d80bf008a396207dc09501f5015e007910d005a17fc97884470a5231da007c71525e2048c007910d0896015c016802b0a3614a42979549001604d47de83f301c104d68a18f251ff63fb40bf88431fe615942b393cb1fb5048e007844b00ae00b401592b712f632cc8b58715012a146c0a7800b003e3fa47f08fbb1d1e3c7c7f1817f092a210c7ea85652795003e886802b0496003c09192b7012a053c14c41238056003c12583f2801f18fc00792f0808f449c88c85211eed003e125910d00ae00ac02380830582015c023808322d600040078122808f14bc0a7802b026a06140239139012a448a0c2d12b012a445a09ad0c5012a42e2023c6c90be614bc0a7851b0896261c0ca877110962404376872d008e447c7bf822702fe50f2023c52f029e17fc023835681f7015c01580e18582020a05fc0bf1da903761be837908125172057c0451c4d02b638f9242807b09343f08001015a037411482dd007902b604a824d0fc21b043438689015e1bcc07d40a3a2e234242fe407798ce07746508135194603840568185194a01dc51880a3036e2ab2051c1351946038405681d50756028c587807714620f24b15806b00a6029c31a80691c56079c76041dd83ba156c55641dd81c202b403b8a3100ca) (ReplayFast.packedGroup 6 0x148428e825e80c31c3c4928923102607ec4848101020613cc278944d0d4a018403180cd0ff619ec33e8655107d016e03d8c51026a056c02d87ed01b20004a768c4d03b2135454981270782010a02dc05718ae31643ec807b18a2056c62a805b025a01640a582130c6e313493d81f280b7315462c807b18a2015c62b870f026a056c0e281ed1772044c009827d080a029c8098fc51dca0384629890d0b7610742d981fa80af158409a80b318b201ec628815b024e0764626805718aa07b402d80a11811016e09a815b00f6314409381d9189a1fa434b80b102561ebc9d4805b0f9215742dd83d7013e4afa02dc13502b601ec628812703b2313434b83e100b502c609a815b00f6314409381d90e4d0286068843d1026243461b8bb880f715642ad80b1014204b4135807b02ee1ca409a815b024e019c07e87ed00ae03646268c0909aa02f207ec0b103da03f2058c55b024e02c462a81ed0ab2315c94b8146816304d42ad80b101c706e462640b1824e056c06984d5050102862ac8059014202c407180fd98aa315c093807b026a056c1098121074e36b2071c0a1016204d402c8127044a01ec0bb872902b6058402b8c09189a019c05ec685241a202c8fc80bd04c20ed41d140b1826a07b402b8b48814304140f681050996016494b80e3024e315c2a980c308362ff462c87d9045a01ec394813502b61fb4a5884d5073e062c6268925027a1a2ca7680fd0c3202c452a80a10221041602c9297024e315c2a980c30836316409a815b020a249c1cf4147826a056c090407b8ab204d403d814b00ce089420d8c591862315c3ec8419033501ee2a980c300f604b409a817518120344618815b02bd01ee0ac8c5500f6051a0acc69b03da1a6c0ba81590306156c1094183816604d20acc12d026a05d460480d1186205642ae812d02b6030c0afc55b024e057c09f819e82b331646188c570aa6030c4c9815882eb051c0b08c55186204d42ac8c572c7e05620b0c7ed01b105662ad8126828f156c021855907b5050662a87dd0ac2315a090c7dd020a243c493951e820b2054415843d040a4e52074c0530002079a06fc049027e165409083a702f2077caca8831104a4a3c5df8559178a05640ed8871163502ce0d380b3083615642ae85612956049c141801301d206cc78040b3820a106c06f85590aba050426580b315f62bd457b812d082230bc57680e90cb623641418af88167051c06880d3040a080c0a084cb0aba156405980670836065406f83fd082205840c1823b104e05d48e58bb882c304fc62d809b00a9051e0a084cb0aba1564059841b032a037c1fe8411036e04fc10b8c651886051c0b082cc836f019c0cf820102c208ec5df4141820a106c009814101c203a409680a71771050626d81ec820b00f437f810481671bfc059803d020902ce029802f01be03cc05981b70446064c2088559177e026c9fb8bba81bf037c1e781dc81bf077437f87df0b62050406f41dd9d9e07740f885ff182907c62ed83750dfe00ac3d68129111654820eec5f90dfe014c11082270f5a1c1c3ef873f0c321d8431889a5268616ec01281f103ba06c2113c5f51d9d088e1e1833a81b7100c06d41158d36045200ec1910039088608983e4841300ac14341878066061a0fac1130f55079e0898d5a83cb044c37c41e382264a6a0e3c1130d75036608980d88373044c0dc41c382264e120dec05303cd067e1128346832f0ff4134416583ea1c820a6c63503c904be8b0820881fb089407e40e3885204d206ac5f123720354972409b81ce3ad2019c053079a014c01980858abe010203fc431038d013e0db805301e6044c03f4033a55a00bc029800101e606dc019820703c60c84161819304c20ab41538275125a021492d804f247a0de41a0829f0f82160c215837d032e0ff43888bb117824bec441887707160594a80404f8066014c0008207036e03cc1908275054e013a042c03b029a1e5c04d812f033e06f40e1403380a600040db8a990ac2014c00081b701e60ab418e80e3056602c416c803300a60ab41598084842f23445de41b1842e06c210fc02b2559051e0538146843b14ec010421b925a0de201ad2951eee37d401a40ef8e9e05e2002c00501dd078600281e0809f0934027401d849a00720b8c00502e107b600281ec842f00145174141849a050210ac00504dd032600280c8817b001405e4167800a059a109c0050d21021e0028086822f093408b4211800a464a063c005018d081e00288c6828b00140a241ff849a0efa0fec00504b1068e00281a283e700142124121800a04820f8c24d0e5506c600281b0837b09340de41eb800a22d20f3c00504a50796002824883c7001455841df800a46220eec24d1a3502ee00280ba83ab093449841c9800a07f20e3c24d12fd06ee00294ea836f001466041af800a2a5a0d5c0052691067e12681ba832f00149234195800a2dba0c7c0051a29063600294e8831300144ec4185800a27c20bec005135905e600289ea82db00144e24155800a27920a9c005140d054600289fe829300144f74147800a284a0a1c005143104e60028a04826f00142754135800a283a099c00513d903160028a1c803700145154013818a0016009801b000900de01b80c28247196c061409f813e048a098d2950036065a091c7690b7d046e089927c811f)) (q (ReplayFast.packedGroup 6 0x116022909d00c60094332849d0311018e01685bb1d8245c484a8f47010600d2030c7151f5d016e00094ee808700040b88076807300040d8401f80fa426a002d4590149000601c800100a61c540398091000a007c0418350803f07f4048400580e6007c0008053000a386a00fc7ed0122070c07f8113003e000438a802d0a26451430c81e30d1601842dd80ed00f221a404180ba803f010c03a8095003e00b408985bb00b5007e0dc8065003e01ec04c809d012a1d04031800100ce01ec008800b0fda044c07a8079017206f203dc7ed003e0004436807a80cf1fb400f80010d1a019c03dc4870c9a192435080fe80cf1a34aa3406580c60134044401f80e6000403280750fda00e4039806700020a5c2dd9171125a0de404f801f015615642ae81d516720b8ca518719088a49741f3807a813f156c2af925b088a497403d401f8e5a4ab401c8063000225f400f407b8016303a03ac09100e702540448071829e4ada00fc1ab003d01960e9811a80c70004916806300ca000c2484063805a044c031914500cf00049164065805a044c8a2406389c6461201cc00111ae03ea000c02d02c21c540898063228a0004969817880030004a76806500ea1c540898063228a00e407687ed01d2070c26592d314c62eec0b9806703b201cc5df8471174e00f40cb8bb30aa6037c5de40658fda03a4000807529da132c089871500c600e48a280ed172a055452f80d3087a203c5c8882507aa0eec5ce83891719018e00094ed00ea1c5401c80ed0fda046c07f81130ada0184005818d088a0aec29a852f110a171409d8baf02d1018600480110a490136ab28133099a052200dc067003501160168ec0807303ec0f440278dc2431a011c01f0046009a01ac77900c5009e5fd8026805351640f04027a50a206ca1a945926ba053c01a40238046007e00f81131c59007e00f87151bb9007e0308e25012a194c12580270b02007a013c69d03923bea00fc01f005a36a200fc01f1bfe4b544268849100e23e401480650c7a127c4a18027043a38ba014d2d5109a201c00f8dff007600840148e29093e009a014d2d5109223e44268807108a223401485f100c23894695804500e2389a00fc01f023200b46d48039007600840e5804d1c4601ec7148d2b08b602ba03dc585093e041a01cc0391b51007e00f807b037636a203dc01f00710196a908e288073018401c85371c52127c10c40399c5e194ca9091711c5239b4010849f00c5007e2f8824b003e00ec01c82551b522114446892d008a0194713407188b6198471140658a520de436f856500ca52f47114065892e11f2031c52301a9009e0e68027118101860e78113099600b40da405f89be048202dc03f01ee017c24a911080b321946f9848880af01ac26f8132807b015c093856100c2161402b812700b200f46568c41025a01ec6288c570e1e157c061805b0b46314c8d9824f027a30c49ae837a80c301ec6288057024e15840038b51026a01a402c812d04d6056c2af805b0fc60b2426580610282138c0d28c4c80c3015c093856118ae157c061805b0fc60b242658061124a001c5a88059025a00f462081a9195a04d4034826b00f631440ad94131772029c11d85232565018609a800716a201a4444846e80b7030c03d8c5118ae1c3c01e8c4100ae049c02c812d18b22ff43ec918301b500f602b812700b204b403d8c5100b6314c01e8c590ac2315c38787d90abe030c5fe92c9095e1cc201ec05b18a604d40038b5100d2015c0938059025a02cc2af84110186162c03085bb08221f8c031803d03ca071a031c00703da0492030c76303ea4d1c31a910d1cbd016e03d8057024e157c0618c510ac2315c3878043074e082402d8bf118b1016e4928813000e2d4402b8127038204d40348059025a1d04065893f1771015e09a800716a2089403d805718ae02cc02d8c55067a30e460480e7026a056c03d8c5103b23134112805b18aa001c5a8805718ae02cc19e8c3918121a5c07587e902f6020403284c70aba16ec2e281f70146030a02dc13502b601ec62881d901c5015e09a815b00f631440ec8c4d000e2d44b07886118aa1f64a76803d18b1001e09a800700c2015c466889300ce07b4237405780b601ec628800700ae315c9fd84ed00c606fc0bd811d089a018462a813502b6084c0ec963f189a30c407586970f5e16fc9d54063800e015c62b817b00c2315402d813502b6082c03180c31f16084c265813703a20482031c07b000e015c4ae4061800e01ec628813502b60004a7681d91899001e02d841b025a1f8c03d8c5100ae315c387813502b62ee4053800701b20004a768c09189a034422784d520cd001e02d841b025a04d40938bb9014e01ec628855f018609ac02b8c57131e26440ad8c5503da01846c086e3000e040c405881311a6243435280710ca6035c2f08c52800f3154093807b18a2016c2af80c300ae315c0ad81351322263c20d812d04d62ee405381ed00c236043878203040a001c407880d1026232c417890d0a821a94290851d24e9001e09a80cd019e080c02b8c5700b6049c2af80c318aa01ec628815b1322263c20d812d04d62ee405381ed00c2360437486e50dc62524387828b0202018c04f890d289a1a94038867b0cfa4934329884110fa178400383b118a613cc2c5856923dd027e053883503f6) (q (ReplayFast.packedGroup 6 0x1a40bc40158cae0392009c0132b5e0202009c013002200f426c80f9002a11bc44b8891102a241c00b801309b2000406281af0202127c35240178cae014c35240158b76025472f401380020044043805d00d2004c039801700ea005403b859301f2006404085bb00ea021c016917102c636c4054807a80331584000805d002a01dc00b8087002201a403c87d90dce11bc4498923073e504c04f855b00c900562ae855f0029005e00b808680270064009855f00ed006600980770aba0056033808701720044034800100ba01e404f87d9233a154c0324013810e0044034800100ba16240098081002a023c72f85bb1caa005e26d803c802b004c0338081000201742c4851b0eae1594043801100d21fa42ac806501221aac03d822d00ea136c07c80c70359004e2b0800100ba162428d856500f21f64373855b00ca0244a09870f0865004600d8b1a801f522400a400b803605f2004c3bb2559000e1978681121a1aa2000c0010b76000c004892d0f59000e0018009801e4bc2001c00b005a004c00181990132106c00d80331e6a0122001c00b0026003c0088563001e00043f18443088a000c141801700c6175c004922324250046005836911a21bfc2ac800f294a1b6c2f0800100c600441ce80c880271f8c20b800b06d6497c72280270f4a0da400780010036004c2ad83cd0db600643048b208027002c1b5836906b61f8c009841724be39140138209074e006c00780010996008c0104027805e025c0584023801e1f8c30485630a92005a010c06b14d22f9c0c28ba30241004e00d87150e5a0f441e7926500a606ac7058e191b7e387c3eb8dd8802300d4086400b80221f8c2ad8561001e00049ae93d5125a000c222828300c60c7c6b68e450016016426440118022003c000801326ba511c04a82bd0042105c0298035252d008637f81f880270044007800108360084009809526ba511c0118297057a06ac0418026804300dc9ea8020802300ec01c80110f1a003c3f1825d00124c9a008c7e30f4a1d7c2f08039025e004201cc00f000200e40bb816b072e158c09586ff294a07e40ff80ad0ec63ad4031403980720e841b287e3001e1784000803b0886018c22285d70012002c142886500061eba01dc00f256e010201cc92d24bd003e384855f0b5a00043f1800f0f5a24f42ae855300c600e41ce8417009d00e600d8035073a02ea017c321009d00460318000800f006c05140018226004400085ad1a11000620d80130002526c20b802f000e006c01c81df01c100e626c806a805f049400d80b2800300442d692b700221e4c20d85ad005e4f5412b86df0e2a00e4009811f00d6136400040398026038402381a280231f8c2e3820d005e00442a980179a121114001925f1c8a00342a840118fc6171c1079373007600bc2df80430836004c3f185c7041e082c16487712b0210d4b11956d0f4a13143ae93910072002c008801703d6038423085190e2a45ac4a791b10d32447c631806e8087106c00987e30b8e083c16493730dfe157409487a51c8a1b6c3af803b247a0b6426289510072038428381a2807702ac01f402f82260a3200dc113005a1c54017801b06c500be2af81d709d21c54017803b02262fbc49689550a460114434403b805e044c069401b8086012c38a809b0a2600bc01a801f007616ec434836b12aa1de400d812681371c54a2c93d28097012c021c02f007d00ee04d94470226106c065841b0026104420b803b005e00d404d8113228a2fbc05a802509f6029c0858042816b02d41b5804b805e012a05ac03b0136030c0178113003e00b44348bef12aa148c067403b8136044c20d802f12ca00ec1b1836906e65244002409b8aa6030c089802f016a1c243f187a50ebe588c208841b005e004c05f82d5013600e405e40bf817e45141b780cc81a7007c067c12300ed03360c082ef02fe4a5412d40c3805e16b401a80c3024e106c096813f0836004c089802f288e0d8c5f783690f424aac00240cb9aa63c9c1b140bd80c60092014d295005102d601a8126803b02d400e40578cae007a000c00100ad01de00080768177000410a406b800201aa05cc00103dd0236000808c816700040b340b180020842057c00101dd02ae0008206814f00040a240a580020942051c001029902860008982813f0004755409d800253fa04cc001265d02460009260811f000431a408b800229ea044c0011851021e000814280f7000457d4079800231e203ac00118a901ce0008c7280db000409c406780022a52032c00118dd018e000813680c3000460d405d800231ea028c001185900d601a8113003d012e04a892d000900d601a80458b7600fe0438024806b00d404a8025093a12640168ebe806b00b4149849f2129007638a8faf005a3b0484e80050056007c8b88f47003a022c24f83510049007600e803501aa4254290845b211d007601f91b520f90016030824b008a07840bd8131000a44340368f47009601449e98d9b011e03c400e405180c2092c02281e1213a04c47a3817b12322fec847404b80020114002909d00c204c47a38ea9108a214412581e1033a15840c8817b221a01b400f805d00460d141bb80510156012c802907504e205741c0837f060a41544558d9b205a246431e908f047a14a406e86e5135d0116030824b0b020b04022800f003d) (ReplayFast.packedGroup 5 0xc00283c90001000e0008003000a0f1c0034005a55a0002001c8d10003003400180530e2a0002001c00d00060f3404240038006006c1da83cf015d000e00680030032004c00280150212002c00d806b001201fc089801100c600c2002c00300320424130800f0036005c0024015803602ba009c0030032006c0078e04800704241308003001f1574014822e8007006c0358015022a05e426f800301a2204c188801314e100260078008803305bc0044015860a063a008d2bf001100060008fae801709dc00440018226005400880530002002c8b8892d04ad002e1b5804500150056000824b22e2086a008d171002a092c0088001021e0de200ad171005a006c125800d00220aec13083b5079e0f1c00a806b022a00640228187251625040c940198036024c0b24015802a0114125800d00220aec130801b076a0f3c1e38016802b0dac00d824b001a004415d8261076a0f1c01580190017003400e4001801a000400a80210016501c1b2801e804300041ad9220802b0004006824b00224c82000c02d002a008436a86030016000417c4021802a003400f8021002a092c015835f016e014c0224021802a00341ad801f80a6001200ac02d001a092c00882c1005600541af82bb071a098400d801902ae00fa00ac00d04961b34008c01103420044005801b078e49941db80ae802356bca2c824b03c1002e00888d10015004e26f843c8017488404692ac8013002c00a80130012006c98f8a5e8013004c468801b00d62e740aa800b002a58fc0048b8c8027006c5c8400b85160044468800b00362e72005c013051600840088053001600040a98657043e007a005c0690015004e005806900d9002e000828b00224ab41e483b3001601440a98c012c7e29f2005c28b00224ab41e4802700a6008c045800b1486004c01040238516004495683b3004e0e9c0008025005e1b9c0c5813f004500be1458011255a00ac02a802f0516014c02b8020805f0004012806d10c2154c044402785164f8c00840258fba1f64028402395c605b4112833880430544008801500a6234460e8021024e0044468801500a601a404792ad05a60c8c70d402180c205441d7805e802b014c01a8b30801b003400d805b0ea602741e383b5015d003638a800d28b20adc029807c801b030475780950bf2028406080a50132006c439892d0e9a0de400a806b009a00940798117088e003439e8273255a063a00ac5f90132030443980a5125a0de439f874d0c2201c401280f30dae0054260401980a60f3c00bc06b03264a2c80c8186800f014c00340158c9223d2009c4dd00290046008801b0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35970 : (runProg 6 (evenMask 217) (s35970,get4 s35970 0) p35970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h36 h52 h86 h88 h90 h98 h100 h102 h108 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35970 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3345,(R Z7309 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z731 15),Z4805,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1509,Z5442,Z1509,Z1509⟩,⟨(R u113 Z2574 113),Z6782,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3591,(R Z7545 u88 88),(R Z191 u100 100)⟩,⟨Z964,(R Z4982 u102 102),Z964,Z964⟩,⟨Z1911,(R Z5790 u102 102),Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6900,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z376,Z3823,Z7801,Z376⟩,⟨Z1095,(R Z5158 u102 102),Z1095,Z1095⟩,⟨Z2109,(R Z6159 u52 52),Z2109,Z2109⟩,⟨(R u90 Z3006 90),(R Z7024 u52 52),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z586,Z4346,Z586,Z586⟩,⟨Z1343,Z5302,Z1343,Z1343⟩,⟨(R Z2345 u111 111),Z6647,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3198,Z7168,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,(R Z7399 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z759 15),(R Z4869 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5488,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2680,Z6814,Z2680,Z2680⟩⟩,⟨⟨Z247,Z3671,Z7567,Z247⟩,⟨(R Z995 u52 52),(R Z5026 u102 102),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R Z1946 u34 34),Z5840,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2880 u52 52),Z6931,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R Z405 u88 88),Z3861,Z7828,(R Z405 u88 88)⟩,⟨(R Z1180 u88 88),(R Z5201 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2146,Z6234,Z2146,Z2146⟩,⟨(R u127 Z3056 127),Z7047,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4598 u102 102),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1390,(R (R Z5341 u32 32) u86 86),Z1390,Z1390⟩,⟨(R u112 Z2375 112),Z6713,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3222,Z7200,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,Z7470,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4905 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u98 Z1758 98),(R (R Z5654 u32 32) u102 102),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u113 Z2727 113),(R Z6853 u52 52),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3704,Z7676,(R Z295 u102 102)⟩,⟨(R Z1022 u88 88),Z5066,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2024 u111 111),(R Z6018 u52 52),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2909 u88 88),(R (R Z6956 u52 52) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z480 u26 26),Z3883,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1235,Z5244,Z1235,Z1235⟩,⟨(R Z2212 u44 44),Z6347,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3106,(R Z7088 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z660 79),Z4751,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1428,(R (R Z5368 u32 32) u86 86),Z1428,Z1428⟩,⟨(R u112 Z2494 112),Z6735,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u127 Z3248 127),Z7236,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3524,(R (R Z7509 u52 52) u88 88),(R u36 Z148 36)⟩,⟨Z917,(R Z4939 u86 86),Z917,Z917⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z5730 u32 32),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2776,Z6879,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z335 79),Z3745,(R Z7730 u52 52),(R u79 Z335 79)⟩,⟨Z1079,(R Z5087 u86 86),Z1079,Z1079⟩,⟨(R Z2054 u48 48),(R Z6090 u52 52),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2961,Z6986,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),Z4194,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1318 90),(R Z5277 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6531,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u127 Z3153 127),Z7124,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z705,Z4782,Z705,Z705⟩,⟨Z1470,(R Z5396 u86 86),Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6755,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z7272,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7332,(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R Z4827 u32 32),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u90 Z1527 90),(R (R Z5455 u32 32) u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2610 49),Z6792,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3613,(R Z7550 u88 88),(R u1 Z200 1)⟩,⟨Z969,Z4995,Z969,Z969⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z5799 u102 102),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2837 127),Z6905,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z380,Z3829,Z7807,Z380⟩,⟨Z1136,(R Z5163 u102 102),Z1136,Z1136⟩,⟨Z2115,Z6170,Z2115,Z2115⟩,⟨(R u90 Z3010 90),Z7032,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4434 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1366,Z5311,Z1366,Z1366⟩,⟨Z2354,(R Z6663 u52 52),Z2354,Z2354⟩,⟨Z3203,Z7172,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,(R Z7405 u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z786 79),(R Z4874 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5496,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2688,Z6825,Z2688,Z2688⟩⟩,⟨⟨Z262,Z3679,Z7656,Z262⟩,⟨Z1004,Z5033,Z1004,Z1004⟩,⟨Z1998,Z5872,Z1998,Z1998⟩,⟨(R Z2884 u52 52),Z6939,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u1 Z424 1),Z3866,Z7832,(R u1 Z424 1)⟩,⟨Z1186,(R Z5206 u86 86),Z1186,Z1186⟩,⟨(R u108 (R u98 Z2164 98) 108),Z6250,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,⟨(R u127 Z3063 127),Z7052,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4614 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1402,(R Z5346 u86 86),Z1402,Z1402⟩,⟨Z2381,Z6719,Z2381,Z2381⟩,⟨Z3226,(R Z7208 u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z113,Z3491,Z7485,Z113⟩,⟨(R u113 (R u65 Z857 65) 113),Z4914,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z5661 u32 32),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨(R u113 Z2738 113),Z6859,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3718,Z7684,(R (R Z299 u86 86) u102 102)⟩,⟨Z1032,Z5071,Z1032,Z1032⟩,⟨(R Z2029 u111 111),Z6031,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u49 Z2920 49),Z6971,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3915,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1260 u26 26),Z5251,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2219 108),(R Z6366 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3111 108),(R Z7093 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z682,(R Z4759 u102 102),Z682,Z682⟩,⟨(R u90 Z1432 90),(R (R Z5382 u86 86) u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2509 49),Z6740,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z7241,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3539,(R (R Z7519 u52 52) u88 88),(R u36 Z160 36)⟩,⟨Z927,(R Z4945 u86 86),Z927,Z927⟩,⟨(R u36 Z1825 36),(R Z5736 u32 32),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2781,Z6883,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z344 79),Z3756,Z7778,(R u79 Z344 79)⟩,⟨Z1083,Z5099,Z1083,Z1083⟩,⟨(R u112 Z2076 112),Z6098,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2979,(R Z7006 u52 52),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z543 79),Z4230,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1326 90),(R Z5283 u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2318,(R Z6591 u52 52),Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z7142 u52 52),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z714,(R Z4787 u86 86),Z714,Z714⟩,⟨Z1481,(R Z5402 u86 86),Z1481,Z1481⟩,⟨(R u113 Z2538 113),(R Z6761 u52 52),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7277,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,Z7371,(R u65 Z24 65)⟩,⟨(R u79 Z745 79),(R Z4851 u32 32),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u90 Z1533 90),(R Z5459 u32 32),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2624 113),(R Z6797 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3654,(R Z7555 u88 88),(R u65 Z225 65)⟩,⟨Z973,(R Z5006 u32 32),Z973,Z973⟩,⟨Z1928,(R Z5804 u102 102),Z1928,Z1928⟩,⟨(R u127 Z2847 127),Z6911,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z392,Z3842,(R Z7815 u52 52),Z392⟩,⟨Z1154,Z5180,Z1154,Z1154⟩,⟨(R Z2130 u97 97),Z6202,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u63 Z3025 63),Z7036,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4519 u32 32) u102 102),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1375,(R (R Z5316 u32 32) u86 86),Z1375,Z1375⟩,⟨Z2358,(R Z6691 u52 52),Z2358,Z2358⟩,⟨Z3212,Z7186,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3454,Z7423,(R u65 Z64 65)⟩,⟨(R u79 Z790 79),Z4886,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1653 u88 88),(R (R Z5599 u32 32) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2696 u100 100),Z6832,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z269,Z3684,Z7663,Z269⟩,⟨Z1011,Z5041,Z1011,Z1011⟩,⟨Z2004,Z5961,Z2004,Z2004⟩,⟨Z2891,Z6945,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R Z7840 u52 52),(R u65 Z446 65)⟩,⟨Z1194,(R Z5213 u102 102),Z1194,Z1194⟩,⟨(R u108 Z2174 108),Z6286,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7068 u88 88),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z645 79),Z4738,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z5352 u32 32) u86 86),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u112 Z2390 112),Z6727,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3232 63),(R Z7213 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,(R Z7490 u88 88),(R u65 Z118 65)⟩,⟨(R Z885 u26 26),(R Z4926 u32 32),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1771 36),(R (R Z5719 u32 32) u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2745 113),Z6863,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3724,Z7710,(R u15 Z308 15)⟩,⟨Z1064,(R Z5076 u86 86),Z1064,Z1064⟩,⟨Z2034,(R Z6046 u88 88),Z2034,Z2034⟩,⟨(R u113 Z2943 113),Z6976,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4006 u32 32),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1267 90),(R (R Z5259 u32 32) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2241 u111 111),(R (R Z6391 u52 52) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u108 Z3116 108),Z7110,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z691,Z4769,Z691,Z691⟩,⟨(R u90 Z1436 90),(R (R Z5387 u86 86) u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2515 49),(R Z6745 u52 52),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),Z7246,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z175,Z3553,(R Z7533 u88 88),Z175⟩,⟨Z941,(R Z4950 u86 86),Z941,Z941⟩,⟨Z1871,(R Z5742 u32 32),Z1871,Z1871⟩,⟨(R (R Z2802 u86 86) u102 102),Z6888,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z356,Z3771,(R Z7791 u52 52),Z356⟩,⟨Z1087,(R (R Z5139 u32 32) u102 102),Z1087,Z1087⟩,⟨Z2086,Z6111,Z2086,Z2086⟩,⟨(R Z2991 u26 26),Z7014,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4278 u86 86) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1332 90),Z5290,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2328,Z6614,Z2328,Z2328⟩,⟨Z3177,Z7151,Z3177,Z3177⟩⟩,⟨⟨Z720,(R Z4792 u86 86),Z720,Z720⟩,⟨Z1492,(R Z5407 u86 86),Z1492,Z1492⟩,⟨(R u49 Z2548 49),(R Z6765 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7282,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3415,Z7381,(R u65 Z29 65)⟩,⟨(R u79 Z751 79),(R Z4856 u32 32),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1542,(R Z5474 u102 102),Z1542,Z1542⟩,⟨(R u113 Z2635 113),(R Z6802 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,(R Z7563 u88 88),(R u65 Z233 65)⟩,⟨Z981,(R Z5011 u32 32),Z981,Z981⟩,⟨Z1938,(R Z5816 u102 102),Z1938,Z1938⟩,⟨Z2855,Z6916,Z2855,Z2855⟩⟩,⟨⟨Z401,Z3854,(R Z7820 u52 52),Z401⟩,⟨Z1174,(R Z5196 u86 86),Z1174,Z1174⟩,⟨(R Z2135 u97 97),Z6219,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3045 127),Z7041,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4550 u32 32),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1382,(R Z5321 u86 86),Z1382,Z1382⟩,⟨Z2368,(R Z6703 u52 52),Z2368,Z2368⟩,⟨Z3218,Z7195,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3460,Z7437,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4893,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1657 u88 88),(R Z5607 u32 32),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2700,Z6837,Z2700,Z2700⟩⟩,⟨⟨Z273,Z3697,Z7669,Z273⟩,⟨(R Z1018 u88 88),Z5058,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2010,(R Z5974 u88 88),Z2010,Z2010⟩,⟨Z2902,(R Z6951 u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R Z7850 u52 52),(R u65 Z452 65)⟩,⟨(R Z1203 u32 32),Z5219,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u98 Z2180 98),Z6323,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R (R Z3097 u44 44) u52 52),Z7081,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z656 79),Z4744,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1424 90),(R (R (R Z5364 u32 32) u86 86) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6731,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),Z7230,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3515,(R Z7504 u88 88),(R u65 Z129 65)⟩,⟨(R Z889 u26 26),Z4934,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1785,(R (R Z5724 u32 32) u102 102),Z1785,Z1785⟩,⟨Z2768,(R Z6871 u52 52),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z320 15),Z3738,(R Z7720 u52 52),(R u15 Z320 15)⟩,⟨(R Z1074 u86 86),(R Z5081 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z2042 36),Z6078,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2953 113),Z6981,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z507,(R Z4086 u102 102),Z507,Z507⟩,⟨Z1287,(R Z5263 u32 32),Z1287,Z1287⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6418,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u63 Z3128 63),Z7116,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,(R Z4775 u102 102),Z695,Z695⟩,⟨Z1440,(R Z5391 u86 86),Z1440,Z1440⟩,⟨(R u113 Z2526 113),(R Z6750 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),Z7268,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z184,Z3577,(R Z7539 u88 88),Z184⟩,⟨Z951,Z4959,Z951,Z951⟩,⟨Z1893,(R Z5750 u32 32),Z1893,Z1893⟩,⟨Z2806,Z6895,Z2806,Z2806⟩⟩,⟨⟨Z369,Z3813,(R Z7795 u52 52),Z369⟩,⟨Z1091,(R Z5143 u32 32),Z1091,Z1091⟩,⟨Z2104,Z6139,Z2104,Z2104⟩,⟨(R u90 Z2998 90),(R Z7019 u52 52),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z562,Z4322,Z562,Z562⟩,⟨(R u90 Z1338 90),Z5296,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2341,Z6631,Z2341,Z2341⟩,⟨Z3194,Z7156,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z726 15),(R Z4797 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1497,(R Z5416 u86 86),Z1497,Z1497⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6778,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨Z3324,(R Z7290 u52 52),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R Z7313 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z732 15),Z4806,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1510,(R Z5443 u32 32),Z1510,Z1510⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6789,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3593,(R Z7546 u88 88),(R Z192 u100 100)⟩,⟨Z965,Z4984,Z965,Z965⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z5791 u102 102),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u63 Z2824 63),Z6901,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z377,Z3826,Z7804,Z377⟩,⟨Z1096,(R Z5159 u102 102),Z1096,Z1096⟩,⟨Z2110,Z6163,Z2110,Z2110⟩,⟨(R u90 Z3007 90),Z7025,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R Z587 u44 44),Z4358,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1356,Z5304,Z1356,Z1356⟩,⟨(R Z2347 u111 111),Z6651,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3199,Z7169,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3433,(R Z7400 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),(R Z4870 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5491,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2682,Z6821,Z2682,Z2682⟩⟩,⟨⟨Z249,Z3672,Z7614,Z249⟩,⟨Z998,(R Z5027 u102 102),Z998,Z998⟩,⟨(R Z1950 u34 34),Z5850,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2881 u52 52),(R Z6932 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z406,Z3862,Z7829,Z406⟩,⟨Z1181,(R Z5202 u86 86),Z1181,Z1181⟩,⟨Z2155,(R Z6238 u88 88),Z2155,Z2155⟩,⟨(R u127 Z3057 127),Z7049,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z612,(R Z4601 u102 102),Z612,Z612⟩,⟨Z1392,(R (R Z5343 u86 86) u102 102),Z1392,Z1392⟩,⟨(R u112 Z2377 112),Z6714,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3223,(R Z7203 u88 88),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,(R Z7471 u52 52),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4906,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R Z5656 u32 32),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2731 113),Z6854,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3706,Z7677,(R (R Z296 u86 86) u102 102)⟩,⟨Z1023,Z5067,Z1023,Z1023⟩,⟨(R Z2025 u111 111),(R Z6019 u52 52),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2910 u88 88),(R Z6957 u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z483 u26 26),Z3884,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1247,Z5245,Z1247,Z1247⟩,⟨(R Z2214 u44 44),(R Z6350 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3107 108),(R Z7089 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z669,(R Z4752 u86 86),Z669,Z669⟩,⟨Z1429,(R (R Z5370 u32 32) u86 86),Z1429,Z1429⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6736,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨(R u127 Z3249 127),Z7237,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3525,(R Z7510 u88 88),(R u36 Z154 36)⟩,⟨Z922,(R (R Z4941 u32 32) u86 86),Z922,Z922⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z5731 u32 32),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2777,Z6880,Z2777,Z2777⟩⟩,⟨⟨(R u79 Z340 79),Z3746,(R Z7731 u52 52),(R u79 Z340 79)⟩,⟨Z1080,Z5089,Z1080,Z1080⟩,⟨(R u112 Z2064 112),(R Z6091 u52 52),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,(R Z6989 u52 52),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z530 15),Z4202,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1319 90),(R Z5278 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6570,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3154 127),(R Z7125 u52 52),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z706,Z4783,Z706,Z706⟩,⟨Z1471,(R Z5398 u86 86),Z1471,Z1471⟩,⟨(R u113 Z2533 113),Z6756,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7274,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3392,(R Z7340 u52 52),(R u65 Z20 65)⟩,⟨(R u79 Z742 79),Z4835,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1529,(R Z5456 u32 32),Z1529,Z1529⟩,⟨(R u113 Z2621 113),(R Z6793 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3620,(R Z7551 u88 88),(R u1 Z201 1)⟩,⟨Z970,(R (R Z5003 u32 32) u102 102),Z970,Z970⟩,⟨(R Z1923 u97 97),(R Z5800 u102 102),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2840 127),Z6906,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z383,Z3830,(R Z7812 u52 52),Z383⟩,⟨Z1150,(R Z5164 u102 102),Z1150,Z1150⟩,⟨Z2116,Z6175,Z2116,Z2116⟩,⟨Z3012,Z7033,Z3012,Z3012⟩⟩,⟨⟨(R Z591 u44 44),(R Z4470 u32 32),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1367,Z5312,Z1367,Z1367⟩,⟨Z2355,Z6667,Z2355,Z2355⟩,⟨Z3208,Z7181,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,(R Z7407 u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z787 79),(R Z4875 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5506,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2691,(R Z6826 u52 52),Z2691,Z2691⟩⟩,⟨⟨Z263,Z3680,(R Z7657 u52 52),Z263⟩,⟨Z1005,Z5037,Z1005,Z1005⟩,⟨Z2001,(R Z5899 u88 88),Z2001,Z2001⟩,⟨(R Z2885 u52 52),Z6942,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R Z7837 u52 52),(R u1 Z426 1)⟩,⟨Z1188,(R Z5207 u86 86),Z1188,Z1188⟩,⟨(R u98 Z2167 98),Z6270,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3068,(R Z7054 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z622 15),Z4734,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1403,(R Z5349 u86 86),Z1403,Z1403⟩,⟨Z2384,Z6720,Z2384,Z2384⟩,⟨Z3227,(R Z7209 u88 88),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3493,(R Z7486 u52 52),(R u65 Z115 65)⟩,⟨Z864,(R Z4921 u86 86),Z864,Z864⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5662 u32 32),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u113 Z2739 113),(R Z6860 u52 52),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3719,(R Z7685 u52 52),Z300⟩,⟨Z1046,Z5072,Z1046,Z1046⟩,⟨Z2030,Z6034,Z2030,Z2030⟩,⟨(R u49 Z2921 49),Z6973,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3982,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1262 90),Z5255,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2223 108),(R Z6370 u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3113 108),(R Z7094 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z688,Z4761,Z688,Z688⟩,⟨(R u90 Z1433 90),(R (R Z5383 u86 86) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2510 49),Z6741,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z7242,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3543,(R Z7520 u88 88),(R u36 Z161 36)⟩,⟨Z936,(R Z4946 u86 86),Z936,Z936⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),(R Z5737 u32 32),(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,⟨Z2790,Z6884,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z346 79),Z3763,(R Z7779 u52 52),(R u79 Z346 79)⟩,⟨Z1084,(R Z5118 u102 102),Z1084,Z1084⟩,⟨(R (R Z2079 u100 100) u102 102),Z6099,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2988 u26 26),Z7008,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z544 79),Z4242,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1327 90),(R Z5284 u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2319,Z6599,Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z7144,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z717,(R (R Z4788 u32 32) u86 86),Z717,Z717⟩,⟨Z1482,(R Z5403 u86 86),Z1482,Z1482⟩,⟨(R u113 (R Z2540 u97 97) 113),Z6762,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u127 Z3297 127),Z7279,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,(R Z7374 u52 52),(R u65 Z25 65)⟩,⟨(R u79 Z747 79),(R Z4852 u32 32),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1536,(R Z5461 u32 32),Z1536,Z1536⟩,⟨(R u113 Z2632 113),(R Z6798 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3656,(R Z7556 u88 88),(R u65 Z226 65)⟩,⟨Z975,(R Z5007 u32 32),Z975,Z975⟩,⟨Z1932,(R Z5806 u102 102),Z1932,Z1932⟩,⟨(R u127 Z2849 127),Z6913,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z394,Z3847,(R Z7816 u52 52),Z394⟩,⟨Z1167,Z5182,Z1167,Z1167⟩,⟨(R Z2131 u97 97),Z6203,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u63 Z3030 63),Z7037,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4534 u32 32),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1376,(R (R Z5318 u86 86) u102 102),Z1376,Z1376⟩,⟨Z2365,Z6695,Z2365,Z2365⟩,⟨Z3213,(R Z7188 u88 88),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3455,(R Z7431 u52 52),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u112 (R u79 Z791 79) 112),Z4888,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z1654 u88 88),(R Z5601 u32 32),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2697 u100 100),Z6833,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z270,Z3686,(R Z7664 u52 52),Z270⟩,⟨Z1012,Z5054,Z1012,Z1012⟩,⟨Z2006,Z5962,Z2006,Z2006⟩,⟨Z2896,(R Z6946 u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R Z7841 u52 52),(R u65 Z447 65)⟩,⟨Z1195,Z5214,Z1195,Z1195⟩,⟨(R u108 (R u98 Z2176 98) 108),Z6290,(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,⟨(R Z3093 u52 52),Z7071,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4740 u32 32),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1421 90),(R Z5356 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2399 u102 102),(R Z6728 u52 52),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3234 63),(R Z7214 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R Z7494 u88 88),(R u65 Z126 65)⟩,⟨(R Z886 u26 26),(R Z4928 u102 102),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u36 Z1772 36),(R (R Z5720 u32 32) u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2753,Z6865,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3733,Z7714,(R u15 Z309 15)⟩,⟨(R Z1070 u86 86),(R (R Z5077 u32 32) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u36 Z2036 36),(R Z6047 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2946 113),Z6978,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4014 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1268 90),(R Z5260 u32 32),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z6394 u88 88),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u108 Z3117 108),Z7111,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z692,Z4771,Z692,Z692⟩,⟨Z1437,(R (R Z5388 u86 86) u102 102),Z1437,Z1437⟩,⟨(R u49 Z2518 49),Z6746,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R Z7262 u52 52),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z178,Z3557,(R Z7535 u88 88),Z178⟩,⟨Z948,(R Z4951 u86 86),Z948,Z948⟩,⟨Z1873,(R Z5744 u32 32),Z1873,Z1873⟩,⟨(R (R Z2803 u86 86) u102 102),Z6889,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z359,Z3773,Z7792,Z359⟩,⟨Z1088,(R Z5140 u32 32),Z1088,Z1088⟩,⟨Z2087,(R Z6114 u88 88),Z2087,Z2087⟩,⟨Z2992,Z7015,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z555 79),(R Z4302 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1333 90),Z5291,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2329,Z6615,Z2329,Z2329⟩,⟨Z3183,Z7152,Z3183,Z3183⟩⟩,⟨⟨Z721,(R Z4793 u86 86),Z721,Z721⟩,⟨Z1494,(R Z5409 u86 86),Z1494,Z1494⟩,⟨(R u49 Z2550 49),Z6772,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,(R Z7287 u52 52),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3417,Z7382,(R u65 Z31 65)⟩,⟨(R u79 Z752 79),(R Z4857 u32 32),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u90 Z1545 90),(R Z5478 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2636 113),(R (R Z6803 u52 52) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3665,(R (R Z7564 u52 52) u88 88),(R u65 Z237 65)⟩,⟨Z982,(R Z5021 u102 102),Z982,Z982⟩,⟨Z1939,Z5823,Z1939,Z1939⟩,⟨Z2859,Z6921,Z2859,Z2859⟩⟩,⟨⟨(R Z402 u88 88),Z3858,Z7821,(R Z402 u88 88)⟩,⟨(R Z1176 u88 88),(R (R Z5197 u32 32) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2136,(R Z6222 u52 52),Z2136,Z2136⟩,⟨(R u127 Z3049 127),Z7042,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z608,(R Z4590 u102 102),Z608,Z608⟩,⟨Z1387,(R Z5324 u86 86),Z1387,Z1387⟩,⟨(R Z2369 u48 48),(R Z6706 u52 52),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3219,Z7196,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3462,Z7442,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4901,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5618 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),Z6838,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z275,Z3699,(R Z7670 u52 52),Z275⟩,⟨(R Z1019 u88 88),(R Z5062 u32 32),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2013,Z5987,Z2013,Z2013⟩,⟨Z2906,(R Z6952 u88 88),Z2906,Z2906⟩⟩,⟨⟨Z455,Z3880,Z7851,Z455⟩,⟨(R Z1204 u32 32),Z5220,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u98 Z2182 98),Z6327,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3099,(R Z7083 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z657 79),Z4748,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1425,(R (R Z5365 u32 32) u86 86),Z1425,Z1425⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6732,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨(R u63 Z3241 63),Z7231,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,(R Z7505 u88 88),(R u65 Z130 65)⟩,⟨(R u90 Z904 90),Z4935,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1791,(R Z5725 u32 32),Z1791,Z1791⟩,⟨Z2769,Z6872,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z328 79),Z3739,Z7722,(R u79 Z328 79)⟩,⟨Z1075,(R Z5082 u86 86),Z1075,Z1075⟩,⟨(R u36 Z2043 36),Z6079,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2955 113),Z6983,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z512,(R Z4126 u86 86),Z512,Z512⟩,⟨(R u90 Z1315 90),(R Z5265 u32 32),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6423,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u63 Z3140 63),Z7117,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z696,Z4776,Z696,Z696⟩,⟨Z1445,(R Z5392 u86 86),Z1445,Z1445⟩,⟨(R u113 Z2527 113),Z6751,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R Z7269 u52 52),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z188,Z3578,(R Z7542 u88 88),Z188⟩,⟨Z952,Z4963,Z952,Z952⟩,⟨Z1894,(R Z5751 u32 32),Z1894,Z1894⟩,⟨(R u63 Z2808 63),Z6897,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z372,Z3814,Z7796,Z372⟩,⟨Z1092,(R Z5145 u32 32),Z1092,Z1092⟩,⟨Z2105,Z6143,Z2105,Z2105⟩,⟨(R u90 Z3001 90),Z7020,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z565,(R Z4326 u32 32),Z565,Z565⟩,⟨(R u90 Z1339 90),Z5297,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2342 u111 111),Z6638,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3195,Z7157,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z727 15),(R Z4798 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1499,(R Z5417 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2571 113),(R Z6779 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3325,(R Z7291 u52 52),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R (R Z7317 u52 52) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z735 15),Z4810,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1520,Z5447,Z1520,Z1520⟩,⟨(R u113 Z2576 113),(R Z6790 u52 52),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3595,(R Z7548 u88 88),(R Z193 u100 100)⟩,⟨Z966,(R Z4991 u32 32),Z966,Z966⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z5793 u102 102),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u63 Z2826 63),Z6902,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z378,Z3827,(R Z7805 u52 52),Z378⟩,⟨Z1129,(R Z5160 u102 102),Z1129,Z1129⟩,⟨Z2112,Z6166,Z2112,Z2112⟩,⟨Z3008,Z7026,Z3008,Z3008⟩⟩,⟨⟨(R Z588 u44 44),Z4362,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1363,Z5306,Z1363,Z1363⟩,⟨Z2348,Z6659,Z2348,Z2348⟩,⟨Z3200,(R Z7170 u52 52),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R Z7403 u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z763 15),(R Z4871 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5492,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2684,Z6822,Z2684,Z2684⟩⟩,⟨⟨Z255,Z3675,(R Z7631 u52 52),Z255⟩,⟨Z999,(R Z5028 u102 102),Z999,Z999⟩,⟨Z1977,Z5851,Z1977,Z1977⟩,⟨(R Z2882 u52 52),Z6934,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R Z7830 u52 52),(R u1 Z414 1)⟩,⟨Z1183,(R Z5203 u86 86),Z1183,Z1183⟩,⟨(R Z2159 u44 44),Z6242,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3061 127),(R Z7050 u52 52),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,(R Z4602 u102 102),Z618,Z618⟩,⟨Z1393,(R Z5344 u86 86),Z1393,Z1393⟩,⟨(R u112 Z2378 112),Z6716,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3224,(R Z7204 u88 88),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,Z7472,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4910 u32 32),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z5658 u32 32),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2732 113),Z6855,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3708,(R Z7682 u52 52),(R (R Z297 u86 86) u102 102)⟩,⟨Z1025,Z5068,Z1025,Z1025⟩,⟨(R Z2027 u111 111),Z6027,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2911 u88 88),(R Z6958 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z484 u26 26),Z3885,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1248,Z5246,Z1248,Z1248⟩,⟨(R u108 Z2217 108),(R Z6354 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3108,(R Z7091 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z671,Z4753,Z671,Z671⟩,⟨Z1430,(R (R Z5371 u32 32) u86 86),Z1430,Z1430⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6737,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨(R u127 Z3250 127),Z7239,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z158,Z3536,(R Z7511 u88 88),Z158⟩,⟨Z925,(R (R Z4943 u86 86) u102 102),Z925,Z925⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z5732 u32 32),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2778,(R Z6881 u52 52),Z2778,Z2778⟩⟩,⟨⟨(R u79 Z341 79),Z3747,Z7732,(R u79 Z341 79)⟩,⟨Z1081,(R Z5091 u32 32),Z1081,Z1081⟩,⟨(R u112 Z2065 112),Z6093,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2968,Z6990,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z531 15),(R Z4210 u32 32),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1321 90),(R Z5279 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2295,Z6578,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z7126,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z708,(R Z4784 u86 86),Z708,Z708⟩,⟨Z1478,(R Z5400 u86 86),Z1478,Z1478⟩,⟨(R u113 Z2534 113),Z6757,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),(R Z7275 u52 52),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3393,(R Z7350 u52 52),(R u65 Z21 65)⟩,⟨(R u79 Z743 79),(R Z4838 u32 32),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1530,(R Z5457 u32 32),Z1530,Z1530⟩,⟨(R u113 Z2622 113),(R Z6794 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3642,(R Z7553 u88 88),(R u1 Z213 1)⟩,⟨Z971,(R Z5004 u32 32),Z971,Z971⟩,⟨Z1926,(R Z5801 u102 102),Z1926,Z1926⟩,⟨(R u127 Z2841 127),Z6908,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z386,Z3831,Z7813,Z386⟩,⟨Z1151,Z5169,Z1151,Z1151⟩,⟨Z2119,(R Z6178 u88 88),Z2119,Z2119⟩,⟨(R u63 Z3023 63),(R Z7034 u52 52),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4478 u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1369,(R Z5314 u86 86),Z1369,Z1369⟩,⟨Z2356,Z6671,Z2356,Z2356⟩,⟨Z3210,Z7184,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,(R (R Z7408 u52 52) u88 88),(R u65 Z62 65)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4877,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1644,Z5507,Z1644,Z1644⟩,⟨(R Z2694 u100 100),Z6827,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z267,Z3682,Z7660,Z267⟩,⟨Z1006,Z5039,Z1006,Z1006⟩,⟨Z2002,Z5957,Z2002,Z2002⟩,⟨Z2886,(R Z6943 u52 52),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z434 65),Z3873,Z7838,(R u65 Z434 65)⟩,⟨Z1189,Z5210,Z1189,Z1189⟩,⟨(R u98 Z2171 98),Z6278,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3071,Z7056,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z633 15),(R Z4735 u86 86),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1404,(R Z5350 u86 86),Z1404,Z1404⟩,⟨(R u112 Z2386 112),Z6724,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3228,(R Z7211 u88 88),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R Z7487 u52 52),(R u65 Z116 65)⟩,⟨Z876,Z4922,Z876,Z876⟩,⟨Z1765,(R (R Z5717 u32 32) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6861,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3721,(R Z7686 u52 52),(R u15 Z302 15)⟩,⟨Z1048,(R Z5073 u86 86),Z1048,Z1048⟩,⟨(R u36 Z2031 36),Z6035,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u49 Z2932 49),Z6974,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z497 90),(R Z3986 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1264 90),Z5256,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2224 108),(R Z6378 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3114 108),Z7107,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z689,Z4765,Z689,Z689⟩,⟨(R u90 Z1434 90),(R (R Z5384 u86 86) u102 102),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2511 49),Z6742,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),Z7244,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z172,Z3546,(R Z7521 u88 88),Z172⟩,⟨Z938,(R Z4947 u86 86),Z938,Z938⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5738 u32 32),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R Z2800 u102 102),Z6886,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z349,Z3765,Z7781,Z349⟩,⟨Z1085,(R Z5127 u32 32),Z1085,Z1085⟩,⟨Z2083,Z6103,Z2083,Z2083⟩,⟨(R Z2989 u26 26),Z7010,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4254 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1328 90),Z5287,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2321,Z6603,Z2321,Z2321⟩,⟨(R u127 Z3166 127),(R Z7149 u52 52),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z718,(R (R Z4790 u86 86) u102 102),Z718,Z718⟩,⟨Z1490,(R Z5405 u86 86),Z1490,Z1490⟩,⟨Z2541,Z6763,Z2541,Z2541⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7280 u52 52),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z7379,(R u65 Z26 65)⟩,⟨(R u79 Z748 79),(R Z4853 u32 32),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u90 Z1538 90),(R Z5462 u32 32),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2633 113),(R Z6799 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3658,(R (R Z7561 u52 52) u88 88),(R u65 Z227 65)⟩,⟨Z976,(R Z5009 u32 32),Z976,Z976⟩,⟨Z1933,(R Z5814 u102 102),Z1933,Z1933⟩,⟨(R u127 Z2850 127),(R Z6914 u52 52),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z397,Z3848,Z7817,Z397⟩,⟨Z1168,(R Z5193 u86 86),Z1168,Z1168⟩,⟨(R Z2133 u97 97),Z6207,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u63 Z3035 63),Z7038,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4542 u32 32),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1377,(R Z5319 u86 86),Z1377,Z1377⟩,⟨Z2366,Z6699,Z2366,Z2366⟩,⟨Z3214,Z7190,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,Z7432,(R u65 Z66 65)⟩,⟨(R u79 Z792 79),Z4889,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1655,(R Z5605 u32 32),Z1655,Z1655⟩,⟨(R Z2698 u100 100),Z6835,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z271,Z3688,Z7665,Z271⟩,⟨Z1016,Z5055,Z1016,Z1016⟩,⟨Z2007,Z5963,Z2007,Z2007⟩,⟨Z2897,(R Z6947 u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z449 65),Z3877,Z7842,(R u65 Z449 65)⟩,⟨Z1198,Z5215,Z1198,Z1198⟩,⟨(R u108 (R u98 Z2177 98) 108),(R Z6294 u88 88),(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,⟨(R Z3094 u44 44),Z7078,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4742 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1422 90),(R Z5360 u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6729,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R Z7224 u52 52),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R (R Z7498 u52 52) u88 88),(R u65 Z127 65)⟩,⟨Z887,Z4930,Z887,Z887⟩,⟨(R u36 Z1773 36),(R (R Z5722 u32 32) u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2766,(R Z6866 u52 52),Z2766,Z2766⟩⟩,⟨⟨(R u15 Z314 15),Z3735,(R Z7715 u52 52),(R u15 Z314 15)⟩,⟨(R Z1071 u86 86),(R (R Z5079 u86 86) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u36 Z2037 36),Z6066,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2947 113),(R Z6979 u52 52),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4062,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1273,(R Z5261 u32 32),Z1273,Z1273⟩,⟨(R u108 Z2271 108),(R Z6398 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3119,Z7114,Z3119,Z3119⟩⟩,⟨⟨Z693,Z4772,Z693,Z693⟩,⟨Z1438,(R (R Z5389 u86 86) u102 102),Z1438,Z1438⟩,⟨(R u49 Z2524 49),Z6747,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7265,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z179,Z3572,(R (R Z7536 u52 52) u88 88),Z179⟩,⟨Z949,(R Z4955 u32 32),Z949,Z949⟩,⟨Z1880,(R Z5745 u32 32),Z1880,Z1880⟩,⟨(R (R Z2804 u86 86) u102 102),Z6890,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z365,Z3774,Z7793,Z365⟩,⟨Z1089,(R Z5141 u32 32),Z1089,Z1089⟩,⟨Z2095,Z6134,Z2095,Z2095⟩,⟨(R u90 Z2995 90),Z7016,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4310 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1335 90),Z5293,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2338,(R Z6619 u52 52),Z2338,Z2338⟩,⟨Z3188,Z7154,Z3188,Z3188⟩⟩,⟨⟨Z722,(R Z4794 u86 86),Z722,Z722⟩,⟨Z1495,(R Z5410 u86 86),Z1495,Z1495⟩,⟨(R u113 Z2568 113),(R Z6776 u52 52),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3318,Z7288,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3418,(R Z7392 u52 52),(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z754 79),(R Z4858 u32 32),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1550 u86 86),(R Z5479 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2645,(R Z6804 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z238 65),Z3666,(R (R Z7565 u52 52) u88 88),(R u65 Z238 65)⟩,⟨Z984,(R Z5022 u102 102),Z984,Z984⟩,⟨Z1940,Z5825,Z1940,Z1940⟩,⟨Z2874,(R Z6929 u52 52),Z2874,Z2874⟩⟩,⟨⟨(R Z403 u88 88),Z3859,Z7822,(R Z403 u88 88)⟩,⟨(R Z1177 u88 88),(R (R Z5199 u86 86) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2142,(R Z6223 u52 52),Z2142,Z2142⟩,⟨(R u127 Z3050 127),Z7045,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4593 u102 102),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1388,(R Z5325 u86 86),Z1388,Z1388⟩,⟨(R Z2370 u48 48),(R Z6707 u52 52),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3220,Z7198,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3463,Z7461,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4902,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5623 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z6848,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z284,Z3701,Z7671,Z284⟩,⟨Z1020,(R Z5064 u102 102),Z1020,Z1020⟩,⟨Z2015,Z5998,Z2015,Z2015⟩,⟨(R Z2907 u88 88),(R Z6953 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z459,Z3881,(R Z7852 u52 52),Z459⟩,⟨Z1205,Z5221,Z1205,Z1205⟩,⟨Z2189,(R Z6338 u52 52),Z2189,Z2189⟩,⟨(R u108 Z3100 108),(R Z7084 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4749,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1426,(R (R Z5366 u32 32) u86 86),Z1426,Z1426⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6733,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u63 Z3244 63),Z7234,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z141,Z3519,(R Z7506 u88 88),Z141⟩,⟨(R u90 Z905 90),Z4936,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1809,(R Z5727 u32 32),Z1809,Z1809⟩,⟨Z2773,Z6873,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z331 79),Z3741,(R Z7727 u52 52),(R u79 Z331 79)⟩,⟨Z1077,(R Z5085 u86 86),Z1077,Z1077⟩,⟨Z2046,Z6085,Z2046,Z2046⟩,⟨(R u113 Z2956 113),Z6984,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z517 15),Z4130,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1316 90),(R Z5266 u32 32),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z6438 u52 52),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u127 Z3151 127),Z7120,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z697,Z4779,Z697,Z697⟩,⟨Z1447,(R Z5394 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2529 113),Z6752,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z7270,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3581,(R (R Z7543 u52 52) u88 88),(R Z189 u100 100)⟩,⟨Z960,Z4965,Z960,Z960⟩,⟨Z1896,(R Z5752 u32 32),Z1896,Z1896⟩,⟨(R u63 Z2811 63),(R Z6898 u52 52),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z374,Z3816,Z7797,Z374⟩,⟨Z1093,(R Z5147 u32 32),Z1093,Z1093⟩,⟨Z2107,Z6155,Z2107,Z2107⟩,⟨Z3002,Z7021,Z3002,Z3002⟩⟩,⟨⟨Z567,(R Z4334 u102 102),Z567,Z567⟩,⟨(R u90 Z1340 90),Z5298,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2343 u111 111),Z6639,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3196,(R Z7160 u52 52),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z728 15),(R Z4802 u32 32),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1500,(R Z5432 u32 32),Z1500,Z1500⟩,⟨(R u113 Z2572 113),Z6780,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3327,Z7292,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R Z7318 u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z739 15),Z4812,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1521 u26 26) u32 32),Z5451,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R u113 (R u98 Z2577 98) 113),Z6791,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩⟩,⟨⟨Z194,Z3598,(R (R Z7549 u52 52) u88 88),Z194⟩,⟨Z967,(R Z4993 u102 102),Z967,Z967⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z5796 u102 102),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2834 127),(R Z6903 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z379,Z3828,Z7806,Z379⟩,⟨Z1130,(R Z5162 u102 102),Z1130,Z1130⟩,⟨Z2113,Z6167,Z2113,Z2113⟩,⟨(R u90 Z3009 90),(R Z7031 u52 52),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z589 u44 44),Z4366,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1364,Z5310,Z1364,Z1364⟩,⟨Z2353,(R Z6662 u52 52),Z2353,Z2353⟩,⟨Z3201,(R Z7171 u52 52),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3436,(R Z7404 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z785 79),(R Z4873 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5493,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2686,Z6823,Z2686,Z2686⟩⟩,⟨⟨Z261,Z3677,Z7639,Z261⟩,⟨Z1000,Z5029,Z1000,Z1000⟩,⟨Z1978,Z5854,Z1978,Z1978⟩,⟨Z2883,Z6935,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R Z7831 u52 52),(R u1 Z415 1)⟩,⟨Z1185,(R Z5205 u86 86),Z1185,Z1185⟩,⟨(R u108 Z2163 108),Z6246,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3062 127),Z7051,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4610 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1394,(R Z5345 u86 86),Z1394,Z1394⟩,⟨Z2380,(R Z6717 u88 88),Z2380,Z2380⟩,⟨Z3225,(R Z7207 u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3489,(R Z7483 u52 52),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4912 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R Z5660 u32 32),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨(R u113 Z2733 113),Z6857,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3716,Z7683,(R (R Z298 u86 86) u102 102)⟩,⟨Z1031,Z5070,Z1031,Z1031⟩,⟨(R Z2028 u111 111),Z6030,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2912,Z6969,Z2912,Z2912⟩⟩,⟨⟨(R u90 Z488 90),Z3886,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1259 u26 26),(R Z5247 u32 32),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2218 108),(R Z6358 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3109 108),(R (R Z7092 u52 52) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z676,(R Z4757 u32 32),Z676,Z676⟩,⟨(R u90 Z1431 90),(R (R Z5372 u32 32) u86 86),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6739,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u127 Z3252 127),Z7240,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3538,(R Z7518 u88 88),(R u36 Z159 36)⟩,⟨Z926,(R Z4944 u86 86),Z926,Z926⟩,⟨(R Z1817 u97 97),(R Z5735 u32 32),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2779,(R Z6882 u52 52),Z2779,Z2779⟩⟩,⟨⟨(R u79 Z343 79),Z3749,Z7769,(R u79 Z343 79)⟩,⟨Z1082,(R Z5093 u102 102),Z1082,Z1082⟩,⟨Z2066,Z6095,Z2066,Z2066⟩,⟨Z2977,Z6991,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z539 79),Z4222,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1325 90),(R Z5282 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2300,Z6586,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z7138,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z711,(R Z4786 u86 86),Z711,Z711⟩,⟨Z1479,(R Z5401 u86 86),Z1479,Z1479⟩,⟨(R u113 Z2536 113),Z6760,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),Z7276,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3394,Z7351,(R u65 Z22 65)⟩,⟨(R u79 Z744 79),(R (R Z4850 u32 32) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u90 Z1532 90),(R Z5458 u32 32),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2623 113),(R Z6795 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3652,(R (R Z7554 u52 52) u88 88),(R u65 Z221 65)⟩,⟨Z972,(R Z5005 u32 32),Z972,Z972⟩,⟨Z1927,(R Z5802 u102 102),Z1927,Z1927⟩,⟨(R u127 Z2846 127),Z6910,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z390,Z3832,Z7814,Z390⟩,⟨Z1153,Z5175,Z1153,Z1153⟩,⟨Z2121,Z6186,Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R Z7035 u52 52),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z599,(R (R Z4517 u32 32) u102 102),Z599,Z599⟩,⟨Z1371,(R Z5315 u86 86),Z1371,Z1371⟩,⟨Z2357,(R Z6690 u52 52),Z2357,Z2357⟩,⟨Z3211,(R Z7185 u52 52),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,(R Z7409 u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z789 79),Z4880,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1645,(R Z5587 u32 32),Z1645,Z1645⟩,⟨Z2695,Z6828,Z2695,Z2695⟩⟩,⟨⟨Z268,Z3683,Z7661,Z268⟩,⟨Z1010,Z5040,Z1010,Z1010⟩,⟨Z2003,Z5959,Z2003,Z2003⟩,⟨Z2888,Z6944,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z437 65),Z3874,Z7839,(R u65 Z437 65)⟩,⟨Z1192,(R Z5211 u32 32),Z1192,Z1192⟩,⟨(R u108 (R u98 Z2173 98) 108),(R Z6282 u52 52),(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,⟨Z3075,Z7067,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z634 15),Z4736,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1414,(R Z5351 u86 86),Z1414,Z1414⟩,⟨(R u112 Z2387 112),Z6725,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3229,(R (R Z7212 u52 52) u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,Z7488,(R u65 Z117 65)⟩,⟨Z877,Z4924,Z877,Z877⟩,⟨(R u36 Z1770 36),(R (R Z5718 u32 32) u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2744 113),Z6862,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3722,Z7687,(R u15 Z305 15)⟩,⟨Z1063,(R Z5075 u86 86),Z1063,Z1063⟩,⟨Z2033,Z6038,Z2033,Z2033⟩,⟨(R u113 Z2940 113),Z6975,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3990,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1265 90),Z5257,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2225 108),(R (R Z6390 u52 52) u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3115,Z7109,Z3115,Z3115⟩⟩,⟨⟨Z690,(R Z4768 u86 86),Z690,Z690⟩,⟨(R u90 Z1435 90),(R (R Z5385 u86 86) u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2514 49),Z6744,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R Z7245 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z173,Z3547,(R Z7532 u88 88),Z173⟩,⟨Z940,(R Z4949 u86 86),Z940,Z940⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R Z5740 u32 32),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52)⟩,⟨(R Z2801 u86 86),(R Z6887 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z353,Z3769,(R Z7784 u52 52),Z353⟩,⟨Z1086,(R Z5129 u102 102),Z1086,Z1086⟩,⟨Z2084,Z6106,Z2084,Z2084⟩,⟨(R Z2990 u26 26),(R Z7013 u52 52),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4270 u32 32) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1331 90),Z5289,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2326,Z6607,Z2326,Z2326⟩,⟨Z3175,Z7150,Z3175,Z3175⟩⟩,⟨⟨Z719,(R Z4791 u86 86),Z719,Z719⟩,⟨Z1491,(R Z5406 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2546 49),Z6764,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),Z7281,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3412,(R Z7380 u52 52),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),(R Z4854 u32 32),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u90 Z1539 90),(R Z5463 u32 32),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2634 113),(R Z6800 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3660,(R Z7562 u88 88),(R u65 Z232 65)⟩,⟨Z978,(R Z5010 u32 32),Z978,Z978⟩,⟨Z1934,(R Z5815 u102 102),Z1934,Z1934⟩,⟨(R u127 Z2852 127),Z6915,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3849,Z7819,(R Z400 u88 88)⟩,⟨Z1171,(R Z5195 u86 86),Z1171,Z1171⟩,⟨(R Z2134 u97 97),Z6218,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u63 Z3037 63),(R Z7039 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4546 u32 32),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1381,(R Z5320 u86 86),Z1381,Z1381⟩,⟨Z2367,(R Z6702 u52 52),Z2367,Z2367⟩,⟨Z3217,Z7191,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3458,Z7433,(R u65 Z67 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4891,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1656 u88 88),(R Z5606 u32 32),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2699 u100 100),(R Z6836 u52 52),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z272,Z3690,Z7666,Z272⟩,⟨(R Z1017 u88 88),(R Z5057 u86 86),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2009,Z5966,Z2009,Z2009⟩,⟨Z2899,(R Z6948 u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R Z7849 u52 52),(R u65 Z450 65)⟩,⟨Z1201,Z5216,Z1201,Z1201⟩,⟨(R u98 Z2179 98),Z6318,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R Z3096 u44 44) u52 52),Z7080,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z648 79),Z4743,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1423 90),(R Z5362 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6730,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),Z7227,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3510,(R Z7500 u88 88),(R u65 Z128 65)⟩,⟨(R Z888 u26 26),Z4932,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1774 36),(R (R Z5723 u32 32) u102 102),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2767,Z6870,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z317 15),Z3737,Z7716,(R u15 Z317 15)⟩,⟨(R Z1072 u86 86),(R Z5080 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2040,Z6075,Z2040,Z2040⟩,⟨(R u113 Z2952 113),Z6980,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4078 u32 32),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1280,(R Z5262 u32 32),Z1280,Z1280⟩,⟨(R u108 Z2272 108),(R Z6399 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3127 63),(R Z7115 u52 52),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,(R Z4773 u32 32),Z694,Z694⟩,⟨Z1439,(R Z5390 u86 86),Z1439,Z1439⟩,⟨(R u113 Z2525 113),Z6749,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,Z7266,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z181,Z3575,(R Z7537 u88 88),Z181⟩,⟨Z950,(R Z4957 u102 102),Z950,Z950⟩,⟨Z1892,(R Z5746 u32 32),Z1892,Z1892⟩,⟨(R (R Z2805 u86 86) u102 102),Z6894,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z366,Z3810,(R Z7794 u52 52),Z366⟩,⟨Z1090,(R Z5142 u32 32),Z1090,Z1090⟩,⟨Z2096,Z6138,Z2096,Z2096⟩,⟨Z2997,Z7018,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z557 79),Z4318,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1336 90),Z5295,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2340,Z6627,Z2340,Z2340⟩,⟨Z3190,(R Z7155 u52 52),Z3190,Z3190⟩⟩,⟨⟨Z723,(R Z4796 u86 86),Z723,Z723⟩,⟨Z1496,(R Z5415 u86 86),Z1496,Z1496⟩,⟨(R u113 Z2569 113),Z6777,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3321,Z7289,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3420,(R Z7395 u52 52),Z35⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4868 u102 102),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5481,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2678,(R Z6805 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3670,(R Z7566 u88 88),(R u65 Z239 65)⟩,⟨Z987,(R Z5023 u102 102),Z987,Z987⟩,⟨Z1944,Z5827,Z1944,Z1944⟩,⟨Z2875,Z6930,Z2875,Z2875⟩⟩,⟨⟨(R Z404 u88 88),Z3860,(R Z7827 u52 52),(R Z404 u88 88)⟩,⟨(R Z1179 u88 88),(R Z5200 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2143,Z6231,Z2143,Z2143⟩,⟨(R u127 Z3051 127),Z7046,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4594 u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1389,(R Z5326 u86 86),Z1389,Z1389⟩,⟨(R Z2374 u48 48),Z6711,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3221,(R Z7199 u52 52),Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z88,Z3464,(R Z7465 u52 52),Z88⟩,⟨(R u49 (R u1 Z830 1) 49),Z4904,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5635,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),Z6852,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3703,Z7674,(R Z294 u86 86)⟩,⟨(R Z1021 u88 88),Z5065,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2016,Z6013,Z2016,Z2016⟩,⟨(R Z2908 u88 88),(R Z6955 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z472,Z3882,Z472,Z472⟩,⟨(R Z1208 u32 32),(R Z5236 u32 32),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2211 u44 44),(R Z6339 u52 52),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3105 108),(R Z7087 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4750,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1427,(R (R Z5367 u32 32) u86 86),Z1427,Z1427⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z6734 u88 88),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨(R u63 Z3247 63),(R Z7235 u52 52),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z146,Z3521,(R Z7508 u88 88),Z146⟩,⟨(R Z913 u86 86),(R Z4937 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z5729 u32 32),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2775,(R Z6878 u52 52),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z334 79),Z3742,Z7728,(R u79 Z334 79)⟩,⟨Z1078,(R Z5086 u86 86),Z1078,Z1078⟩,⟨(R u36 Z2049 36),Z6086,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2958 113),Z6985,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4154 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1317 90),(R Z5267 u32 32),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6507,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R u127 Z3152 127),Z7121,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z702,Z4781,Z702,Z702⟩,⟨Z1464,(R Z5395 u86 86),Z1464,Z1464⟩,⟨(R u113 Z2530 113),Z6753,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z7271,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3589,(R Z7544 u88 88),(R Z190 u100 100)⟩,⟨Z961,(R Z4980 u32 32),Z961,Z961⟩,⟨Z1897,(R Z5789 u102 102),Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6899,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z375,Z3817,(R Z7800 u52 52),Z375⟩,⟨Z1094,(R Z5157 u102 102),Z1094,Z1094⟩,⟨Z2108,(R Z6158 u52 52),Z2108,Z2108⟩,⟨(R u90 Z3004 90),Z7023,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z579,Z4342,Z579,Z579⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨(R Z2344 u111 111),(R Z6643 u52 52),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3197,(R Z7167 u52 52),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z730 15),(R Z4804 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1508,Z5436,Z1508,Z1508⟩,⟨(R u113 (R u98 Z2573 98) 113),Z6781,(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3342,Z7296,Z3342,Z3342⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35970 ok35970)
