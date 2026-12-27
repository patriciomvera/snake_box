import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s15413 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 76974940848136) (lf 57349) (lf 57349)) (lf 15906152589) (lf 12987084341976450695200) (lf 3309929)) (node (node (lf 10403029131) (lf 7453367392674450538516) (lf 10403029131) (lf 10403029131)) (lf 2072765) (lf 16846250187) (lf 7895963147455695224848)) (node (node (lf 954848892909928580) (lf 846770195413827626) (lf 954848892909928580) (lf 954848892909928580)) (lf 5167996997) (lf 16712130803) (lf 981870486714155036)) (node (node (lf 1368227) (lf 14764802140) (lf 1368227) (lf 1368227)) (lf 64327672045589) (lf 17249018081) (lf 123158724870216))) (node (node (node (lf 872488965) (lf 108860778528776) (lf 872488965) (lf 872488965)) (lf 26941189333009) (lf 1990891) (lf 3359103)) (node (node (lf 10537246859) (lf 8707610890496253411364) (lf 10537246859) (lf 10537246859)) (lf 1630403) (lf 16175194347) (lf 136349106503696)) (node (node (lf 10537361555) (lf 1062950674377408560) (lf 10537361555) (lf 10537361555)) (lf 113813078204559) (lf 136905708437688) (lf 11274911784)) (node (lf 6715398561535624495238) (lf 1108007568553951430) (lf 3440927) (lf 123159932829786))) (node (node (node (lf 11074183301) (lf 93467883945996) (lf 11074183301) (lf 11074183301)) (lf 1089973376418857106) (lf 15906676933) (lf 11678277678)) (node (node (lf 7600842263877932630150) (lf 108862657576996) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 118211393167559) (lf 17181843694) (lf 783718697226534936)) (node (node (lf 103914386186381) (lf 15838576688) (lf 103914386186381) (lf 103914386186381)) (lf 6510190665) (lf 114852675792889672658288700) (lf 927833887450169384)) (node (lf 26940786647049) (lf 9224371956933029609626) (lf 3522875) (lf 9298086864632337252424))) (node (node (node (lf 92918464454791) (lf 120955675049996) (lf 92918464454791) (lf 92918464454791)) (lf 12416639145) (lf 66528037642281) (lf 1080987066810892384)) (node (node (lf 10134659219) (lf 8707691956389057855526) (lf 10134659219) (lf 10134659219)) (lf 57729259970569) (lf 136905641320661) (lf 1008919572671741976)) (node (node (lf 2214830105) (lf 891820485338775620) (lf 2214830105) (lf 2214830105)) (lf 118211795902611) (lf 2105583) (lf 11677564974)) (node (lf 1400875) (lf 68725718491165) (lf 3162451) (lf 8855446074954330406990)))) (node (node (node (node (lf 155659) (lf 6789140484234552836104) (lf 155659) (lf 155659)) (lf 129753781928076) (lf 140752589668512) (lf 3342701)) (node (node (lf 13624270987) (lf 115458653700116) (lf 13624270987) (lf 13624270987)) (lf 516143) (lf 68727060930637) (lf 9297915697060171284496)) (node (node (lf 12282159251) (lf 909820590197129258) (lf 12282159251) (lf 12282159251)) (lf 42336231399437) (lf 16577880279) (lf 8855401011470265925660)) (node (node (lf 1315073083908046852) (lf 134156257230956) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 121510330671253) (lf 2105569) (lf 14227767372))) (node (node (node (lf 2483134469) (lf 6051198665889813790732) (lf 2483134469) (lf 2483134469)) (lf 1369155862660497448) (lf 1990819) (lf 927831143100301328)) (node (node (lf 702640716170477700) (lf 882795691481890852) (lf 702640716170477700) (lf 702640716170477700)) (lf 97926681079912863791333380) (lf 16040943823) (lf 8265042144118633463824)) (node (node (lf 14698111123) (lf 909834881834975280) (lf 14698111123) (lf 14698111123)) (lf 1071978770998050958) (lf 8389615675) (lf 123156577386536)) (node (lf 8486322024707295297670) (lf 1794139) (lf 3227941) (lf 138553498501216))) (node (node (node (lf 4765048839) (lf 882782497342357516) (lf 4765048839) (lf 4765048839)) (lf 101717107957927) (lf 15369543845) (lf 15033720928)) (node (node (lf 2214731789) (lf 120957285662756) (lf 2214731789) (lf 2214731789)) (lf 8486466157489772093634) (lf 7718199347) (lf 1080956277062172696)) (node (node (lf 221207) (lf 12348883000) (lf 221207) (lf 221207)) (lf 6510190609) (lf 139105067180253) (lf 8265069178910537269288)) (node (lf 57727112224777) (lf 68725987057755) (lf 3195205) (lf 9298167929425630068808))) (node (node (node (lf 110510650499205) (lf 1062926485121990668) (lf 110510650499205) (lf 110510650499205)) (lf 94905178124558541550665754) (lf 108807751456828358694338600) (lf 1080943082922508304)) (node (node (lf 12013723795) (lf 107763280150566) (lf 12013723795) (lf 12013723795)) (lf 110514207752328) (lf 136905641205973) (lf 92369446043676)) (node (node (lf 6509830169) (lf 120959433146436) (lf 6509830169) (lf 6509830169)) (lf 133605361377491) (lf 2023663) (lf 900815588086579246)) (node (lf 15772016811) (lf 1135030266232520860) (lf 3539287) (lf 8855446079352376918102)))) (node (node (node (node (lf 1335429) (lf 747672311913824264) (lf 1335429) (lf 1335429)) (lf 26941189349415) (lf 106994141370981130044981282) (lf 3449251)) (node (node (lf 7453250302387237781643) (lf 134150351650836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 17181409464) (lf 16175177963) (lf 102264245534736)) (node (node (lf 14429905047) (lf 11409358890) (lf 14429905047) (lf 14429905047)) (lf 5167947789) (lf 16577650871) (lf 783718699239850024)) (node (lf 15369314469) (lf 1098995421161226388) (lf 3326221) (lf 16643981388))) (node (node (node (lf 4630814725) (lf 738667307924226060) (lf 4630814725) (lf 4630814725)) (lf 11289920813158002606098) (lf 7047258181) (lf 783718705078321192)) (node (node (lf 9731956871) (lf 97867541135396) (lf 9731956871) (lf 9731956871)) (lf 117111478853765) (lf 16040714415) (lf 1080943082922934288)) (node (node (lf 8043618171440365453450) (lf 1062957271447273520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 7583948877) (lf 16980598971) (lf 8264961092519480180776)) (node (lf 22542605918217) (lf 121510733439131) (lf 3162411) (lf 9150666024534118629430))) (node (node (node (lf 13355786375) (lf 76972793659404) (lf 13355786375) (lf 13355786375)) (lf 1107986675685277862) (lf 6912794663) (lf 1008916278633300040)) (node (node (lf 79724190736521) (lf 1062939679261524004) (lf 79724190736521) (lf 79724190736521)) (lf 8486466157489704943750) (lf 16443662515) (lf 15033171992)) (node (node (lf 1319055) (lf 882808888037507132) (lf 1319055) (lf 1319055)) (lf 7583899665) (lf 141304224653501) (lf 8855401018067335692328)) (node (lf 57728185999369) (lf 53332555767885) (lf 3162439) (lf 1135020364117164108))) (node (node (node (lf 900812293645844612) (lf 91269397528596) (lf 900812293645844612) (lf 900812293645844612)) (lf 1126003273486450842) (lf 7315742763) (lf 7600761199080276983824)) (node (node (lf 14161436819) (lf 120957419880486) (lf 14161436819) (lf 14161436819)) (lf 99740291179273090748661770) (lf 1117027414004498644) (lf 95667980976156)) (node (node (lf 1319057) (lf 1062957271447568452) (lf 1319057) (lf 1319057)) (lf 8929188018558074372242) (lf 8658067553) (lf 131953610063926)) (node (lf 12684976293) (lf 778331) (lf 3408225) (lf 9150666047623862812768)))) (node (node (node (node (lf 1335435) (lf 828737105206640648) (lf 1335435) (lf 1335435)) (lf 130853629149350) (lf 1876131) (lf 3375485)) (node (node (lf 9887797112474236461066) (lf 6789149506826970382372) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 581699) (lf 16980484325) (lf 116557896908816)) (node (node (lf 10330428900450345598984) (lf 11945787440) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 59929625468941) (lf 13872528070710259417144) (lf 8855220874082240544808)) (node (lf 100617059377319) (lf 12618104422856248573974) (lf 3522841) (lf 136353267253326))) (node (node (node (lf 13221568645) (lf 7231871351402665394188) (lf 13221568645) (lf 13221568645)) (lf 133602945163411) (lf 7315693605) (lf 927833893154439208)) (node (node (lf 13892706443) (lf 7453367401470543560740) (lf 13892706443) (lf 13892706443)) (lf 1026937276495052932) (lf 62129722695729) (lf 8855401004873196158992)) (node (node (lf 51131384569869) (lf 990902974870536240) (lf 51131384569869) (lf 51131384569869)) (lf 5302198289) (lf 16846119099) (lf 7600959370658021179432)) (node (lf 57727649128487) (lf 120410684874907) (lf 3309875) (lf 1117002666804346952))) (node (node (node (lf 13355901063) (lf 7453367388276404027404) (lf 13355901063) (lf 13355901063)) (lf 1515577) (lf 16577781927) (lf 123158389325900)) (node (node (lf 87970662170760) (lf 11140464678) (lf 87970662170760) (lf 87970662170760)) (lf 7047028807) (lf 9224480056519836713138) (lf 1008916274136809496)) (node (node (lf 1237135) (lf 12617318460) (lf 1237135) (lf 1237135)) (lf 102158438002440724053245970) (lf 1056891) (lf 9150666016837537234984)) (node (lf 101166412513444) (lf 53332555702301) (lf 3195211) (lf 1135026961187029068))) (node (node (node (lf 2885787659) (lf 846758097833033748) (lf 2885787659) (lf 2885787659)) (lf 68723570860061) (lf 15906726091) (lf 6862945479326081286160)) (node (node (lf 46731190542357) (lf 1062940778773151782) (lf 46731190542357) (lf 46731190542357)) (lf 981897982089117834) (lf 8121147479) (lf 116558702215196)) (node (node (lf 319523) (lf 14093713490) (lf 319523) (lf 319523)) (lf 64327135158341) (lf 17249050865) (lf 131953878499386)) (node (lf 15906349227) (lf 1827035) (lf 3162467) (lf 14967079004))))) (node (node (node (node (node (lf 90117) (lf 6051198663690790535176) (lf 90117) (lf 90117)) (lf 15906349197) (lf 140752589668572) (lf 3342697)) (node (node (lf 11476770955) (lf 107762072190996) (lf 11476770955) (lf 11476770955)) (lf 16980091037) (lf 15772246187) (lf 8264898028930557345808)) (node (node (lf 116558702747780) (lf 7453367404769078444074) (lf 116558702747780) (lf 116558702747780)) (lf 6241755211) (lf 16712130791) (lf 1080949679992700956)) (node (node (lf 1400995) (lf 134155183489116) (lf 1400995) (lf 1400995)) (lf 64327135043605) (lf 2105593) (lf 131954818023496))) (node (node (node (lf 1409359877) (lf 891787499989942280) (lf 1409359877) (lf 1409359877)) (lf 62125695688745) (lf 1925315) (lf 3383707)) (node (node (lf 86321394720901) (lf 7231889378995314442276) (lf 86321394720901) (lf 86321394720901)) (lf 1663171) (lf 16175194343) (lf 138548129792016)) (node (node (lf 10537361547) (lf 12616958000) (lf 10537361547) (lf 10537361547)) (lf 131405532684431) (lf 140754200477880) (lf 113260972589096)) (node (lf 8486322024707362447522) (lf 1108007568553951382) (lf 3490079) (lf 131956025983066))) (node (node (node (lf 13221666949) (lf 765688909446594572) (lf 13221666949) (lf 13221666949)) (lf 1499191) (lf 15906676901) (lf 1080959579020197934)) (node (node (lf 1187857) (lf 111061680865316) (lf 1187857) (lf 1187857)) (lf 127007486189767) (lf 17181843692) (lf 11274616856)) (node (node (lf 103914654638221) (lf 16375513136) (lf 103914654638221) (lf 103914654638221)) (lf 7583932489) (lf 114852675792889672121417788) (lf 1008898681950797864)) (node (lf 57727649128485) (lf 9224371956382669815962) (lf 3350935) (lf 9298113886230101524552))) (node (node (node (lf 110510650499207) (lf 9396092940) (lf 110510650499207) (lf 110510650499207)) (lf 16711622839) (lf 62129453998121) (lf 756683904919994384)) (node (node (lf 10403094675) (lf 103365233573926) (lf 10403094675) (lf 10403094675)) (lf 7047028745) (lf 139104664576213) (lf 1080977167783411736)) (node (node (lf 2214830097) (lf 111063828348996) (lf 2214830097) (lf 2214830097)) (lf 133605361361107) (lf 2105567) (lf 123156980039726)) (node (lf 10994736874783047434250) (lf 139103322218715) (lf 3359063) (lf 9150593980134220103758)))) (node (node (node (node (lf 1106053) (lf 90169080578056) (lf 1106053) (lf 1106053)) (lf 129754989936780) (lf 876645) (lf 3252619)) (node (node (lf 11476885643) (lf 120956211920916) (lf 11476885643) (lf 11476885643)) (lf 12685090977) (lf 13429734148749317144652) (lf 95667175669776)) (node (node (lf 14429642899) (lf 115460130095146) (lf 14429642899) (lf 14429642899)) (lf 59928551710733) (lf 16577880247) (lf 9298140883638609985564)) (node (node (lf 1315106069458231330) (lf 1062970465587101788) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 1098999269653364932) (lf 3219847) (lf 14630469708))) (node (node (node (lf 4630618117) (lf 666609713886167052) (lf 4630618117) (lf 4630618117)) (lf 11216124826914795094032) (lf 8929278100447367282850) (lf 1008895936393117712)) (node (node (lf 3154255887) (lf 11006246948) (lf 3154255887) (lf 3154255887)) (lf 97926681115941660810297348) (lf 16040943791) (lf 8855337954478412857360)) (node (node (lf 12550627467) (lf 13153894448) (lf 12550627467) (lf 12550627467)) (lf 1071978770998018190) (lf 8255135803) (lf 131952670539816)) (node (lf 1384489) (lf 104575551798932480008470554) (lf 3309861) (lf 136355548954736))) (node (node (node (lf 9597689991) (lf 909804095509233676) (lf 9597689991) (lf 9597689991)) (lf 101717107859607) (lf 1099008066820014244) (lf 16107044899)) (node (node (lf 3288473613) (lf 11006705700) (lf 3288473613) (lf 3288473613)) (lf 7896134315035445444742) (lf 16577896691) (lf 11677319192)) (node (node (lf 86441664369572614215221262) (lf 129754720993336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 7583932433) (lf 139105067180221) (lf 8855364989270316662824)) (node (lf 31339370061833) (lf 53332555816989) (lf 3227973) (lf 1008919572671742028))) (node (node (node (lf 110512261111941) (lf 1098955282677825548) (lf 110512261111941) (lf 110512261111941)) (lf 94905178124558541550600218) (lf 108807751488355205353373736) (lf 6198808649475800924176)) (node (node (lf 14161207443) (lf 882796793409601574) (lf 14161207443) (lf 14161207443)) (lf 13490503816) (lf 139104664461525) (lf 7379454319987958022172)) (node (node (lf 10805813393) (lf 13154189380) (lf 10805813393) (lf 10805813393)) (lf 120410953375891) (lf 1958111) (lf 1080959575597350958)) (node (lf 12550758539) (lf 1135028616763703452) (lf 3391835) (lf 9298167937122211463254)))) (node (node (node (node (lf 1138823) (lf 828737101985349640) (lf 1138823) (lf 1138823)) (lf 96218744414351) (lf 1892581) (lf 3506553)) (node (node (lf 1155085) (lf 1062930883168501780) (lf 1155085) (lf 1155085)) (lf 17181409440) (lf 16980484331) (lf 109960827043856)) (node (node (lf 963870385950048390) (lf 134151828045866) (lf 963870385950048390) (lf 963870385950048390)) (lf 6241755149) (lf 2039929) (lf 7822203205952626606120)) (node (lf 1026913085091496068) (lf 1098999269653250196) (lf 3375385) (lf 16912449612))) (node (node (node (lf 9463472261) (lf 7231862344203410636812) (lf 9463472261) (lf 9463472261)) (lf 11289920815357025861650) (lf 7047258149) (lf 11275624488)) (node (node (lf 11745239183) (lf 101166076067876) (lf 11745239183) (lf 11745239183)) (lf 1026937276696404162) (lf 8855513644349823500462) (lf 1116971880478769168)) (node (node (lf 33537050976269) (lf 13288128560) (lf 33537050976269) (lf 33537050976269)) (lf 5302231057) (lf 16846315739) (lf 8855256902879259574312)) (node (lf 57727112241189) (lf 138003542139083) (lf 3211569) (lf 927851479636213832))) (node (node (node (lf 11208351879) (lf 1062926485121531916) (lf 11208351879) (lf 11208351879)) (lf 1107986675685277846) (lf 16040911047) (lf 1008916280780783688)) (node (node (lf 88520417976457) (lf 93469628776486) (lf 88520417976457) (lf 88520417976457)) (lf 1646665) (lf 16577880243) (lf 16107044888)) (node (node (lf 1826977) (lf 909830485801779260) (lf 1826977) (lf 1826977)) (lf 7584096273) (lf 139104664527069) (lf 8855446054063609479208)) (node (lf 92919941079177) (lf 68725987057749) (lf 3211591) (lf 1080980466318344268))) (node (node (node (lf 900812294115631238) (lf 7231889370199221420052) (lf 900812294115631238) (lf 900812294115631238)) (lf 1126003273486385306) (lf 7181262891) (lf 8264843985735028801552)) (node (node (lf 7748434236364146507923) (lf 11140923430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 129207314800843) (lf 1135041812513980628) (lf 109961632350236)) (node (node (lf 15100813457) (lf 13288407110) (lf 15100813457) (lf 15100813457)) (lf 8929206034056095482002) (lf 8658034801) (lf 109963645616186)) (node (lf 11476967565) (lf 778327) (lf 3440993) (lf 9298240000213807661152)))) (node (node (node (node (lf 1335443) (lf 7305793433487435923464) (lf 1335443) (lf 1335443)) (lf 130853629149326) (lf 1925351) (lf 3391869)) (node (node (lf 9887797112474236461060) (lf 7231871364596804927524) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 614467) (lf 1135039063399416036) (lf 117657408552976)) (node (node (lf 1269787) (lf 882806686598234160) (lf 1269787) (lf 1269787)) (lf 1695823) (lf 136905775554745) (lf 100066832859176)) (node (lf 127005338443943) (lf 135804116164807) (lf 3375389) (lf 123159530176596))) (node (node (node (lf 10000375941) (lf 91268860657676) (lf 10000375941) (lf 10000375941)) (lf 133603213598867) (lf 7852564517) (lf 1008898686447255592)) (node (node (lf 11745222791) (lf 107763145932836) (lf 11745222791) (lf 11745222791)) (lf 1630279) (lf 7584194609) (lf 8855446040869469945872)) (node (node (lf 85837127663781805736280084) (lf 1062960569982206000) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7584096335) (lf 9298289549712696230074) (lf 7822320299542938452008)) (node (lf 57728185999399) (lf 138003407855771) (lf 3359031) (lf 1135017065582264392))) (node (node (node (lf 13356032135) (lf 107761535320076) (lf 13356032135) (lf 13356032135)) (lf 66524279136297) (lf 15503777959) (lf 1008919577168183374)) (node (node (lf 87970662154376) (lf 91266444820518) (lf 87970662154376) (lf 87970662154376)) (lf 4899528713) (lf 2007157) (lf 1080973869248479256)) (node (node (lf 1826959) (lf 134153036005436) (lf 1826959) (lf 1826959)) (lf 102158438020455122562727954) (lf 115457138689183988937637950) (lf 9298239969427482083368)) (node (lf 92919873962120) (lf 68725987057693) (lf 3211601) (lf 1080987063388209228))) (node (node (node (lf 5033271307) (lf 9932505108) (lf 5033271307) (lf 5033271307)) (lf 1548475) (lf 15906726059) (lf 756683907336044560)) (node (node (lf 85771907383428) (lf 1098969576328986662) (lf 85771907383428) (lf 85771907383428)) (lf 1053955576127045770) (lf 8121147447) (lf 123155772080156)) (node (node (lf 352291) (lf 129756465823826) (lf 352291) (lf 352291)) (lf 46734814781461) (lf 17249050849) (lf 13422395464)) (node (lf 15906201741) (lf 1827031) (lf 3178857) (lf 15839518828))))) (node (node (node (node (node (lf 286725) (lf 6125057697579801018376) (lf 286725) (lf 286725)) (lf 103365502861452) (lf 123709958095008) (lf 3178861)) (node (node (lf 13624254603) (lf 882786897804951572) (lf 13624254603) (lf 13624254603)) (lf 516155) (lf 9224444023324234301610) (lf 8855193839290336739344)) (node (node (lf 3691192343) (lf 107763548586026) (lf 3691192343) (lf 3691192343)) (lf 7315497035) (lf 16712130775) (lf 1134992876326453276)) (node (node (lf 1466531) (lf 15838576744) (lf 1466531) (lf 1466531)) (lf 117112149942421) (lf 17248952545) (lf 138551887888456))) (node (node (node (lf 2483101701) (lf 120955406614536) (lf 2483101701) (lf 2483101701)) (lf 62125695688721) (lf 1925283) (lf 3506559)) (node (node (lf 9731940485) (lf 93469494558756) (lf 9731940485) (lf 9731940485)) (lf 1728707) (lf 16175194319) (lf 900799095412162576)) (node (node (lf 12550643867) (lf 990895278289027120) (lf 12550643867) (lf 12550643867)) (lf 1071978770998051014) (lf 140754200461496) (lf 116559507521576)) (node (lf 8486285992611741450374) (lf 1108007568553853078) (lf 3178789) (lf 131956428636256))) (node (node (node (lf 13221798021) (lf 828739301008605196) (lf 13221798021) (lf 13221798021)) (lf 93696104730989123407855638) (lf 16443547845) (lf 13423370312)) (node (node (lf 26939175837705) (lf 8707773020082839044132) (lf 26939175837705) (lf 26939175837705)) (lf 127008023060679) (lf 7852679251) (lf 900812289282998296)) (node (node (lf 103914386137229) (lf 107764488110136) (lf 103914386137229) (lf 103914386137229)) (lf 5167980561) (lf 139105067245805) (lf 1080956277062467624)) (node (lf 31338833158153) (lf 1810525) (lf 3547567) (lf 8265123239698251857992))) (node (node (node (lf 110512261111943) (lf 129751768203276) (lf 110512261111943) (lf 110512261111943)) (lf 16711622825) (lf 66527500509225) (lf 9663873040)) (node (node (lf 12013707411) (lf 846767996390572070) (lf 12013707411) (lf 12013707411)) (lf 110514274869385) (lf 139104933028069) (lf 1080981565829988376)) (node (node (lf 6509830173) (lf 909834883848290372) (lf 6509830173) (lf 6509830173)) (lf 120410819158163) (lf 2056439) (lf 131953073193006)) (node (lf 12550791339) (lf 139103322218709) (lf 3408215) (lf 9298167932724164952142)))) (node (node (node (node (lf 1138821) (lf 738665112659066888) (lf 1138821) (lf 1138821)) (lf 129754989887628) (lf 876647) (lf 3375481)) (node (node (lf 13624369291) (lf 9932963860) (lf 13624369291) (lf 13624369291)) (lf 17248526521) (lf 13429788193594314408012) (lf 783705505100316688)) (node (node (lf 12282159239) (lf 945849387216158762) (lf 12282159239) (lf 12282159239)) (lf 6241755205) (lf 16577781975) (lf 8855446047466539712540)) (node (node (lf 10773348921001831055364) (lf 1099008059235991656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 990909030104334484) (lf 3252619) (lf 15033172044))) (node (node (node (lf 2483200005) (lf 81373255860236) (lf 2483200005) (lf 2483200005)) (lf 1369155862660448272) (lf 1876069) (lf 1080953530431176720)) (node (node (lf 5301985295) (lf 990882084149395492) (lf 5301985295) (lf 5301985295)) (lf 97926681115943859833552900) (lf 16040911055) (lf 927820693310636048)) (node (node (lf 14698111115) (lf 990899676335603760) (lf 14698111115) (lf 14698111115)) (lf 5302231113) (lf 16980599027) (lf 138549740404776)) (node (lf 26940786663461) (lf 104576584825608357357961242) (lf 3326245) (lf 138554572243056))) (node (node (node (lf 10134560903) (lf 9395634188) (lf 10134560903) (lf 10134560903)) (lf 135802102669479) (lf 7047274567) (lf 16107462768)) (node (node (lf 3288473609) (lf 129753378816036) (lf 3288473609) (lf 3288473609)) (lf 8486430125394151096454) (lf 16846332147) (lf 1008901980485435416)) (node (node (lf 1319067) (lf 1062950674377801784) (lf 1319067) (lf 1319067)) (lf 7584096329) (lf 141304224719085) (lf 8265096200508301541416)) (node (lf 57728186064937) (lf 68725718605901) (lf 3293509) (lf 1080977167783411788))) (node (node (node (lf 110512261177481) (lf 90169885884436) (lf 110512261177481) (lf 110512261177481)) (lf 846779546229620890) (lf 1925227) (lf 85771570872336)) (node (node (lf 12013756563) (lf 8707745999584586399782) (lf 12013756563) (lf 12013756563)) (lf 13490487432) (lf 1135043461982863588) (lf 8264898035527627112476)) (node (node (lf 1319069) (lf 129755526299716) (lf 1319069) (lf 1319069)) (lf 133605092909203) (lf 1153058960071049438) (lf 109963377180726)) (node (lf 15772115115) (lf 1135030266232471708) (lf 3318163) (lf 9150666042126304673878)))) (node (node (node (node (lf 1204359) (lf 9127198728) (lf 1204359) (lf 1204359)) (lf 131403384971431) (lf 1925349) (lf 3187075)) (node (node (lf 42333143965709) (lf 1098959680724336660) (lf 42333143965709) (lf 42333143965709)) (lf 17181376672) (lf 16175177957) (lf 9664299024)) (node (node (lf 10330320810210796666888) (lf 1062942977796407338) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 7315496973) (lf 66528306077753) (lf 7895990182247599030312)) (node (lf 1368103) (lf 1761367) (lf 3424537) (lf 123159127523406))) (node (node (node (lf 10000343173) (lf 90169349013516) (lf 10000343173) (lf 10000343173)) (lf 102816619585683) (lf 7852630117) (lf 837761900606865448)) (node (node (lf 13892722831) (lf 828752498369429540) (lf 13892722831) (lf 13892722831)) (lf 954873085387358340) (lf 1974385) (lf 8265069165716397735952)) (node (node (lf 51129237020685) (lf 108858631045168) (lf 51129237020685) (lf 51129237020685)) (lf 6510207049) (lf 16846315707) (lf 8855274917277769089064)) (node (lf 31339370061863) (lf 121510733373595) (lf 3244337) (lf 1008916274136842312))) (node (node (node (lf 13355835527) (lf 101164465455116) (lf 13355835527) (lf 13355835527)) (lf 1107986675685179542) (lf 16040911015) (lf 113260637044812)) (node (node (lf 720655664502898824) (lf 765703203097755686) (lf 720655664502898824) (lf 720655664502898824)) (lf 4899528773) (lf 16846315699) (lf 109956263641112)) (node (node (lf 1269911) (lf 945859282820808764) (lf 1269911) (lf 1269911)) (lf 12396716463577138528272) (lf 139104664527037) (lf 9150593959243499175976)) (node (lf 101716168335497) (lf 53332555767837) (lf 3227975) (lf 1080981565829988428))) (node (node (node (lf 900812294115631236) (lf 93468420816916) (lf 900812294115631236) (lf 900812294115631236)) (lf 1126002723126591642) (lf 16040960235) (lf 8855139796094808195088)) (node (node (lf 1220629) (lf 129753513033766) (lf 1220629) (lf 1220629)) (lf 129206509461643) (lf 1135043461982748884) (lf 10469605404)) (node (node (lf 1843361) (lf 129755928952906) (lf 1843361) (lf 1843361)) (lf 1744981) (lf 8658034785) (lf 113262180548666)) (node (lf 15906201765) (lf 778319) (lf 3514795) (lf 14966423564)))) (node (node (node (node (lf 7158066364012550996100) (lf 107761266884616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 130853629116558) (lf 1990887) (lf 3416479)) (node (node (lf 86321394720907) (lf 91270471270436) (lf 86321394720907) (lf 86321394720907)) (lf 680003) (lf 1957999) (lf 123154966773776)) (node (node (lf 3959660571) (lf 12348489776) (lf 3959660571) (lf 3959660571)) (lf 5302214727) (lf 141303956283577) (lf 102265856147496)) (node (lf 100617059360903) (lf 118211661586583) (lf 3391773) (lf 131955623329876))) (node (node (node (lf 11074117765) (lf 747674510937079820) (lf 11074117765) (lf 11074117765)) (lf 837769598262853778) (lf 6778560549) (lf 1080956280485314600)) (node (node (lf 13892706439) (lf 882795693897973796) (lf 13892706439) (lf 13892706439)) (lf 47834058006599) (lf 7584161841) (lf 9150593946049359642640)) (node (node (lf 85837127663781805736280076) (lf 14764703792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 6510206993) (lf 68727329366077) (lf 8265042157312772997160)) (node (lf 57727112241161) (lf 9224371956933029675210) (lf 3424567) (lf 8265069196502723313736))) (node (node (node (lf 1122313) (lf 882782499758440460) (lf 1122313) (lf 1122313)) (lf 66524279136281) (lf 66527500738633) (lf 1008919579315667022)) (node (node (lf 1204243) (lf 101166210285606) (lf 1204243) (lf 1204243)) (lf 7047028805) (lf 68727597867093) (lf 113254932774936)) (node (node (lf 999887088542466190) (lf 1062952873401057340) (lf 999887088542466190) (lf 999887088542466190)) (lf 120410953392339) (lf 2105595) (lf 100067235512366)) (node (lf 101166412513416) (lf 51132995575837) (lf 3244369) (lf 1117015860944044108))) (node (node (node (lf 5033517067) (lf 990873288056373268) (lf 5033517067) (lf 5033517067)) (lf 139100906021021) (lf 16040943819) (lf 7600815242275805528080)) (node (node (lf 116558702747794) (lf 11408900138) (lf 116558702747794) (lf 116558702747794)) (lf 1053962173196812426) (lf 7986798647) (lf 131951865233436)) (node (node (lf 417827) (lf 134154512400466) (lf 417827) (lf 417827)) (lf 64327135158293) (lf 2105597) (lf 113263120072776)) (node (lf 12684927117) (lf 1827023) (lf 3211625) (lf 5460866824533992112136))))) (node (node (node (node (node (lf 90119) (lf 738665108900970504) (lf 90119) (lf 90119)) (lf 129754989936804) (lf 1153045214564941984) (lf 3244397)) (node (node (lf 11476787339) (lf 8707745989688981749780) (lf 11476787339) (lf 11476787339)) (lf 516151) (lf 1941613) (lf 9150341744470226436112)) (node (node (lf 5838675991) (lf 882798992432857130) (lf 5838675991) (lf 5838675991)) (lf 5167996941) (lf 16712130743) (lf 8855364982673246896156)) (node (node (lf 1351717) (lf 16375513192) (lf 1351717) (lf 1351717)) (lf 134705007206597) (lf 2105585) (lf 13825065036))) (node (node (node (lf 1409392645) (lf 9127657480) (lf 1409392645) (lf 1409392645)) (lf 62125695639569) (lf 1990851) (lf 10939924496)) (node (node (lf 10537279629) (lf 828752495148138532) (lf 10537279629) (lf 10537279629)) (lf 97926681115943860034904130) (lf 16175194287) (lf 7600959357463881646096)) (node (node (lf 12550627475) (lf 891820483057057840) (lf 12550627475) (lf 12550627475)) (lf 999912930287337614) (lf 8389615731) (lf 117659019165736)) (node (lf 8486322021408760414342) (lf 9076798001593970114710) (lf 3195173) (lf 136354475212896))) (node (node (node (lf 2617319431) (lf 846753699786522636) (lf 2617319431) (lf 2617319431)) (lf 93696104730989123407757334) (lf 16443547813) (lf 1335372)) (node (node (lf 1140957193) (lf 115459727441956) (lf 1140957193) (lf 1140957193)) (lf 118210990497927) (lf 7852679219) (lf 1008898681950502936)) (node (node (lf 121508719730829) (lf 945857083797553208) (lf 121508719730829) (lf 121508719730829)) (lf 7584096333) (lf 139105067245757) (lf 1116985074618302504)) (node (lf 57728185999397) (lf 53332555817037) (lf 3178821) (lf 8855446071655795523656))) (node (node (node (lf 92918464454789) (lf 134149814779916) (lf 92918464454789) (lf 92918464454789)) (lf 136351858475176) (lf 108807456308923179341512744) (lf 1008885487810838544)) (node (node (lf 14161191059) (lf 7453367402570055188518) (lf 14161191059) (lf 14161191059)) (lf 13490503876) (lf 139104933028053) (lf 1080987063388209176)) (node (node (lf 2214797329) (lf 115461874925636) (lf 2214797329) (lf 2214797329)) (lf 133604958691475) (lf 2056431) (lf 138550143057966)) (node (lf 11745452171) (lf 139103322218653) (lf 3424599) (lf 9150666037728258162766)))) (node (node (node (node (lf 1204357) (lf 91268592222216) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 942187) (lf 3424633)) (node (node (lf 13624500363) (lf 129752305074196) (lf 13624500363) (lf 13624500363)) (lf 12617973920) (lf 13429788193594314358860) (lf 100065222246416)) (node (node (lf 14429642887) (lf 120957688315946) (lf 14429642887) (lf 14429642887)) (lf 7315497029) (lf 16577781943) (lf 95668786282536)) (node (lf 1315106069256880132) (lf 1098999269653364884) (lf 3293449) (lf 16107044940))) (node (node (node (lf 4630683653) (lf 6125057699778824273932) (lf 4630683653) (lf 4630683653)) (lf 1466419) (lf 7315726437) (lf 756694358065217564)) (node (node (lf 9731956875) (lf 90166933192740) (lf 9731956875) (lf 9731956875)) (lf 125908377215173) (lf 16040911023) (lf 1008885487811264528)) (node (node (lf 14698373275) (lf 107759119401008) (lf 14698373275) (lf 14698373275)) (lf 6510207053) (lf 16980599019) (lf 7896026211044618059816)) (node (lf 31338833174565) (lf 121510733439179) (lf 3162407) (lf 8855401025763917086774))) (node (node (node (lf 11208302727) (lf 990868890009862156) (lf 11208302727) (lf 11208302727)) (lf 828762948696850582) (lf 7047274535) (lf 16107044931)) (node (node (lf 3288604689) (lf 134151425392676) (lf 3288604689) (lf 3288604689)) (lf 8486466154191170060422) (lf 16443662547) (lf 12214255640)) (node (node (lf 1319063) (lf 107764756545596) (lf 1319063) (lf 1319063)) (lf 6510157841) (lf 141304224653533) (lf 8265105207707556298792)) (node (lf 57727649128457) (lf 68725718605853) (lf 3342661) (lf 1117005965339246668))) (node (node (node (lf 756683911430455428) (lf 7231871355800711905300) (lf 756683911430455428) (lf 756683911430455428)) (lf 1126003273486450858) (lf 7315742795) (lf 702640711807500304)) (node (node (lf 14161240211) (lf 115459861659686) (lf 14161240211) (lf 14161240211)) (lf 1663051) (lf 1135043461982863572) (lf 8855193845887406506012)) (node (node (lf 15100813469) (lf 134153572876356) (lf 15100813469) (lf 15100813469)) (lf 133605361344659) (lf 8658067577) (lf 123157516910646)) (node (lf 8633913991695749628042) (lf 794719) (lf 3375457) (lf 8855446081551400173658)))) (node (node (node (node (lf 1204363) (lf 74773770403848) (lf 1204363) (lf 1204363)) (lf 96218677297294) (lf 1990885) (lf 3219847)) (node (node (lf 9887797105876965343236) (lf 747687701318516772) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 565315) (lf 16980517101) (lf 113259361976336)) (node (node (lf 10330428900450345598996) (lf 1098971775352242218) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 59928551661581) (lf 13872528070710259515448) (lf 8264925063722461151272)) (node (lf 88859811084653856798556166) (lf 12617996332616565440534) (lf 3490073) (lf 131955220676686))) (node (node (node (lf 11074084997) (lf 738667311682322444) (lf 11074084997) (lf 11074084997)) (lf 133603213631667) (lf 7315693637) (lf 92369916100648)) (node (node (lf 11745222795) (lf 846766896878944292) (lf 11745222795) (lf 11745222795)) (lf 1026930679425286276) (lf 7584194665) (lf 9150512881256066826256)) (node (node (lf 51131384569877) (lf 13556596784) (lf 51131384569877) (lf 51131384569877)) (lf 7583948873) (lf 16846250203) (lf 900812289551695912)) (node (lf 26940786663433) (lf 138003542139035) (lf 3162419) (lf 1080973869248512072))) (node (node (node (lf 11208417415) (lf 846753702739410956) (lf 11208417415) (lf 11208417415)) (lf 1107986125593821334) (lf 16577781959) (lf 123156241842252)) (node (node (lf 87970662170764) (lf 828753594659766310) (lf 87970662170764) (lf 87970662170764)) (lf 40136939708425) (lf 16309182643) (lf 927851479636181016)) (node (node (lf 1269903) (lf 120958896275516) (lf 1269903) (lf 1269903)) (lf 1728595) (lf 139104127525053) (lf 9298167911833444024360)) (node (lf 101716168319113) (lf 68725987057741) (lf 3293511) (lf 1008926169741606988))) (node (node (node (lf 1138699) (lf 8707628896098669903892) (lf 1138699) (lf 1138699)) (lf 1548349) (lf 16846266603) (lf 92368640737296)) (node (node (lf 15944596496403) (lf 134151559610406) (lf 15944596496403) (lf 15944596496403)) (lf 1053962173398212802) (lf 2023543) (lf 113260167282716)) (node (node (lf 303139) (lf 1062960569982451786) (lf 303139) (lf 303139)) (lf 51132995625029) (lf 17249050873) (lf 123157785346106)) (node (lf 12684976269) (lf 1843423) (lf 3539297) (lf 14966931530)))) (node (node (node (node (lf 1089541) (lf 882780300735184904) (lf 1089541) (lf 1089541)) (lf 1071952929991475342) (lf 1892547) (lf 3539325)) (node (node (lf 9731940491) (lf 747687705076613156) (lf 9731940491) (lf 9731940491)) (lf 1614019) (lf 7449927727) (lf 131951059927056)) (node (node (lf 6107144219) (lf 101162049536048) (lf 6107144219) (lf 6107144219)) (lf 131405532717255) (lf 140754200477940) (lf 109962437656616)) (node (lf 127005875364007) (lf 135804116066455) (lf 3522845) (lf 131955757547606))) (node (node (node (lf 13221601413) (lf 7231889365801174908940) (lf 13221601413) (lf 13221601413)) (lf 1089971177395601554) (lf 16443613413) (lf 1134999476013858856)) (node (node (lf 13892968591) (lf 8707745998485074772004) (lf 13892968591) (lf 13892968591)) (lf 98531217785703672605851654) (lf 16175186156) (lf 9150666003643397701648)) (node (node (lf 86322065875085) (lf 852016) (lf 86322065875085) (lf 86322065875085)) (lf 7583948817) (lf 68727329235005) (lf 8855337967672552390696)) (node (lf 31339370061861) (lf 9224371956933029675162) (lf 3359035) (lf 8855365006862502707272))) (node (node (node (lf 79791760605864921497911300) (lf 115458116829196) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 66524279021593) (lf 66528037642313) (lf 1080977171206242382)) (node (node (lf 3422724115) (lf 828753597881057318) (lf 3422724115) (lf 3422724115)) (lf 4899512329) (lf 139104933028083) (lf 131948912148504)) (node (node (lf 1318945) (lf 108864805060676) (lf 1318945) (lf 1318945)) (lf 133605092925651) (lf 2105591) (lf 102266258800686)) (node (lf 101166412497032) (lf 68725718556701) (lf 3293521) (lf 1117024657037197388))) (node (node (node (lf 9597722763) (lf 103364025614356) (lf 9597722763) (lf 9597722763)) (lf 1548445) (lf 16040943787) (lf 7822176171160722800656)) (node (node (lf 116558232961156) (lf 101166478721066) (lf 116558232961156) (lf 116558232961156)) (lf 8634058124478159274122) (lf 7986667575) (lf 8265042150715703230492)) (node (node (lf 1351843) (lf 1062964968028962898) (lf 1351843) (lf 1351843)) (lf 64327672045637) (lf 17249018097) (lf 116561655005256)) (node (lf 15906349221) (lf 1843297) (lf 3228009) (lf 6051162634893771505672))))))
set_option maxRecDepth 524288 in
private def p15413 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1eae10180da8bc7029404f801c89fb0434127449f83fa075c06d42bf8a52047414283db0ae205941f785ef0be216fc29785e304d609a409d813d0a86150415f807908e2131c06f8095091618142d885b707e605ec11884fd093e104230fc1e50435167e2a1859f0c3d1e9e0f782088f33013c0d24791834a095a311c62313ae1e9c3c88587065e10d43cc462588b60b3a311c7910c4618943d546238b12188a350c5690749188e3c887ab0c4618961a387a68c471eac3c885f906961a82310c0b3043518761f385f68c3700dc4cd46178b3a04f230ac0b3141118464968311109d182e18788488bf305cc24745f782de101a2fac4b1043517b62f185f08bd710442f745c580de014417345c3809601340ae45c1802601ba21ac4a5098110061ed8a1687e3129c10c43598b8217da178c0f109ae090215fc541086a150a14dc1811415091e1be896e83c715d420040fd84ba03f20c4c433136105de0bb818882f705ec0f14197850e091a0bcc179032d08ce14d82f082fb05f411942a9852e0aa2153c297054d0ab614b82ac853b0a741ac429985320afa1d5c3f1075517062e285c08b3317142cc414b8bea052a2cbc5f50b2d16b62e185ac8b23170c2c845df8bda177a2f3c6110bcd178e30e861a8bc318742f544118c4610422eec6230bc516fe31185be8b77188c2dd45db8c1617722dac60b0b6916ce30b85da8b47185c2d943f38c2a0fca2d0c6150bc1156e312855a882318842ad43f38bf210420a5c5a302950e262d0814a8087010c1c482b884d30a14134426b850a09aa1d6c3f107590e5e1f9839687330fcc1cc47fd86861ff21adc29d06b5285e1f7840093970a7c4e542e187ee0b8250ac17513d927d60c089f493f30a7c4fc49d388b6274a509c17113c5273e15189ce93870a8c4e149c78546271a4d3c29f134d27061fc89c0856f0a7c15b43bd87f20ef215ac29f05690ae614f82b885670a7c15942ff85460bfa17cc2a305f10bde15182f6931f06144c7432787fa0c9a192c3fd06490cae1fe832a834f06040d341a38302068a0d4c181035108f60c2823c847f061411f4373854a0dca0d0c18103410b3e15082ce874f0fec1d343a587f60e921d1c3fb074509060c2824083df060c0f742d185420b42166c2a105990b2615082c885970a8416542fb85460bea17ec2a305f90e861fd83a087870fe41e143bf87f20efa1e0c3f9078110161fb840488070fdc201440787ee101a4b3c2a112cd276622389d8832705fc0c9428382da0a0a4d4c3fb1351284625384c080a7036402981a4941f00cc0374a0d82e20a522cac6110b29282e0d081a708aa086a504c4a70435281e10b80bb016601ba502c41d09d916f630885bc9397110415c42e9809e016c174496780b6116c1684925817602dc00e42ab852e0aaa444c347139521f643e89250266213a401c12b10050df6444837d06f2220a444c8890706259a501c8e9070621c2081c0b302052806057815c8b3f17142cf49ff8946128421549fd8be6183e308860e93f7013c01a806e93f3011415c49f7802a01ba1bbc8c706ee22ea4fac04f034d27ce22c84550ad908c60be82308a6314c41384371854a0dc22c7c5ed0b1d27c60b580a701ad27be0b6828e89570864204c4af095610aa170c58508110b5e17082d712e527b62c482948083010407d49eb8aca157429145cd8bda17320c9c449008a064a4f4c41b083a14ea4f3c415082e14ea4c9c45b132527962c481750525278e05980d685070a0c4f0c57d0525277e0b8829293bb0a5c18784370551276e15083fd07f60b424ebc58913ad16de30a85b693b305fc020819293af0fdc0ba8408848b0a1c12249d58542015405f82d093a709244c949d1803a043411c8252939f021417c49cd87f6265400e812102b9272e1a9833b0d5916762f8852f8c3a1672296c52f0a5a10aa4e4c171016603620d2c1810349271e04282fa932706044c949c58b06098c14a40db82e2036a194c3fd017e0ca24e1c08505f927062998363077d26fe0b880d8937b02cc4ddc17101a926e6265842b0a0613c201dc03b01f526de182848a936b05cc2c4848e936700ec292c14501f51486292855f0a41181e2f186230b2516362c68607091526c60e1818c831705dc0c549af88e2122a4d6c60b0c0d26ae288811104a5063e0bb818e9353144408883a2934f00fc15b49a5823214644d1c5970bea184a4d0c151029e08742b482548207129c10e40fd850e041427d82470a3216ec311860c80eb040c00780fc80e701d40058072891f0fdc204448d85462682205c48f08161232261c5d901f512fe25f856109852686241808f05f5267e21584b3099a15b22ecc0e301c205722d7c5d90b5d0ca62588328933b0ff419445d78bda175a4cdc17f032526660028001089e065a2e8c5d10bb318542fd45b18c2a16c22e9c5d30bb117f6002800308e2078a2c5c58b0bf9174e2c585d2932f18542d749958216043c00e410d821a042400e499380b6069a4c8c5bf0c4618624c7c0e5047d20a60308067003913d60f3821a89df13d420b84ee831b05dc0c648038aba07ac13947ff8f6a0d4c35247fd869a0cdc3e546ab8f8e0d2435546b586820d1419686b4804f0d0c1a383310f790096029805702b9008601387fd0042009441447fd804e200c01487fc804f008c013802d0ffd) (q (ReplayFast.packedGroup 6 0x5a40b386828b3b167450b4ab180a20c9a557c1050ae603bc25e85970c26026215ec107057a2ab63038118857b041c15e84f90731282e08682530c1303b40ae46058b5216d4116425582220952114c5a90b6a08a22d6c4710b5a122a2fec031141516b630286090b6216b42fe818c82930f14202413b829204ea4eac96713aa085a555c7970d3e0cf43d24aa9839a06d444f4aa78c46199412e868e954b188c3b8825d0da52a8e342867d15430cec341480d8e9620343a946b58d6a232a54ac2f104ad20361978744900b016c0d245eb900a06e4406405780ae2a5205bc0b70bd516be2d78466953f15842b48522953b032c41a4a9b801a004c0384a99919606e444e4a97809e013412b4a958496069a549c05b059917ae041821681ab056406a452b8a5617aa548c25704cd026e2b085690a3d026627d85188007026c0018098951b02cc10b49d1861e0c544194157829a055c06a4961881a2982460c051059913d622782dd08ce17ec30089970b9a2664154444d89aa13d20cdc4090335109e21389d0858f14241634029805211321e9c56f07a5204e0b2881290470594546481f805206322adc42f0ab5078e1f781e29037161c14a43a78a120e9a134c27904d120660a6815701ad1ad616c88c08ca3194432d832d0cad1ab63f381bf039a20321d7c741067a1d0a1d2c3af05f90b1e2148427132a007416383a48bdb14442f6435182da2062122c4fb04890d3e041807f04350d162b4856709b227fa19cc4530599074635a81d10d5e0ce43e541d1869e0cd435641c5838a0d3c1a683410d6107160e286bb06861aba0e2c351068a1f6a066c1cb03a20712063c81b018e0334426481b9002032c40a42d785ae206c41182d9103d206e40d82d785ae258240dc823103505e6227817892c30b8c16d896090470b7416a882289a7134c1204a8f87fa02d40ae4a8d8796285a545c3d511152a2614089e0950f12a42154a858aee147a519c3f914652a0e182831d0f990dce2678372950313442764a7f83ae01c22ebc3310e9116ae2eb85aa8b4b10cc0e185a50ba527d60ea89f494db00c45364a7d87f60ff416546038c0616b40c549a78882269a2e9c4330386174a53dc56302a60a4a080c0170201052e0a5818c94a7039407d4189805206224fcc44913f1012618e80488bbb164c2ee839888a3013c038429983ae186a0c7c43d031d0126024845105310e262f3838893fb1e3437a83cb0f15010e2208042855b00c452982ac8887110c30d453987f20ff417bc47905ed0b2e02882ca825f14e409782728ddb2794376462580b618921e9c3ef07a613740f189fd0a2d29e62bf8522943b11e417d49b7883606922dbc48305f91136217844d0b4b28740c6455b88de12dc4db44c7839e0724418443b85920b4402882ec831f00c40c741eb83d604ac13642318876131c0c682310b6e1692056c0ad0ab529de0078017015129d600b823c889b113425b82d908cd174e25e84668467174c1194a0b831a282c1544a73841a081423d81ee94e3106c24d49a39346045a537c42109d929b650d818c828f051c103407980f2025a3dec483011e07ba0a5ca1d08cd02b61fa80ad02951a9e35386b50f7a0ccc3544a6b88b6016c0d44a69802602a2533c051059d299623c849a94c700e415b4a61885e12e42454a5f933a0b4252ec0e701fd296e01c82b894b300dc223899a8343013c0d04a57850a14a42084a558de61e1413c877294a7282c0c64873806200b443944d58306060410c43a786da0e9a269c4d509a5150e294854289eb007449284f482ef00b40bb4163812a058c09e4a51888a269a527c4e309d610220cdc21b043a07a40cd842a949b13e40838398948700dc00e45418ae2150251cc0af01620072134c11d0a5209a2202c1750809206613f829290130994404481387b604f20e2c1c5115d20262c182948b3f09e42cf47e78fce202445a81c1123d20260e781c9114d1f9e4098819038620223f1c2791471185e0b2811f0796185c50b470b932a0e8a0cbc25d020a13ec0cb40ef82d20462075c0ef01d6057235fc97510ca0c244b643c787ae0f641e3870a824b04940ae46bd94861fc235bc6b70fe21afc19e87e68d6f1adc1a9833f0fc51ade35e833b0d6d292e25880bf0655292617281da948f0b940ef4a4580da0362353c32f06920d043534a438fbe0cbc3f34a3f947e1af435f83470d6529060928530947f28fc1a483530fbd28fe3f8834b0fb928f626884f0833b02ec0ce821c86bb0d741d14a3b887e13b251bc4b1146d28e6244859e8bdb04441d24541942e17b42a04a37817e087251ac01501f528ce094815c92b7098414a855f0ac2256a2cfc11d0a52167c09e495b833208740ac825483cb09ec0f245f5817e17d24a7c0970b22173a01fc03f139521fe4ad887f0706253a518c5c300dd28be2f68a16945b055c06c4a2b88ae0b3a514c10d04cd286e50582aa8c3f129450c41e58c3e0794149814d02a2286a513c58713bd18762bd861c83c30784135c11d04d5289602e811882470484091801c84d709e413549e182e22782511c5090ad9134e269856c944305b450fc587052528762c585a6857f09e415f461f83ca15742b0827302ae187a50dc61f0ace09ca135c52904d528662c384c0941716b42e74a0980ce029406d49b1821a0952427c06d01b5) (ReplayFast.packedGroup 6 0x11e0c1817f0409008e04c8023094a065404c80470d39026601184a50a4e008c02384a50d2e0cbc34a40238ac20d4402385610ad2008c1308291052a285413d828102be053c129822f02c6026437882250df9026631181490f5a1e943bc864b0c9e0afc04c4149844a1d9c1fa81490ebd058e33686230d221a8c34e814984d20d6404cc56f080102562df81e08047011c0d584f904ee09ec14080230c46117404a8771044a1d7204ac0950dfa1d943bc87ad023a09ac2cd81630f1d025611286f1044a15cc0b3835307ea10141e28761012a112a011c6650d1e1a7c24e8623154e008c34e866d0ae61a8c345869104d6183430c809909720522011caaf0cda008c351426b8b7616fc0cb821104d514ae295826a89f3279427c83f50a2e13e602384f90d39165e438821110e911f610184be832b1e54199878c81fb041407e8099032a184c23e81da8a8711d424d452786920cf43c3451786a60d243c744f9808e1a7c1a38694893f1264215447f8d4e0744352447d8b2e28920b1c3e102c5117636982250d95112e37887610ebe1f8c3b343f58ec608943d2435f8d9a1b9c1128666857b004400c80a8845b20ec10888408317002c53440ad802611fa023c0470ac20d42023c9d70ac22154023405b892a12fa023c05b008e02b403686d1094a1b52056c05b00da018402384a50672019c02e8561045a121c24b89df02e2283413d82770406035c12c8623015a1e0436e85430aea05a41438526815b188c05784a5093a0d7c307865103161dbc2a1810502c20af42b780ac86bf12941a083350f0d0af63f282bd0fd508b625f8046831726543504047808e062c116805b00da0fd41af86db0dce0cd4371435f80b601b411683f508960d7c36c444b869a0cdc37043f5816a011c2b089df02e20a2610180d6845b08b4023818b8512062c329847507832a2424d428984062792116c05b00da08b4023856113be05c410187a501ee20645478797066a1e0a143c3db145d08b62b08a0d0ac209641a8805b00da01742b0862310aa08b42b9876f0f021bec27d810508be05844d2422d869a2abc3b6408b887e126a023c05b0ac2011c4ef8171141a09ec0eb820901ee022a056c6fb0ec61ea43ca876f015a1dda045c56b08fe022c500418b82e6055605a80d68117022c23f40ad82c20a2408e852909f60fd40564047845a016c04f80470316034405380d30ac2277c13d88551052275c094856b01d6055424e856907461dcc143418b831608b63b9864c8317016c068856b01a6057405380670ac21b5c50689df093e09ec5448855008e027c03680c3035620a44ca80eb01d2275c24e8773045a168c2d382870c46159c0c8847d138e0c7c3c186b5031629441e0818d08ba19ba1e0c031005a220a0c5c5670ad213640c5842d0959062e0c586b4808f0a8402342a58ad20a941d189ff06da0b1a02dc05b0ac21eac4ef436588a60b420c8c19107850b6e18085fc808f0a8c02382b5816a0c9a0c8c3c106ca0fb202dc191056a158402d88550b390ad62b081db056a036a143c62309f20a1a0c8c2eb03210a1e3b887a50ef21bf43d182870aea145a0c8ca89097e0b6c3b9878301b615840c882b583fa277a0c8c56901b6282408b819108a60a840ed86730302016c31285e307460db41b084ef0895064615082b7056a10640c881db00b618942f1836107451dd607883a285b712fc3b9878305b60b8c16c882085b7209c16d89728ee712f425d898489f313e427d87ae8def243c10888f08daf15ac261467d82e22a3a23fc47f03dd0b2622982c881ab053c06a46538826194a26bc59d03b5112e0ed844b030212b208bc14f022d134626884d68ce3060c0bf82088cdf10e44c2465d8416196613881ee8ca71054259460f8cb219741968652883f0f841e787d6808f107c023459d8ace15ac2b0859c8be311f417d4081810201fc0ae43af875e17be33e832f0cf516f6005800d018116e602a82cc8b3b27cc0d4458f829a28b2276c38d0726133c27644d789ae0e422a1c6f70de60cb437a417d84ba05f21efc56f07ae285a09dc0f907be15c409d40f7829e03da295c9910a85149e3ba83350ee51466338866e8a2f0fbc295882288770f5c1e4878a88470f6c2ce881282fb15bc0b080f909ba05f2208c3e5080905260a4854286bf0cec36b424588760b9a0bec10509f6145a08bc15901b103de0ac80d680bf0d7c1d14047884612ca011c16907de13ec08282870ae60f6c50b85f30bde16542de860f14ae104408b8245032e146429380f7004605f4023845f00be163c2dc452f83020614128413b82c2285c2f985f10b2a14bc09d811690ab098450644ad895a2a1a1d0c85d138e259218bc94b128a0c5c42a410f87460e8408782cc854b0a9415083a092b7044412b89a909af061415284d708550666130895b0332268254cc03300e12a4e0c181811519233e54c81c3035a23ca3e8c8cf130d1f061af83a08f7710ac356c35f1351072e35681cb0fcd1b7636e8341066a1f4236ec7bb065e1f02077c60701dd1b5636a832f06821b5a36ac6d5066a1b72517ca2f0a8520460e181ad1021014e3cc8052919f070c46749a3839e06dc0e0889e8ce70b5c54981da8ce319cc19786708a2f268c28b4abb82ea0b8255cc11104ad2ade4eb8682875f0ffc1a483ae956b1bf407c879c9567))) (q (q (ReplayFast.packedGroup 6 0x1b6c1d282fd01ba25fc1d4835a800706ac30d842d10460b4c172881f102e014401b8413082a111c0048893005e0aac2e7859100ee2574001886903e624541088a070ec101de0fe81f110d201e448a400982fe0a8418784bb054e171c2e785c90b9616842c885b3135a26bc205848b081e11bc099885503fa07c44218909019600ac04b8355001201dc18d801d05a20bfc1ca836b053a243242ac17f054224044a981f3011e215c00e80cb01ba0d5418d82d105fe0e541b5829d12a904ce29e8895122e07cc4358003819604cc001482385ca208c4204847860a2592420c2e511d120ae35f867d8cfa0b42020c17f008228e44f8481f806e06ac30d8447103e20a64748823837225aa40fc81f104323dc0dc8986903f0dd41bc88210372207c52e897890430dd45018a5d11dd207e1c1888c902f06ac2218572812303dc40c80909027057c1f44079819601e2408c811113606e445e4811838606b4475459b8842166a406c1b9106d1eee15082c50f75201e19987488a130c44065867a86d302d405782fa81230a8416282c1085614241b683a3147200741b482f70121201646e821111fd0db615082c502160e8c1b6842a8ffb0e5414e47f3837e22640dc88b48af315e426041bf838606fa3f7c94d03722382080c0a102011a6e25380228ccb275c3a945178b92172c17ac58b135a258423342ef8196218a128c55f0ad21302127c2a1049e09440ac810d0ad2115c26582ef08560bd44ce40ef887a29b2040c517010218941a3872106760d1c15d805d0f0e0b042fa87ef0d3603bc33247ef942607ec3b9408180a2116c4ed89930c4a060415d82a100ba1a7c395806902e2284c05986d301de1e7c4d4811101d6020400e47eb8b0e28423d3c107155a2932077c25f020e03bc526478b85c216140a787bf0982017c3bfc4a506c91afe28283a28b6f15fc508459f8a222ae22cdc1e9095513162628966876b0ed40984481801a01ba1f0c2fd027a26da1d9c48107660bf209ec5b70bea0be204ac3e10b3e04f4243859b012a081a09ec11d04f204f230bc4150efd16b60068033006e1e9a21cc439035a084425d85ac8ab30fec5114535882e126a1d6c16d0f150eae1c983a507210c2e22282b885df0e7c168427d84fa09c429a84f2823f047c1d683ab0ab20bbc30b809306161afa3f2c58705211f8e14086d68fc3161c506445588aa1302283c2630a0e148a3efc311062a25c23ebc671084b109420c849a843f060c10f44c59352264a15bc44f08cd04de447896d06f625ea09ac135105604dc4234045808a0ada1adc4c506b51f1e2208a648f8304a407943bb87760edc1c6454187b605942a044e989d2138421544af895e15b23dfc9ff09811ece0b88a448ecf0bb4019860e825b04b43b346db80661b6a3c5c27f143d1dfe21084f28eef05c4147476f85ce296c17545db8d060d2c3a942b3888a0aca151c2a3087e176a3b6c36907451d9e094801c8ec7298c06d45338a6614dc215475f894a26723aec0b50655023604682fc8e8302d44f84101801a04022c0c5810805176e23c842a8bab176c2ea470d806e29fa378c05105ca01c2370c0d3151d1b7601989c3064202141da815d01a602a236dc08500391126041801c856f112415b46d980fe02144ce46d78afa0a42353c353067e1e5223fc47f0d4e1ed419e87b28dab0f8c20245b7811e16da012c025035115ce467857289bb1e1426e877e817702ec0d344dd89ba188a114c189038608a2266c4cd099615b2281c5030a0210aa24fc493093d1b460b989ec8d9b141428f46198b0628321e1c4e715090dbe26f8a8483770dbc1e141af8c3206bc0e381bb112d1b2e22b856c8d6b135400e8925009e0872352c45f0e5506fe0d681bf11bd087e0c0821e86e70e4c1b9838c8c33247c30c88a68d4309fc4ef4697822217b44d4862515291a3e2ae85650a3d04e62bf84c0826b04d409c88788d17110424d46138542184a339c215089519be3f787f3079e1c32333c383031d10de21e843680bf142402f46518a121f02327c439103d192e2c085f884ab144412a462588b620121d3c10b074d09f613e8a40835f236c0d788ae8c3306cc46b461388a610aa307c6bf061e0c541828858803312c415180190be118360da81cd11e517ae007801500e1175e18683031251006600c84088b7f1cfc39e83470e6d168e4ac81b911c515be2b787fd065a0cd43e6459d80a20ce22b9c8ab127e06cc46c456f8ffa0cb43ed452786861d4a196c7fd06820cb43f045158882298a27cc453063e2302225c04f089512a64f1844a893b203424e83470bad118e4a481b911b9115622a81a28363118c0d8449d8e860cec3a0422f845e1eda231c9a3102217aa0c7c18f087a00c450d4437886e10c4468445d886610e421e8970889711540d24401902e071c40341b1902a23640d888aa837b205449f81bd11b109ae13587b487eb12a44e182b4878b0cbc3df435988ca118c3ef430993120de44bd42c9928224cc49f8937096e2a0a15fc305061e24a20f0c1e1125e0b5449a410f8ad2114c08782c884d7009c3e34269909a24ac49b88ab061208c621e85fc845f0cec3d940df81be08c20f0c2d905ba249a0cac91d127e14544a140f981f22a2a0c8c1e7013e08220b1c35d07d1057e094819082930d8c1f64099887e2a02011c9d70045) (ReplayFast.packedGroup 6 0xd5c37e87ad0f1e1e8c21d811e826f160c29185050f3d03fe01b802e8063014401b81d700de03fc0184133820e0464303839681ff284c0fe89df03e61584310403183ae00c430d40b78bba0462018c1d7006e0144018806e81131c54112868081071c4c112867e806305c4028841313b6075c3128019002e000c03b803702fe0b9415080310106157c2c1828d1452099c105825701a21822041ca8902e2104c25f829303fa09ec044808305a214142888266811302dc06e40838826276c00d8017001e12fc150851f1452022405b8a3301ae279c2b6831f010502de19080b50105022620989db082e10541688653074615b41b5853a8063075c30d84150826006400b805103e607c401880f71032277c509817101ae02d42af855d05a21dd432e40838c1e04ca018c019001e00be028806e803f006c00b800f09f9001e00182d3003e001c017808300622192041c88f07062622018c2e5000e0b4c001801f005e04dc1ba8447099e07f430d84f303ae1b5a017c3750032039c18489d903ae01d443281fd13dd001e1698003003e0dd400c80170062119c2fd86010bfe16c44cb85cd135a0aa404180071332083c01780e701c60394044822d016e111c0f88a6100ea11b413e81ee816f217c1bc88668113039c1ba808903e607f448989d903ae27bc03a408986f207cc485402f85a60aa4017882d03e621d2041c83b03e626bc469403185a6000c206803108d616342ff403185ca0064227808305a612fc2898031055200bc00d800f00a221c447b89d901ca111c0eb88dd049e2a92041c3791406039c477403180060b4c28b401f80560aa42e4858b08ce113c28b88f4800b006400182e505a600c445d800501060222002c8bb05a6007c154802f016e2334017800501fd061e03686c881ff0a5c00b889d106a21b422784f501ce038c0728467041e084446388b10bf6229426483f308da11bc0f788c303ee0ecc13840b790da232407383768107061c2e488a10b160ada018c00305ca0b4c00f82a71175007e16985c90b16119c227889c80331dcc0418019003e10c400182d3016e233447a8031089e052a05bc43100060b4c155830f030e227441a84f5042201fc45240838032007c21884bf00060b4c02882a102fe00dc00e808309720c3c0c380ff09ea1dac05b883a81ff0c3c25c82d30006061c01b84310a2e2774153802f06ea03fc2cb807f1059061e18784b90862145c044417b88ae1414168408391ea006425e82a100a205fc01b801d003e10c400182d3089e119c30085cd0112219436d808301420a9c27a82a906ea084401780ff10ed0286180897481130c4401582a8803f007c172896c80ff060c02882a10066112200fc01f003212e4217800305ca0b4c420844f08ce18042ff85df135a02240c180a100fe156c45c40a18112060c00c8003097210bc1698841089e119c2ff89ad05ca01441508037003a023c2ad89628113000c00c84b9108210bc169844f08ce17ec2d88997000e0b944824007842211c40bc800702f501fe17282d300a20a8436d89d1106626bc06588a306aa0c6c246407783ae296200fc019097210bc00182e505a6007c0c685a70b16119c22788e8803f00b4150805105a60b940018019003e00cc0c3807710de01fc00e80a101f501fe01981830a4a081a03bc18705ca0b4c22785d30bf617fc4cb89ad1332156c1088077030621cc4d9820680ef00cc02882a10db600740418902803f10bc03f8189031a20e400f844f0ba617ec2ff8997135a26642ad821110b201dc41f407f897210bc2d485a7135a162c233840d089e298418a88388033000c17282d300fe117400c80790bfa25c442e80cb09761814327401985ca01fc00182d300a20a8401981b5003a060c25f829d0432085c549856102a2123c00c88eb12e2241c25d84390c5a0d2433040198852106400c8088853b117414e82db930a0aae18785fc853b060c25f88eb12e2241c25d82110c8506d60418085011223ac4b88907012e10e2044c45d01120b6c4bb4089812e17f203fc2e5036a01fc14e80890ee612fc042808311e626144888211012e1daa14ec0510542232c0bf8a4281131dcc03c84bf01ba0bbc358407f91960b9402882a102fe00dc00e807f0112183c25f87730f1d04ce0998744836b0a840da88cb02fe00dc49241b5842e232c0c18051054200dc0f3801c82671c44112867a81bb05c406b40798fbe01e44344097861e211a03cc7df061e2172001c0030ae501de0c1808f0039010602081b903862282020c8d1035a23e2001c0030372205c47a8003097a06e441181ab0c36111c21682e5103e0b4c18782a70b9626b44d7840b11a607c42d1853d11ed000e41181ab0c36111c21682e5103e205c169800311f623e418784bb054e172c4d689af0816235429e81f111c9000e0da88230356186c21682e5103e00dc16980510542000c03b830f09760a9c2e385c90b9616842d989ad0916103c037807901ce010203cc61b082600dc1698051054201bc061804106aa037407180e101ca0c6c00482d10ffa251a03bc1ab0c36104c01b881700a20a843f7806f0082039c07180e101ca002641582670b3e19f2001c8230356186c2238415085a104c172881f006e05fc40b82d300a20a840048893131a00bc15585c70b42000c1888301061a21a44bb898b010a)) (q (ReplayFast.packedGroup 6 0x25433280d78406289a04ac001040600240508003012a289c3ac40958002080c00480a1000602545138186812b15d41ff80d113e20004101800901ae07ec0698201012602840018169143e2a2438c86ef0e8a1d6c1eb80950dee1cd409783e881af07ec54640a18012000405080d7151a07ec50940d7814205c403489d70012000c000805100ba0aec15081190eee278414982590abe157406b87550eae1b1c31d811d0bc6027c05386ed02c2047c3d389950e9d047e0b087a70e9e0e8c07883610e6205f43a640d78c46002400180d70d8504761508443023a081206bc0a102e2046414985630abe1ddc12c89e100d212d400480030002014402e82bb054205a43d38aaf0246035c3bb82a1008e28e408f8266824705c4068809f084a0074075811f0e161cba08fc0f10e4d04760c181fb1032035c0438a3914e609c411a826682330284004800300020b94169827713ae121c54481ff04f609fc396871d0e521c3c3748005800a084425e834711d608c444f40a193ae002400180a101ff19dc072c22506a61c5a04bc0970105038e36082250cc502860048003146e0282067c41314e10286391833f0ced020651b8051054201a45498a8d0166079c10e801d0ad20db41b24057858a14444ad40098c4a015c06789930012275c2be85070c46028404040cf894e15e202bc6250fd6015a05bc43f099e13ca02bc05712ce13144c9862503ca0bc44d582630c4602dc040c9d701021e9205bc9d700120286040869d044e1ca202bc051001201bc019800f13f6000422180570c4a0b94160832908f2126c045841707560dc404b879d0e4a089c34c4097848e0df443387d10a11015e0288009090100c6204842b08f6086a016cab50da500260368625142601b44c986250302014415085e30212002200cc47508f61882003c1c3119100162b883db0a55000602882a1000e047c05b800100d200140c8801c8013014422d89db002e02cc03680d3146603ac1f083290989001600b8005000201b405b80310012116c4e9805700321f04262813d06510066004845b00a2276c05b8001016605c407540098ee6000403684bf00061caa002c0b7000202cc036803100a2001407380e501c2038c00c821d08a6002200cc06d098a1b845094005816e0004059806d00d200c408f80510542006407d845b00ae048c0b589db02b900063b98031016e0004028803500de075451b84bf0d3e275c25f87a5067a1e5a000c0b70062001c25f82e500a200040d5800308b6015c4fa89db049a0014037800d001e00cc4eb81e5041a082413f828b051a084c339856d02ba04c41db83bb01fd001625f800502ce033c334400580a200040d582e5000a1d9c0374005800606ac08f800700a20a840028967098a123410486db06d6273a002c00308b600c44fa84bf0576017416089d7000a0d2435c825904c619a43d38a3e800b09643f482630dce1e9c3f84001806212fc00081d50e8a1a141a489d70bb5000605b82e5000e04741698019002e00044658005026e00b445f8301118900b618783051171000651b820f012e17f4000888512e200b40c685a90b6a26b4115848b019611b423783a0800317f408c80a1031a0004016886f089e16bc0bc40a18b520bd42d34097802e04dc04b80a105560c144738881089e00b42d240a1814204664768119110d025e16d809712e104de51b85f1026d0466227802d0295041e20a8a6e820b014450740fd8e960cf43a940b78ee600c40c48003097e1cac25f806d016e03f437286690582275c371833d06bd03f605b806d0062062400c8017001e047c25f805101fa05b43cf82a1058203044e640fd816e0664018826513ae062425f87a5020a0b043f687af01fa1c22082c06d097e041c3b884bf00da00c40c486b701fb00c412c84bf00da059c02e8105023216542f985930b76000c1728007023a0b4c2ba819703c603f41ec844f000a180c23341078cea0cf438340b78062099403681990062096425f82bb00ba1b4c08381670f4e1ec427f80b682cf05a40b389d70d75066601882610062062400c80f10006096425f82bb00ba1b243a8819904c61e9c3ac40f18b3e03c44d4419982d219920c4c1d50c4904de246821882170d84085411f8302006c00c410b82161afa08ec45d086e22fc21788bc822b137c272842a81ff1f4c36f87db01f21c0a07ac27f13dd00c64eb80310ee612fc3c780ab8f4a0d2434f407f8b06141a018c9d7054201a40368171141a157c2b085630afa160c01881810c4a264c0598a130c420d3c505807e806301a400384bf05ca0a840018019002e006c4d8877300da0b4c0c387590ea61d6c399816909f609741e988b301de2512003c4bf054205fc01b8031000e01b43b98777141a157c2c180ab0c4a000c00c81870eb21c6400b89b10e6609740f88804815707f4509401f82e6035a003c05d00a20b9401b803101fe074c00c8773003e06ac169894512962524218830f000e145c153401f897e1a7c36989d7002e05fc25f82bb0542059c3d283ef01ea2a9412a8199003e26c411a855f052a05b40b386fd0c461de43cf8765050a04740838a4d01560e2207ac17f05760a8429089eb1012160c09b844702da0a442918395020e09dc0f8828109ee15a422b850305a20e6430b84850bca17a417985e10b320fa408a80f5071a) (ReplayFast.packedGroup 6 0x1fd202dc05b0449003600685c084fb18942f6426f88761e341e687a084db107c37d426b8c4e09ac30f864706961932135c62713ae09ac32a833d0cad09ae19983490cb502f605e801c84ab0cfc550413388a61b2a018c133006102260998088822b04cc08a424f8266127a123c1330b3508fe09984e8845b04cc36d422b826614ca096c1330259089609987be843f04cc35a421d8266140a109c133095908460998344841b04cc527420b82661132103c1331471066e099819a83e704cc2f141f1826626e20f2c1330a590436099810c83c704cc4ca401d826600720e9c133085507460bf81810ae506d62b384c082cb05940da41b3882e06ca097c165025d06ee0e8847e834f10a40d340058b060012094c1290375070e280836e837f04cc10780bf124906d62b882868367107426841af8ade09aa0d6c3f50eb9069e2858426833317d44ea4191816a26720c6c64d0c920d1c3234047808e0a0c0c84189829e095a023c18d008e12d40bf81830311011e023864c832f099408f40478b0e0d4402341478ac2054414a40bf8c82051c5498197017e0cf40cc862c817f02fc0c0818307e2197a0a3c1470c9106660c0818307e1065e0a38641017e06640cb862a8333051c32080bf06a60cfc32d4197867618a205fc0bf0962087a0a3c1830302190410b84d502a215841f88a93028e0af4203819707ca1f5a0cbc641152606040c183f109aa158410b8151028e101c15e819707c61f5a0cbc641152606040c183f109aa158410b8151028e101c15e83eb0ce205fc0c185570409051e2b085f707ce10943eb817f0306051a0c8c17f0306063415e8204831b05fc0c18a89144e06262128206814309b40a680a104dd061e3ee87cf06761af20bec387139505e63e486ff079e1f120b7c44f086606cc234416b8c6e18f4244863e82d3175c49c8301125904d609a887c808f0af402341678afe147a0b1c49b040d0586011832482a715f4506414b841a082413d81ee826704cc0a582d502960a840a9813282b70b540a9c2dd12e5052e099829f054204f64af82d912d504ee21e82ac826f160c4ef4133853e0a841738644825f15c4211411f8b060a4208cc92b022708c445540f581ea02a2082c37d12de22441bd897c81ff02040d740e5849a069a071c28113c902862ae8292800b098c1484001800a00040394005800201440028a991425025e0b183ec811310fc018407182e22712002c00100e600040288a9902e20554544800100a201c42f58a99000a189453e82cb059a0ce4209841b0112126c01b820d04f616b2044c587141a161c513827b011102460b881548113099c269859e8107115c2828a66810306fc55487f2805f2a6c17d4011802206b44064011907a070c4174009866a1e92002c00114fa01442c1817115320a4c40c80f7151e05ec16582cd0672147c209841d0ada151c279835d04f627a2001c4a50b39000602880010012000c01780050afe13042b484750efe129428f801100d2192c21f857f13be07e410180910c6e18e4197863a802300140048003005e15fc26084a513ae04641d78136800b0204002802f000201441508a89088615dc283806f0932124c140800d001e0044019850314e60a4c1b7814d047e14c2040c02f000a15dc004800100a20a8451b817b150a0dbc21f85450aaa2784149806f02a2054c00884af00610016017800900a2160c283800500de00340078033006e020c149814d02a202042b285690a02087411f827114e50206000802f0b060014028806f006e00cc041820508f60202041c27701420144017800500de00dc01a80330022003c006858313ae0024001800105ca017415d835103f209ec07f809702a20a5412c80e50a3e15a4282821901060e441ab872b01c6022455981328107020c39540e582b20a8428d8095020a13a419180b70d7e0d9204bc27b03f2160c10b8097051614842918a9f099a14141518a5e812f160c1a88507052a025c2b484750101020e07180e501061a24341813b0cd5025e15081050a0a146c08982d102ba2674098847907560ee404b872a820b147c04a856d087e1334299853a81ff004400785830a0e0a84209841d08a60b0c1628457095615b42de81130a46147c4f4828b09e60eec0ae40a1800a275c004800302b615ac10e80ff0e5500160178583000205c4149800502b60a22002c051000205c401785830526001408280950141041622b82d1016a0a22050c001005e160c040c08b0a3d00160008009000600bc4eb858302e20a4c13b872b0886121c17282d305420fec16282c10a0a147c21f80950d4209ec040899f0c7618c431f862f000a18d204ac47508ee15b2017c009000602843958001012a125401740958012000c319402f805e0254028810500d2047a091c30d0626216a08fc0dd01ee02bc1528a18820b1dfc50c402f812a0284004800300020b941698051005e004401b811f092e1254097810500a200bc00882d305ca000400480030142025401b811f092e12540978123026e286425283ae826f1d0c50c84a5100d04be150878b05c216140a7816f0982100c3df85690efe1db41f541238d12198c55b867b057605a41ef85f30bce293434082c1075d047e34289d70ea62a740658349023b08c442d41198bde1a0a082c7550e8e0d243434095820a028400480030002)))) (q (q (ReplayFast.packedGroup 6 0x221b5c2d51426189218dc2bf05aa03dc40c823914260c6c0b88a8f06af08e419f431b8c4a04f415a82e7045d0b564eb831b007201bc16a803900de013c11c8335067f15cc24e431b80e60cd4199831a866b01cc01b81930b890c6e4eb831b007201bc027823905aa03f218dc9d70635096e12d86ce86370afc18ac23905f31e3c34a83530f1908fe28e823e8033106c00c8798859724bc18888508023204418880108387070c12741e98be20bec17c85370611067e0f4819e853f1abc3e5833f0fb5095610380dc845f08bc3da425386c60b2a0b3c577066903f62b980fc81f30e4c07c88291042059c129853f06fe1f0a115c60d045503f655180fd1546095414f430b84260caa183c7450cf60d4c3a142278442089c3b54271947e09c417884610f9a0cf43ed420b8e6e1ee423087b6833b0674105429b809e0684059829a833f067c0e942fd884214d2007c00f13ed0bc635884610d650af623d868a847f146c04a823e856f105430d42998ae6056a09fc299027d00c614c803081130a6404442b389460ada123c415048d066e0cd8299952609aa02bc0570bd909c61d78742847312fc221823880fb24cc47e893700fa2362129c8f10372260211cc00313ae286425283570ae606ca0f6c84d060e24da0d9c3af0e51049e00e8105824e07b206bc92b10f622ac333894280e3094c297810c8007289c23e800301b501862b98720800709c4030800301ee094412b8357143101a6034860b10a501a618a83111261018625f80d701221f840018071144e000c24a81850b0e018406d80dd044a01a411c40618006092413d81710b0e09fc0ff80db05e2125c04c849104e214542f582870482206415380610ae606cc082873a85130fb41f483b1072109c600182610fc1000e00187e084772484187891a83db011c0f68272805f00bc307422b88c624720b3c5a31245040e48d83111089000e0018a2680c306d418d813c800711f406d800303aa059c25f884f00c2124428a81028247048c430831112d1059e1328002821f08ac26c4003897e035c25f8267144e036c24a81f90c2a06842bf81ff0922275c00188190982128c252809b02e20a9c11981d3099e059c159810f04e9059e2bf84c1013612940b3836505f908ce0e8863a83db07b411d827082ab29ac0ed4003944e11f406d84bf000601b428a849103aa0184144810382e205542c38103096a030c0da8a1901ba0c6c0118369027a0afc119428984ca000e54480028037006c1b64183871a03ac1b9400384ce000c06d80d7097d000e0c1857f142212fc2608455057a1254001829904eb04f42b9871e830712fc0c180d701b5060e2bf84c1094a060c0b381d10c720cbc31b41838afe12fc24385b708aa06d41ff8289030605fc0c2804704ee080c40c8275075a15cc19b42898afe1304252806306ca128c25f8495056e1dba0b3c25102ce01a425f8495092215fc26082fd13be05c418582888653155402342798652072a0b2c27902c9087610e83c286c308745424335843a0cd42a281ca85d3157c17440a3904a23240e0893c813b0274051801c800f001c4c042fd894601a417e82e6854b0a940d142b3847e0aca13ec27d0b3d017e02f836486bf043400e815d01da095a094c01d143a04a2096c17d05cd0236096808c819b03343f342398472081a1aec1b10e3d056e3908723065e1ca209ec15b02790d6e01c86f086af129c225430b86da081a181c937060624f217ec2b7061508ce46c8933126e012418e82fc80fb11cc03e831d046601221aac93f05ba24aa1a7c1950c4505e61428178857f0afc188830110950d16128825286730b1c1b683a6829305241f443378c6a18fc31d81650c5d03e6362873d0dd603e439d4335843a147a174c033010a08b40f180eb07450b1610e8166856f128415b42a385d206a20dac55d036903ee162832102b9005e15180fb052e005a060c2850cdd005e00b80c0841f0c640e540bf894e083c05f857f043a072a199c00105cd0ca62ac850d03a50c8e1c1838112d10c6e09982cc8633143c28581d2856f08fc04d41158aee083c05f851b056e0452184c51b0a3a072a182c8890d390bfe2a5855103950b1602c82c481cb116407242fd8baa0d5211dc23b03a50aae2a682aa85eb07543cc42f3849229aa177c2a503510b6e53c8521087e087216ac04b15610b4609683be859708ac1de413182620572004c2cb05a20cdc00442d185961e5c1a6879485971e0c3be833b0f010b161cf8a2a857f21241838928857b269c220876282130afc49d8301126103ce08480f2827f11040184035806a0a8a095c52904f21502088c0d301a204fc0ae40f18a22044434b80f1003a081c095815c84df09bc518413384de04ca04ac26f01290ade13784ae855b09bc36e42ab84de1332012c26f00490496137812481d709bc07542a784de170a152c26f13e50a8e13784c2854309bc2ec41cb84de15b20aec26f02b9033612c80cd0396100209fc26f027e130a142c3c705090a7e1a9874884df29ec13f826f0ff20fdc1fc828107d10a7620e8790852f002c51a4291806a294a143c03501f509be143828304dd0a16142870507921c02142c3cb07b61f62137c28507ee0fe41378792850f0a141fb83f913f90a1614283030fed0a1629c828484db09b43d4428587f20ff44e787fb0632) (q (ReplayFast.packedGroup 6 0x344001803305ce029c101802d013e000c01c804b03e60744119863d068e18da025c0eb071a018408481e907660c7c18440398136147c02e86d902f500de06880d301390066008803300de001c2c183510315003e0a1814102b9003600380110066013c03780d30b0627140408292800f0044006835b001e000c06980d113ae001c00c828f052a158419581fd01fe127200cc267000e00344eb8011001e0344069806300060d6c019818d013e064c4eb835f0ad20cac14c40078022003c06880d300c600cc0c0809f03e600dc003828f052a07dc2af80710535001e006800f0022006401c80330302027c06980d100c607cc54480a704ce06044eb8003049601a40c98a330ee60304003872a8033000c00c40398022003c069804b051e00e4040c1f70535012e00780110302018c0f98a89013e0344069800d06b600cc133818113ae000c125806914660f840d6830302dd00e6008800f01a603440c0806303e600dc04f8003001a0d6c01981a7021a01c4519850f07c206b43cc813f0591003e008803300de062c006823913ae0044019806f0096013c1ad83510ac20cac0c980fc801b0b4c008800f04ce003400180d10eee285450681fd0ac200e4000832b03ee0a6c040849c80730044133877703ee0a6c06e803881db104c50240dd8c460374311871b04ba1b0a006c00f04ce0044019800d01e900e648d820303fa03fc453823b0461003e199800e806b05ac19b400f802200cc007806301a6034404f8035008e277c0f9810d0abe15840758a3306be0f840c884c505cd00d6007801100c6034c06880a7006a2a2404f80030066080c01c81f3021a03ac51989a9136a01a40c1802c801f0044019806f04d60034086800f01da062c025803302da0a0c1d68351024a157c2b08a97043e0904210841703de186c0b140ed802200cc037827f031502761508035028a011c04e40e992820c3c49540e58e3a07b439440dd84be096a064c7b70e6e088c3b44079812a0322034c10d1466057409083e880bb0e44075801d00730744319403781da03a40ae402b8c4600ac38f84610f0500ae23286a48053082c1ac874508be1d1a013c28b04f604c2008c0110326009c0158239005200441ad8193004e00ac11c800d142a1f8c07887c7149600e2014ca130eee054c0ba87c70411004602e8037004e08e401480690002292c50a81950fc6004418b81cd00f1004622180cf0f320042034c037004e08e408180690596110c06e81c7142a065206ec831062222a201bc0370002275c11c82e700e60244004403793ae08e401b809105f100de4eb8239001200dc013861905520b9a01cc2090906052a014c02b091a003417d8a1d082a186c1044027805208e401c8073103203dc4eb8171151e009c19683c5035d0326273808a807300ac11c89d70072206407b8a1302e203745478369093a106c20a87990c3615ca01cc9d7005208e419a803906662134188892a8073065401c822e805300a403980f7103205c4547823913ae0612014c02b019200a42c1817101ba02bc072417584f61ef2072c0f710322a3c072861b032601dc20986cd048903264eb8314805300a402ec02b01ba017430d841506d1017601580f7103205c454780dd015e0392014c9d7047200a4000803714960c1c11386b104461a3201bc00d0056017420289e50b1205d424680370191044e33b872b06a61ca201bc00f001a00dc137835104f60ed2072c48d01932874104405d8472068414f4029805608e44eb805d01920394173893f109a24cc0c988ab00522504220847907820c1a072c2d300560d6c19080dd12560cd408940c993ae095202ec259005608e402e80e501920b9c5258193007215cc027844b0eba01ba064c9d705760b0419080dd127e213451f82f108c2032436f87a70fa903964eb823905520b9c0c9893f0ae609c402780e48553275c01582a9142603743128369056e0d5a154c23904e224fa13ac5bf0e8a0d343a1425584721272016c93f10f6250425b802c845f01bc0278572830f1d84111878e81cb03740578a130f32039420d814a81cb05c450980e509521e640c380ce820f041c04541ed8e5a059437441a191121ac419e87cc832b176c1a483470d09051e1938147064906162b7822e82df1e1c3c7833b0f1903c655586a70609030e3d2832f0f2d00be30b808a8057275c16a802f00560d6c11c8a1300fe06840c982b5067d01f649b88d9127e22ac49982d9009217440b7407b83da01f2015c02b000208e409e82e700f6183c3b987b680f700ac00082e7088609d401780f105a900ae15f82d50186213449b807b12562134015893f06aa10c44a782a881e3284c03f81a081cf039c143402f85aa08e40788001056a00bc0c98185067d006622080190781061616a802f032606120c3c2ff13c1061611c8a1301ba1e64057841308360f040a5402f81e2000416a802f02fe00dc17385eb04a900be11c82d501e2000401782b5027a0b9c2b9873f0e720cec39e402f85aa03c400082b5047204f41738a130f32106c544822f019e00ba078c2d501ee206411c818502fe00dc221861b03260dac3078413088e284c0b88255054e2a3c2f5824501e2061c1338194830b0c6c16a835b056a08e449f8933126e07b424e8187063a11843e640f181e206142cf436b85aa08e41b582b505ce) (ReplayFast.packedGroup 6 0x91c05d8030805321ec49988d9115624dc0bb85ab00910096455893f102a0724012401d90060072012c94310f622ac06f8918803f0714038400d84d60bf4532802901e1000600f800d00020094101809113ae0022012c9e513be15843ae8008803f0034000813d00dd00361738001803e114c012802b0036167425882f500a20034003870d0356006c2ce874109f215842fc84750ace0144212808b013600041aa811902d20afc40981f2803f007c00680e8803f0094003802b00ce06ac00d80510e1a003400f864b0036020c02880cf084a0b341678741032211e4046804701ee1afc04b80e700670e4c091806c803f00ac012800700ce006c028800d019e109416682cf0e8202d40c88479011a007c01d803301ce0a1c1c580e1012e05c407d403b80c20fb44c18981007625a2036c0611116260c4648969064604ea023c09f03c61b8200fc1730bf20ba400f403b85ba1372015c9d700890036544800d01c60712006c0e3151201c400682e6804709ac53b822c8023124c24c8a8506520042006ca89001a124c24c826b002100360718a8900e2008c012801b04d600342bd861d08221b54201848f0aa6053c0a880070356075c0ea806b005601cc13480a90202035a00dc06d000d00360128023001a07fc10185570182001c0d58118801b01e40128023000e1264249826b0c26114c01280510356075c0ea806b001a07ec01d8047023224ac1808936801b114c102800d008e09a2006c569001a079c00d82c680f30a040128007004a01e402881d700d602e4049407983aa001a011c0e3004500ae2ab80510926126403c802b055a2672011c0a1151201c2000c0010b3a28dc011404f8a9a013a050c281004a000403581d50926126405081fb0192114c01d802281930094000806d017303c4012806d00d61b6414180a881430094000806d04d601ac0ea81d700a2124c24c8205012615a4011861303ce0ce4006409384d6126401580f080f315242a7827902660912015c205058628dc0f2802b133a02e403c810514e500de1148826804b00dc012403b843200ec0cc85690035023e10083ed00c225a407588c8808306c402040878d3a1a8c33681650d21018e11b80c8808f0c7c259402b808e1ef40478126804b275c0158103040626ec0588157137a09fc145827b050207fc24380cf004a06940d880e4804b098401281da80c30184031403b837e085a015c10313be158454482fd019e04dc02382ed01b608040fd80a70c4200ec017802b03b60d72015c08704c209240508a55005621fc049408782e2163c012403b93be15840fd8621014e0294100855f02e204dc01d808714a603840298a90810f277c2b0826103b6263c04381fb014e188406e4087937a277c2ae82051376055c23d80870cb1040e176807180e21aac1a583470d5103fe18580f081fb09840aa40f9891a081207ac1b1022503be13084d681d7222c333898281d3109401740dd852e06a2069c28504d901f603e8a6a813b24ac07788aa805f0bf4067809d005d03260f5806881831844189830d109102f60df821a815722b4118892c813b08fc51d4093916e063c4a84081932601f63dd896680f302e405e4073863e0bda038c1c50ffe1eda025c04b074501be3c1869306961dea034c10d04ad018e3cd86f907b21e22030c06107a20f5437a40618df60f743c6405d887e124c106800e809f138c2a28133049d013628d8078809715942b48278808b0be4016c02d01550106341866b0d12059433c403989c613ac0e9403387220e740194037806e209c16e881c806f0b8c16f896a80670e441c9839b012d00b61a583470d3900a6109832480330d1c19887948023070c2298166801f15342a2820e801b12c41b240078022001c54c804d00e600cc08880070052011400c8011000e01cc069800d0052192c54c89a7054e01340688003006611442c18293001e00b40fb8a07006e09d41a08526806f010425d8187006b0d043d2402d84ee046c0498a890f0a1e0409786f28033001c039800d0c960062014c00d000e01cc325800d005a004400380730052004400380731532014409e80030066114409b820303ee281c064871f00820c3c408402d801a001c0398011003200a60fe8136803300440038a9900a201cc019845100060062006c00d13ae001c00889a700e62a64028800300661144022857300321dcc3a2875306821cfa006c9d7001a001c039800300222a64028803308a200a43bb8203027a08ac3b9873e8053001c0398a89002200340698a99054e001c039801115320144001803308a204f401485730b7d00a6008800700e62a64028813d014e00cc22881fd00ee0a2407c400d93ae001c03980111532014400181e1006611440064019927e24cc2b982d90b7d003649f85bf005215cc10080e8800f0044003800d0032000c06980d10c96160c149827703fa00b40008037151209ec01a876f088a00e201ac0a70c96000c157804b119e00d4270830b02b5012e32580030073026c3ae88cf093900de199802d8032001c30c801101a6160c14981fd001a192c068802d06b6029c04f8a8904f600e43b78445006d00e63258513055e00dc2708039061607a403e403989b6074411986350c7e04ac31740378006026c3ae833e805b006400386190022034c2c1829303fa018c01b800d0c96))) (q (q (ReplayFast.packedGroup 6 0x2a2424d800f0eed009652a817912ad008e0348257014a035200bc0b3002d008610189e08033000c0024015909e005200bc00701b1005600380da8027004c1a1803480271e34008c34d0f1d00362c78117001a000c0b889c913ae2a3c07e82eb0011003e2208000801b00340b889e50b1e045c5478003001500360fe80da801705bc00c80c2800b0014140800503fe002c0088013148e003c54f81390a42077c035817d0b02110400640118016003c00281f903fe004421f801500020bf4067854303be01ac17380170112066405e81590d7e042c05b4017800a07fc005800f002a000406781d900fe0a8a00ac00f04d6124416d8013801609940074011801e004400085208023003c1358056801f00140ff800b0022004c523800f0f8e28540a380f0802700140ff8015001606ac169801302310056008800b0356001410181ff090e004c13f827b142a0b4c04380cb023a2a72009c011001e28540164011801e00043e380050016080c0fc81ff05a6275c0088a4900f603c42fa81608023003c4eb8005001607e40ff81d505d603f42fa80f0801f002c002800f03fe2864008869b01320d3a008c1b51036161c50c814f094e0d14017400f801e002c24a81ab000a080c0ff82d3002201ac15c827f1432275c1f680610d3603040554011800a002c007849503fe0132007c3750016124424a81ab000a07fc169826b0b0e286402d869b00220754007865114920272007c0050016161c21a827f1432129c145826b03fe1254248827b002201ac00b80650d36128c170805b04c206d4128877f001e004c26782d10061004e1c783630061003e096800e8023161c21a80708017001c005800503fe03340088a1502250046002827f001600140ff84970406121c00382eb04f6285450c84a70c4a031c020400f87d2019c53a8048801700141408011001e110400580cf000a001c0ff826b04c6275c01581a301e9004600784410016126c002800704ce07fc1468095049a06c40288720801700442bf800f000a09ac26082b313ae07fc0038441092206d405f857f0982128c15c800b034a06c425281b28023099c248800f088200ec2c3800504fe00441338491001e1104003826b1432089425284a30d5a0bac3bf8013002a016402a82fb04a6009a008c4970022003c021800504ce090c24b84b5000e080c0ff8487070e09ec14582e1004209240d880c70ced008600380e50042021c01282210045004655d83ec801f001c176400580521b5c0148005002209ac0078005005200442a68497087e2794149815103360aac25880f0801f15142498115092e00042a6843f006e003c18c805d147a00cc10a8189052500de2a28493022a099a017c1df03b20194177401180521b5c00280290a9a125c0008011006e00a424b8001005e00142a68545092610fc135803903e20ae40e5800b00d603ba01cc26b000a00a424b89e50a9a0a4c0a8843f09c6013c07f403784d6001421f80290926099c18c8007092e00042a68293029e00dc15c84f1147a002c14e403780520014135804f05d500be01486d70052124c1358005092e00044fc803900ee15342a2813305d500a6002802f0052047c0834033807e27e4102402f80520014135802e80531f940198265005100ce01984ef000900ce1358033056604e2019c0290922001421f8a3b01da133c1358a1f144227942c38a19029a053c21a869b009609141c389c10063034c49e402993ca001c014800509de15fc21f80b709821dbc17684a5098a064c0d881b28053001c014857f04d6001421f84e1044900a62488005087e09ac51d8a8109960bac1338a1f1432053c252808104ad008e0118029006e202a002c005092e011a014c1c1039e031441b402390c6131c4004005808e125400282d300621f9451085870066001c0eb81ab03aa10d402f806305ca286434d8029004603e2031c58713ca288424a826b09da0e440a4822480bf288413580e7052201b2019c0730066064c1764033808e287c0a8814f0b0e2884018849504d60bb41588033031602a40428a1905d608943af805e806700c41358005008e125424885870fca01cc133806f05da0ac418c8a1f029e05341028a1905d6089425284a700be00cc03180ac80e7011c3f28a1f029e05342c389e5144200c424a800504d6098421a806f00e607d41008a1904a206d4175805b09461a6c02f8273002a08f40338135018e1462039c0470b0e10d40188491092a09ac038c1db14320bac253807c80df011c5108031092a09ac17682b1070a294c036c211143100ce040862513a612940ce8033033d019e1f48149021d00ce1b380f28063019c003803113f20bb2018c031000a019c4f28047144212542488267000e00cc01dc2b9001628643b784a700761dfa019c06107da01d4169808f014600ca033c047000a286451089e50d3601841f6893c809b1dbc50c84a701f900c63f28046800b09ac0188057000a124c24c821c800b00c413585210d1e000422082b104ca00144f28583133600ac00382a501e900c60268499092600c2026c26b009a015e24a8491058901360cb811f000200fc0c982bd04090046220826b0a36013401780110edd0146395834b0ced007611a801c8047062c0114049885204a2023c9e5008900ee02b85ed05e609f2018c26b06c100ae24d80cf05fa) (ReplayFast.packedGroup 3 0x6600d802101b5005e00d87ab0eed005600a801080270bac004400180320002003c2ed13ae036c0038003093a29240ee80170f6500464eb80110006004c3c04011802200a43bd40118682000c0084025804e1882011c0d103b6005c0ee401d85d6189400340098012000c0dd40078356001c0de801d039e06dc479401d904e06f40dc880e802f00f40fe817f01a200344cd8193014e104c20a836905da00340a88017040e02c405a80af0b720b5c09b89df1512279401182670aba057c1f4801d0049008e09b89df04ce157c0114017802e014a007c495001d009e001802680530d241a3869300061e0a013c47b03f2)) (q (ReplayFast.packedGroup 2 0x272413087b314d6008a001c011000a272400e8002801b02d400289be800726d40028003137e02d424e400b8da2001400189bf016a002a003c0050025000600084be800b006c008400193ae000400280090002187c00f40018022005c00d82eb0036003400c800f0006150c012862500021f1c0c8801b000d) (ReplayFast.packedGroup 0 0x4eb8001008a00340058005000600544da80070012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15413 : (runProg 6 (evenMask 217) (s15413,get4 s15413 0) p15413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h44 h76 h86 h88 h90 h96 h102 h104 h108 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s15413 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6726 u44 44) u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u86 Z1121 86),(R Z2477 u44 44),Z3799⟩,⟨⟨(R u65 Z225 65),Z7129,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 (R u86 Z1541 86) 96),(R u113 Z2743 113),Z4778⟩,⟨⟨(R Z510 u90 90),(R Z7441 u116 116),(R Z510 u90 90),(R Z510 u90 90)⟩,(R u40 Z1925 40),(R u127 Z3045 127),(R Z5160 u102 102)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z7843 u44 44) u108 108) u116 116),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2155,(R u127 Z3296 127),(R (R Z5547 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6851 u44 44) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1188,(R u113 Z2534 113),Z3880⟩,⟨⟨(R u86 Z281 86),Z7186,(R u86 Z281 86),(R u86 Z281 86)⟩,(R u113 (R u65 Z1701 65) 113),(R u127 Z2834 127),(R (R Z4824 u26 26) u90 90)⟩,⟨⟨(R u79 Z645 79),(R Z7510 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2016,(R (R Z3121 u108 108) u116 116),(R (R (R Z5226 u26 26) u90 90) u102 102)⟩,⟨Z964,(R Z2236 u108 108),Z3463,(R (R Z5577 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6941 u44 44) u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1286 u90 90),(R u113 Z2573 113),(R (R Z4314 u26 26) u90 90)⟩,⟨⟨Z349,(R (R Z7260 u44 44) u108 108),Z349,Z349⟩,Z1796,(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z4922 u76 76)⟩,⟨⟨Z705,(R (R (R Z7559 u44 44) u88 88) u108 108),Z705,Z705⟩,(R u40 Z2041 40),Z3200,(R Z5277 u102 102)⟩,⟨Z982,Z2345,Z3596,Z5767⟩⟩,⟨⟨⟨Z173,(R (R Z7027 u44 44) u108 108),Z173,Z173⟩,(R u96 Z1425 96),Z2665,Z4710⟩,⟨⟨(R u65 Z434 65),Z7341,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1834,Z2994,(R Z5032 u76 76)⟩,⟨⟨(R u15 Z759 15),(R Z7738 u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2113,(R u127 Z3250 127),(R (R (R Z5422 u26 26) u90 90) u102 102)⟩,⟨Z1023,Z2368,Z3697,Z5832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6752,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R u86 Z1125 86) u88 88),(R (R Z2505 u104 104) u108 108),Z3817⟩,⟨⟨(R u65 Z233 65),(R (R Z7158 u44 44) u108 108),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u63 (R u15 Z1573 15) 63),Z2767,Z4783⟩,⟨⟨(R u79 Z550 79),(R Z7465 u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1931,(R u127 Z3056 127),Z5180⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z7848 u44 44) u108 108),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,Z2180,(R u127 (R u96 Z3300 96) 127),(R (R (R Z5552 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6884,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1204 u22 22) u32 32),(R u113 Z2538 113),Z4018⟩,⟨⟨(R Z295 u102 102),(R Z7205 u88 88),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1735,(R u127 Z2846 127),Z4864⟩,⟨⟨(R u79 Z657 79),(R Z7523 u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z2027 u104 104),(R u63 Z3128 63),(R (R Z5231 u26 26) u90 90)⟩,⟨Z969,Z2295,Z3491,(R (R Z5583 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6949 u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1369,(R u113 Z2577 113),(R (R Z4406 u26 26) u90 90)⟩,⟨⟨(R u40 Z368 40),(R (R Z7283 u44 44) u108 108),(R u40 Z368 40),(R u40 Z368 40)⟩,Z1812,(R u49 Z2932 49),(R Z4934 u76 76)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z7679 u44 44) u108 108) u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u40 Z2045 40),Z3211,Z5288⟩,⟨Z986,Z2351,Z3633,Z5785⟩⟩,⟨⟨⟨Z180,(R Z7034 u116 116),Z180,Z180⟩,Z1470,Z2671,(R Z4748 u76 76)⟩,⟨⟨(R u65 Z446 65),(R (R Z7357 u44 44) u108 108),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1868 u108 108) u116 116),Z3005,(R (R Z5059 u26 26) u90 90)⟩,⟨⟨(R u15 Z765 15),(R (R Z7759 u44 44) u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2121,(R u127 Z3257 127),(R Z5464 u102 102)⟩,⟨(R u86 Z1053 86),(R Z2398 u102 102),Z3724,Z5857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6776 u116 116),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1130,(R u49 Z2524 49),Z3861⟩,⟨⟨Z244,(R (R Z7166 u44 44) u108 108),Z244,Z244⟩,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u86 Z2783 86),(R (R Z4814 u26 26) u90 90)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z7480 u44 44) u108 108) u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u40 Z1937 40),(R u127 Z3063 127),(R Z5213 u102 102)⟩,⟨(R u86 Z903 86),(R Z2186 u108 108),Z3380,(R (R (R Z5557 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6903 u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1259 u26 26),(R u49 Z2544 49),Z4194⟩,⟨⟨(R u79 Z331 79),(R (R Z7222 u44 44) u108 108),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1753,(R u127 Z2852 127),(R Z4873 u102 102)⟩,⟨⟨Z669,(R Z7529 u88 88),Z669,Z669⟩,(R u40 Z2033 40),(R u127 Z3154 127),Z5243⟩,⟨Z973,Z2328,Z3517,Z5650⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6956 u88 88) u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1389 u95 95),(R u49 Z2610 49),Z4574⟩,⟨⟨Z380,(R Z7290 u116 116),Z380,Z380⟩,Z1817,(R u113 Z2947 113),(R (R (R Z4975 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z744 79),(R Z7694 u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u40 Z2049 40),Z3218,Z5300⟩,⟨Z990,Z2359,Z3642,(R Z5795 u102 102)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z7063 u44 44) u108 108),(R Z191 u76 76),(R Z191 u76 76)⟩,(R Z1496 u95 95),(R u49 Z2707 49),Z4760⟩,⟨⟨(R u65 Z452 65),(R (R Z7388 u44 44) u108 108),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1894,(R Z3015 u90 90),(R (R Z5088 u26 26) u90 90)⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z7766 u116 116),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,Z2133,(R u63 Z3267 63),(R (R Z5518 u26 26) u90 90)⟩,⟨(R u86 Z1107 86),(R u63 (R u15 Z2417 15) 63),Z3759,Z5869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6826 u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1177 u88 88) u95 95),(R u113 Z2529 113),Z3873⟩,⟨⟨(R Z271 u22 22),Z7176,(R Z271 u22 22),(R Z271 u22 22)⟩,(R u49 (R u1 Z1675 1) 49),(R u86 Z2797 86),(R (R Z4819 u26 26) u90 90)⟩,⟨⟨(R Z590 u44 44),(R (R (R Z7496 u44 44) u88 88) u108 108),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1944,(R Z3096 u44 44),Z5219⟩,⟨Z948,(R Z2214 u44 44),Z3439,(R (R Z5564 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6922,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1277,(R u49 Z2548 49),Z4222⟩,⟨⟨(R u79 Z341 79),Z7249,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1763 u102 102),Z2872,Z4891⟩,⟨⟨Z691,(R Z7542 u88 88),Z691,Z691⟩,(R u40 Z2037 40),(R u127 Z3166 127),Z5269⟩,⟨Z977,Z2339,Z3560,(R Z5759 u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6993,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1394,(R u113 Z2635 113),(R Z4608 u102 102)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z7315 u44 44) u88 88) u108 108),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R u40 Z1824 40),Z2961,(R Z5017 u76 76)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2107,(R u63 Z3232 63),Z5310⟩,⟨(R (R Z1018 u88 88) u116 116),Z2363,Z3663,(R Z5810 u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7084 u88 88),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1510,(R u113 Z2732 113),Z4772⟩,⟨⟨Z472,(R Z7395 u116 116),Z472,Z472⟩,(R Z1919 u102 102),(R u63 Z3024 63),(R (R Z5108 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z7834 u44 44) u108 108) u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2144,(R u127 Z3292 127),(R (R Z5529 u26 26) u90 90)⟩,⟨(R u86 Z1111 86),(R u127 (R u79 Z2443 79) 127),Z3765,(R (R Z6676 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6731,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u86 Z1122 86),(R (R Z2501 u104 104) u108 108),Z3800⟩,⟨⟨(R u65 Z226 65),(R (R Z7132 u44 44) u108 108),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1542 96),(R u113 Z2745 113),Z4780⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z7445,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R u40 Z1926 40),(R u127 Z3049 127),(R Z5162 u102 102)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7845 u44 44) u108 108),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2156,(R u127 (R u96 Z3297 96) 127),(R (R Z5548 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6853 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1189,(R u113 Z2535 113),Z3881⟩,⟨⟨Z284,Z7192,Z284,Z284⟩,(R u113 (R u65 Z1704 65) 113),(R u127 Z2837 127),(R (R Z4825 u26 26) u90 90)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z7517 u44 44) u88 88) u108 108),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2022,(R (R Z3122 u108 108) u116 116),(R (R Z5227 u26 26) u90 90)⟩,⟨Z965,(R Z2238 u108 108),Z3465,(R (R Z5578 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6943 u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1341,(R u113 Z2574 113),Z4358⟩,⟨⟨Z353,(R (R Z7267 u44 44) u108 108),Z353,Z353⟩,Z1797,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z4923 u26 26) u76 76) u90 90)⟩,⟨⟨Z711,(R (R (R Z7560 u44 44) u88 88) u108 108),Z711,Z711⟩,(R u40 Z2042 40),Z3201,(R Z5281 u102 102)⟩,⟨Z983,Z2347,Z3613,Z5773⟩⟩,⟨⟨⟨Z174,(R (R (R Z7028 u44 44) u108 108) u116 116),Z174,Z174⟩,(R u96 Z1427 96),Z2666,(R Z4734 u76 76)⟩,⟨⟨(R u65 Z437 65),(R (R Z7348 u44 44) u108 108),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u40 Z1837 40),Z2997,(R Z5033 u76 76)⟩,⟨⟨(R u15 Z760 15),(R (R Z7743 u44 44) u108 108),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2115,(R u127 Z3251 127),(R (R Z5427 u26 26) u90 90)⟩,⟨(R Z1046 u22 22),Z2377,Z3716,Z5833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6759 u44 44) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u86 Z1126 86) u88 88),(R u49 Z2510 49),Z3854⟩,⟨⟨(R u65 Z237 65),(R (R Z7163 u44 44) u108 108),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1644 96),(R Z2776 u22 22),(R (R Z4799 u26 26) u90 90)⟩,⟨⟨(R u79 Z551 79),(R (R Z7474 u44 44) u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1934,(R u127 Z3057 127),Z5186⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z7849 u116 116),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,(R Z2183 u108 108),Z3320,(R (R (R Z5554 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6887 u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1205 u22 22),(R u113 Z2540 113),Z4034⟩,⟨⟨(R u15 Z308 15),(R (R (R Z7210 u44 44) u88 88) u108 108),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1736,(R u127 Z2847 127),Z4865⟩,⟨⟨(R u79 Z658 79),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z2028 u104 104),(R u63 Z3140 63),(R (R Z5232 u26 26) u90 90)⟩,⟨Z970,Z2317,Z3495,(R (R Z5584 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6951 u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1375,(R Z2593 u116 116),(R (R Z4409 u26 26) u90 90)⟩,⟨⟨(R u40 Z369 40),(R (R (R Z7284 u44 44) u108 108) u116 116),(R u40 Z369 40),(R u40 Z369 40)⟩,Z1813,(R u113 Z2940 113),(R (R (R Z4952 u26 26) u76 76) u90 90)⟩,⟨⟨(R u15 Z741 15),(R (R Z7680 u44 44) u108 108),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u40 Z2046 40),Z3212,Z5289⟩,⟨Z987,Z2352,Z3635,(R Z5792 u102 102)⟩⟩,⟨⟨⟨Z183,(R Z7035 u116 116),Z183,Z183⟩,Z1471,Z2673,Z4751⟩,⟨⟨(R u65 Z447 65),(R Z7359 u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),Z3008,Z5063⟩,⟨⟨(R u79 Z786 79),(R (R (R Z7760 u44 44) u108 108) u116 116),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2122,(R u127 Z3260 127),(R Z5478 u102 102)⟩,⟨(R u86 Z1057 86),(R Z2399 u102 102),Z3735,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6794 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1167,(R u113 Z2525 113),Z3863⟩,⟨⟨Z247,(R Z7170 u116 116),Z247,Z247⟩,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u86 Z2788 86),(R (R Z4816 u26 26) u90 90)⟩,⟨⟨(R Z562 u76 76),(R (R Z7482 u44 44) u108 108),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u40 Z1939 40),Z3071,Z5215⟩,⟨(R Z914 u90 90),(R Z2188 u108 108),Z3432,(R (R (R Z5558 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6907,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1260 u26 26),(R u49 Z2545 49),(R (R Z4198 u26 26) u90 90)⟩,⟨⟨(R u79 Z334 79),(R (R Z7233 u44 44) u108 108),(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1759 u102 102),Z2855,(R Z4874 u102 102)⟩,⟨⟨Z688,(R (R (R Z7534 u44 44) u88 88) u108 108),Z688,Z688⟩,(R u40 Z2034 40),(R u127 Z3162 127),Z5244⟩,⟨Z974,Z2329,Z3546,(R Z5753 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6957 u88 88),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1390 u95 95),(R u113 Z2632 113),Z4576⟩,⟨⟨Z390,(R (R Z7302 u44 44) u108 108),Z390,Z390⟩,Z1818,(R u113 Z2953 113),(R (R (R Z4976 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z746 79),(R Z7709 u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u40 Z2050 40),Z3220,Z5307⟩,⟨Z999,Z2360,Z3644,(R Z5799 u102 102)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z7072,(R Z192 u76 76),(R Z192 u76 76)⟩,(R Z1497 u95 95),(R u49 Z2719 49),Z4764⟩,⟨⟨Z455,(R (R (R Z7389 u44 44) u108 108) u116 116),Z455,Z455⟩,Z1911,(R Z3016 u90 90),(R (R Z5105 u26 26) u90 90)⟩,⟨⟨(R u79 Z793 79),(R (R (R Z7788 u44 44) u108 108) u116 116),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2135,(R u63 Z3269 63),(R (R Z5522 u26 26) u90 90)⟩,⟨(R u86 Z1108 86),(R u63 (R u15 Z2420 15) 63),Z3760,Z5870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6839,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1179 u88 88) u95 95),(R u113 Z2530 113),Z3874⟩,⟨⟨(R Z273 u22 22),Z7178,(R Z273 u22 22),(R Z273 u22 22)⟩,(R u49 (R u1 Z1678 1) 49),(R Z2800 u102 102),(R (R Z4820 u26 26) u90 90)⟩,⟨⟨Z618,(R Z7502 u88 88),Z618,Z618⟩,Z1977,Z3101,(R (R Z5222 u26 26) u90 90)⟩,⟨Z950,Z2229,Z3451,(R (R Z5568 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6927 u44 44) u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1280,(R u49 Z2550 49),Z4238⟩,⟨⟨(R u79 Z343 79),(R (R Z7252 u44 44) u108 108),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1765,(R u40 Z2875 40),Z4898⟩,⟨⟨Z694,(R Z7544 u88 88),Z694,Z694⟩,(R u40 Z2038 40),Z3175,Z5270⟩,⟨Z979,Z2340,Z3572,(R Z5760 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6996 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1403,(R u113 Z2636 113),Z4634⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z7317 u88 88) u116 116),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R u40 Z1825 40),Z2965,(R Z5018 u76 76)⟩,⟨⟨(R u79 Z755 79),(R (R Z7726 u44 44) u108 108),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2108,(R u63 Z3247 63),Z5311⟩,⟨(R (R Z1019 u88 88) u116 116),Z2364,Z3690,(R Z5811 u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u96 (R u86 Z1528 86) 96),(R u113 Z2733 113),(R Z4775 u102 102)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z7396 u116 116),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,(R Z1920 u102 102),(R u63 Z3025 63),(R (R Z5111 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7835 u44 44) u108 108),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2145,(R u127 Z3293 127),(R (R (R Z5542 u26 26) u90 90) u102 102)⟩,⟨(R u86 Z1112 86),(R u127 (R u79 Z2446 79) 127),Z3793,(R (R Z6684 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6748,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u86 Z1123 86) u88 88),(R (R Z2502 u104 104) u108 108),Z3810⟩,⟨⟨(R u65 Z227 65),(R Z7134 u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u63 (R u15 Z1569 15) 63),Z2750,Z4781⟩,⟨⟨(R u15 Z518 15),(R (R Z7448 u44 44) u108 108),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u40 Z1927 40),(R u127 Z3050 127),(R Z5164 u102 102)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z7846 u44 44) u108 108) u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2171,(R u127 Z3298 127),(R (R Z5550 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6874 u44 44) u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1192,(R u113 Z2536 113),Z3885⟩,⟨⟨(R u86 Z285 86),(R (R Z7197 u44 44) u108 108),(R u86 Z285 86),(R u86 Z285 86)⟩,(R u113 (R u65 Z1705 65) 113),(R u127 Z2840 127),(R Z4859 u102 102)⟩,⟨⟨(R u79 Z647 79),(R Z7518 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2024 u104 104),(R (R Z3123 u108 108) u116 116),(R (R Z5228 u26 26) u90 90)⟩,⟨Z966,(R Z2240 u108 108),Z3488,(R (R Z5581 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6947 u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1364,(R u113 Z2575 113),(R (R Z4384 u26 26) u90 90)⟩,⟨⟨Z365,Z7270,Z365,Z365⟩,Z1799,(R u49 Z2920 49),(R Z4927 u76 76)⟩,⟨⟨Z714,(R (R Z7647 u44 44) u108 108),Z714,Z714⟩,(R u40 Z2043 40),Z3208,(R Z5282 u102 102)⟩,⟨Z984,Z2348,Z3620,Z5779⟩⟩,⟨⟨⟨Z177,(R (R Z7029 u44 44) u108 108),Z177,Z177⟩,(R u96 Z1438 96),Z2667,(R (R (R Z4737 u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z440 65),(R Z7350 u116 116),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1848,Z3002,(R Z5044 u76 76)⟩,⟨⟨(R u15 Z762 15),(R Z7745 u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2116,(R u127 Z3253 127),(R (R Z5428 u26 26) u90 90)⟩,⟨(R u86 Z1051 86),Z2386,Z3718,Z5834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6761 u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R u86 Z1128 86) u88 88),(R u49 Z2514 49),Z3858⟩,⟨⟨(R u65 Z238 65),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1645 96),(R Z2777 u22 22),(R Z4804 u102 102)⟩,⟨⟨(R u79 Z555 79),(R Z7476 u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u40 Z1935 40),(R u127 Z3061 127),Z5187⟩,⟨⟨(R Z887 u22 22),(R Z7852 u116 116),(R Z887 u22 22),(R Z887 u22 22)⟩,(R Z2184 u108 108),Z3322,(R (R (R Z5555 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6896 u44 44) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1208 u22 22) u32 32),Z2541,Z4038⟩,⟨⟨(R u15 Z320 15),(R Z7211 u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1737,(R u127 Z2849 127),(R Z4868 u102 102)⟩,⟨⟨(R u79 Z659 79),(R Z7527 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u40 Z2031 40),(R u127 Z3151 127),(R (R Z5234 u26 26) u90 90)⟩,⟨Z971,Z2318,Z3496,(R (R Z5585 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1376,(R u49 Z2597 49),(R (R Z4410 u26 26) u90 90)⟩,⟨⟨(R u40 Z372 40),(R (R Z7285 u44 44) u108 108),(R u40 Z372 40),(R u40 Z372 40)⟩,Z1814,(R u113 Z2943 113),(R Z4962 u76 76)⟩,⟨⟨(R u79 Z742 79),(R Z7685 u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u40 Z2047 40),Z3214,Z5294⟩,⟨Z988,Z2356,Z3639,(R Z5793 u102 102)⟩⟩,⟨⟨⟨Z186,(R (R Z7048 u44 44) u108 108),Z186,Z186⟩,(R Z1494 u95 95),Z2700,(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R u65 Z449 65),Z7360,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z3013 u90 90),Z5069⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z7761 u44 44) u108 108),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,Z2125,(R u127 (R Z3263 u95 95) 127),(R (R Z5511 u26 26) u90 90)⟩,⟨(R u86 Z1058 86),(R Z2400 u102 102),Z3756,Z5860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1168,(R u113 Z2526 113),Z3866⟩,⟨⟨Z262,(R Z7171 u116 116),Z262,Z262⟩,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u86 Z2792 86),(R (R (R Z4817 u26 26) u90 90) u102 102)⟩,⟨⟨(R Z587 u44 44),(R Z7486 u116 116),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u40 Z1940 40),Z3086,Z5216⟩,⟨Z917,Z2189,Z3434,(R (R Z5562 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6912 u44 44) u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1273,(R u49 Z2546 49),Z4206⟩,⟨⟨(R u79 Z335 79),(R Z7235 u116 116),(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1760 u102 102),Z2859,Z4879⟩,⟨⟨Z689,(R (R Z7536 u88 88) u116 116),Z689,Z689⟩,(R u40 Z2035 40),(R u127 Z3163 127),Z5255⟩,⟨Z975,Z2330,Z3547,(R Z5757 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6977 u44 44) u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1392 u95 95),(R u113 Z2633 113),(R Z4590 u102 102)⟩,⟨⟨(R Z400 u88 88),(R Z7304 u116 116),(R Z400 u88 88),(R Z400 u88 88)⟩,(R u40 Z1819 40),(R u113 Z2956 113),(R (R Z5012 u76 76) u102 102)⟩,⟨⟨(R u79 Z747 79),(R Z7720 u116 116),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u40 Z2053 40),Z3221,Z5308⟩,⟨Z1004,Z2361,Z3645,(R Z5804 u102 102)⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z7077 u44 44) u108 108),(R Z193 u76 76),(R Z193 u76 76)⟩,(R Z1499 u95 95),(R u113 Z2727 113),Z4765⟩,⟨⟨Z459,(R (R Z7390 u44 44) u108 108),Z459,Z459⟩,Z1913,(R Z3017 u90 90),(R (R (R Z5106 u26 26) u90 90) u102 102)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z7810 u44 44) u108 108),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,Z2136,(R u63 Z3270 63),(R (R Z5524 u26 26) u90 90)⟩,⟨(R u86 Z1109 86),(R u63 (R u15 Z2421 15) 63),Z3763,(R (R Z6084 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6843 u44 44) u108 108),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1180 u88 88) u95 95),(R u113 Z2531 113),Z3875⟩,⟨⟨Z275,(R (R Z7183 u44 44) u108 108),Z275,Z275⟩,(R u49 (R u1 Z1679 1) 49),Z2806,(R (R Z4822 u26 26) u90 90)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u15 Z621 15),(R u15 Z621 15)⟩,(R u40 Z1978 40),Z3110,(R (R Z5223 u26 26) u90 90)⟩,⟨Z960,Z2230,Z3452,(R (R Z5569 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6929 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1282 u90 90),(R u49 Z2551 49),Z4242⟩,⟨⟨(R u79 Z344 79),(R Z7254 u116 116),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1770,(R u40 Z2878 40),Z4899⟩,⟨⟨Z695,(R (R (R Z7557 u44 44) u88 88) u108 108),Z695,Z695⟩,(R u40 Z2039 40),Z3195,Z5273⟩,⟨Z980,Z2342,Z3575,Z5764⟩⟩,⟨⟨⟨Z141,(R Z6998 u116 116),Z141,Z141⟩,Z1404,Z2661,Z4636⟩,⟨⟨Z406,(R (R Z7338 u44 44) u108 108),Z406,Z406⟩,(R u40 Z1830 40),Z2977,(R (R Z5021 u76 76) u102 102)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z7730 u116 116),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,Z2110,(R u127 Z3248 127),(R (R Z5418 u26 26) u90 90)⟩,⟨(R (R Z1021 u88 88) u116 116),Z2366,Z3691,(R Z5812 u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7091 u88 88),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1536,(R u113 Z2738 113),Z4776⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z7406 u44 44) u88 88) u108 108),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R Z1922 u102 102),(R u63 Z3036 63),(R (R Z5112 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7836 u44 44) u108 108),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2146,(R u127 (R u96 Z3294 96) 127),(R (R Z5543 u26 26) u90 90)⟩,⟨(R u86 Z1119 86),(R u127 (R u79 Z2447 79) 127),Z3794,Z6713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6750 u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R u86 Z1124 86) u88 88),(R Z2504 u104 104),Z3813⟩,⟨⟨(R u65 Z232 65),Z7135,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u63 (R u15 Z1572 15) 63),Z2753,Z4782⟩,⟨⟨(R u15 Z519 15),(R Z7450 u116 116),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u40 Z1928 40),(R u127 Z3051 127),Z5169⟩,⟨⟨Z864,(R (R (R Z7847 u44 44) u108 108) u116 116),Z864,Z864⟩,Z2179,(R u127 (R u96 Z3299 96) 127),(R (R (R Z5551 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z6875 u44 44) u108 108) u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1201,(R u113 Z2537 113),(R (R Z3994 u26 26) u90 90)⟩,⟨⟨(R u86 Z287 86),(R Z7203 u88 88),(R u86 Z287 86),(R u86 Z287 86)⟩,Z1733,(R u127 Z2841 127),Z4860⟩,⟨⟨(R u79 Z656 79),(R Z7522 u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z2025 u104 104),(R u63 Z3125 63),(R (R Z5229 u26 26) u90 90)⟩,⟨Z967,Z2241,Z3489,(R (R Z5582 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6948 u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1366,(R u113 Z2576 113),(R (R (R Z4386 u26 26) u90 90) u102 102)⟩,⟨⟨(R u40 Z366 40),(R (R Z7278 u44 44) u108 108),(R u40 Z366 40),(R u40 Z366 40)⟩,Z1800,(R u49 Z2921 49),(R Z4933 u76 76)⟩,⟨⟨Z717,(R Z7675 u116 116),Z717,Z717⟩,(R u40 Z2044 40),Z3210,(R Z5283 u102 102)⟩,⟨Z985,Z2350,Z3632,Z5783⟩⟩,⟨⟨⟨Z179,(R (R Z7030 u44 44) u108 108),Z179,Z179⟩,(R (R Z1444 u76 76) u90 90),Z2670,(R Z4747 u76 76)⟩,⟨⟨(R u65 Z441 65),Z7354,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1865 u104 104) u108 108) u116 116),Z3003,(R Z5051 u76 76)⟩,⟨⟨(R u15 Z763 15),(R (R Z7754 u44 44) u108 108),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2119,(R u127 Z3254 127),(R (R Z5430 u26 26) u90 90)⟩,⟨(R u86 Z1052 86),Z2390,Z3719,Z5835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6774 u44 44) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,(R u49 Z2518 49),Z3860⟩,⟨⟨(R u65 Z239 65),(R (R Z7165 u44 44) u108 108),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R Z2779 u22 22),(R (R Z4813 u26 26) u90 90)⟩,⟨⟨(R u79 Z556 79),(R (R Z7479 u44 44) u108 108),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u40 Z1936 40),(R u127 Z3062 127),(R (R Z5208 u26 26) u90 90)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z2185 u108 108),Z3357,(R (R (R Z5556 u26 26) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6901,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1235,(R u49 Z2542 49),Z4122⟩,⟨⟨(R u79 Z328 79),(R (R Z7212 u88 88) u116 116),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1752,(R u127 Z2850 127),(R Z4872 u102 102)⟩,⟨⟨(R u79 Z660 79),(R (R Z7528 u88 88) u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u40 Z2032 40),(R u127 Z3152 127),Z5241⟩,⟨Z972,Z2326,Z3498,Z5640⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6955 u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1388 u95 95),(R u49 Z2598 49),(R (R Z4411 u26 26) u90 90)⟩,⟨⟨(R u40 Z373 40),(R (R Z7286 u44 44) u108 108),(R u40 Z373 40),(R u40 Z373 40)⟩,Z1815,(R u113 Z2946 113),(R (R (R Z4966 u26 26) u76 76) u90 90)⟩,⟨⟨(R u79 Z743 79),(R (R Z7692 u44 44) u108 108),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u40 Z2048 40),Z3217,Z5299⟩,⟨Z989,Z2358,Z3641,(R Z5794 u102 102)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z7058,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1495 u95 95),(R u49 Z2706 49),(R Z4759 u102 102)⟩,⟨⟨(R u65 Z450 65),(R (R Z7383 u44 44) u108 108),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1871,(R Z3014 u90 90),Z5070⟩,⟨⟨(R u79 Z788 79),(R (R Z7762 u44 44) u108 108),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2128,(R u63 Z3265 63),(R (R Z5517 u26 26) u90 90)⟩,⟨Z1075,(R u63 (R u15 Z2411 15) 63),Z3758,Z5863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6803 u88 88) u116 116),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1176 u88 88) u95 95),(R u113 Z2527 113),Z3868⟩,⟨⟨(R Z270 u22 22),(R Z7174 u88 88),(R Z270 u22 22),(R Z270 u22 22)⟩,(R u49 (R u1 Z1669 1) 49),(R u86 Z2794 86),(R (R Z4818 u26 26) u90 90)⟩,⟨⟨(R Z588 u44 44),(R Z7487 u116 116),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1943,(R Z3094 u44 44),Z5218⟩,⟨Z940,(R Z2211 u44 44),Z3437,(R (R Z5563 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6914 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1274,(R u49 Z2547 49),(R Z4218 u102 102)⟩,⟨⟨(R u79 Z340 79),(R Z7245 u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1761 u102 102),(R u40 Z2871 40),Z4881⟩,⟨⟨Z690,(R (R (R Z7541 u44 44) u88 88) u108 108),Z690,Z690⟩,(R u40 Z2036 40),(R u127 Z3164 127),(R Z5268 u102 102)⟩,⟨Z976,Z2331,Z3553,(R Z5758 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6989 u116 116),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1393 u95 95),(R u113 Z2634 113),(R Z4606 u102 102)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z7308 u88 88),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,Z1822,(R u113 Z2958 113),(R Z5013 u76 76)⟩,⟨⟨(R u79 Z748 79),(R (R Z7723 u44 44) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2083,Z3223,Z5309⟩,⟨Z1010,Z2362,Z3649,(R Z5807 u102 102)⟩⟩,⟨⟨⟨Z194,Z7080,Z194,Z194⟩,Z1500,(R u113 Z2731 113),(R (R Z4770 u26 26) u90 90)⟩,⟨⟨Z460,(R (R Z7391 u44 44) u108 108),Z460,Z460⟩,(R Z1918 u102 102),Z3018,(R (R Z5107 u26 26) u90 90)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7815 u116 116),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2141,(R u127 Z3291 127),(R (R Z5528 u26 26) u90 90)⟩,⟨(R u86 Z1110 86),(R u127 (R u79 Z2437 79) 127),Z3764,(R (R Z6612 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6845 u116 116),Z35,Z35⟩,(R Z1181 u95 95),(R u113 Z2532 113),Z3879⟩,⟨⟨(R u86 Z276 86),(R Z7185 u116 116),(R u86 Z276 86),(R u86 Z276 86)⟩,(R u113 (R u65 Z1695 65) 113),(R u63 Z2824 63),(R (R Z4823 u26 26) u90 90)⟩,⟨⟨(R u15 Z622 15),(R (R Z7509 u88 88) u116 116),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2015,(R (R Z3118 u108 108) u116 116),(R (R Z5225 u26 26) u90 90)⟩,⟨Z961,Z2235,Z3458,(R (R Z5574 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6936,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1285 u90 90),(R u113 Z2572 113),Z4250⟩,⟨⟨(R u79 Z346 79),Z7255,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1788,(R (R (R Z2908 u88 88) u104 104) u116 116),Z4901⟩,⟨⟨Z702,(R (R (R (R Z7558 u44 44) u88 88) u108 108) u116 116),Z702,Z702⟩,(R u40 Z2040 40),Z3196,Z5274⟩,⟨Z981,Z2344,Z3589,Z5765⟩⟩,⟨⟨⟨Z164,(R (R Z7022 u44 44) u108 108),Z164,Z164⟩,Z1414,Z2664,Z4638⟩,⟨⟨(R u1 Z414 1),(R Z7340 u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u40 Z1831 40),Z2992,(R (R Z5026 u76 76) u102 102)⟩,⟨⟨Z758,(R (R Z7736 u44 44) u108 108),Z758,Z758⟩,Z2112,(R u127 Z3249 127),(R (R Z5419 u26 26) u90 90)⟩,⟨(R (R Z1022 u88 88) u116 116),Z2367,Z3694,(R Z5814 u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7123 u44 44) u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 (R u86 Z1540 86) 96),(R u113 Z2739 113),Z4777⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z7429 u44 44) u108 108),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,Z1923,(R u63 Z3037 63),Z5153⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z7840 u116 116),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2153,(R u127 Z3295 127),(R (R Z5544 u26 26) u90 90)⟩,⟨(R u86 Z1120 86),Z2454,Z3795,Z6714⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15413 ok15413)
