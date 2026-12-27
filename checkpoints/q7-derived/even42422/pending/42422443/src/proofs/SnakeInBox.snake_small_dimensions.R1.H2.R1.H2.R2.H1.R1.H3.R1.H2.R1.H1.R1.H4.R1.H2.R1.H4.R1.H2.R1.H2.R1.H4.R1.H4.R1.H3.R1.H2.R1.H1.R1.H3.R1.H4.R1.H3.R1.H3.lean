import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s33372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 7305712387385840779306) (lf 57349)) (node (lf 1564833) (lf 7822284257551779889168) (lf 1564833) (lf 1564833)) (node (lf 7047094281) (lf 119861129461846) (lf 7047094281) (lf 7047094281)) (node (lf 7584211047) (lf 7305577260705321746440) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624254603) (lf 3490135) (lf 1062963868517138480) (lf 13624254603)) (node (lf 1941675) (lf 138548666662936) (lf 1941675) (lf 1941675)) (node (lf 8929206034056162730178) (lf 1098953083654496264) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724918087124272316500) (lf 7453376393276635529224) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422724115) (lf 878285499884830736) (lf 8707755016679445807160) (lf 3422724115)) (node (lf 31339772796951) (lf 9150666010240467468316) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439131) (lf 860290894329774122) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 9002956940865608237068) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393365) (lf 1135014320695902262) (lf 8117513257211776352326) (lf 12416393365)) (node (lf 139100906021021) (lf 9298239972726016966702) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 1062954528037240892) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 9002893894868871446548) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 9002893906963499352106) (lf 1409359877)) (node (lf 1319069) (lf 8043744265628499492880) (lf 1319069) (lf 1319069)) (node (lf 8634058124478159274122) (lf 9298276019115222040654) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 7231889363602151653384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720907) (lf 3195235) (lf 8560136024794692288562) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 819740897712603164) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262509879364) (lf 936825694683004940) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986798647) (lf 8560280116893024223240) (lf 7986798647) (lf 7986798647))) (node (node (lf 46730922074131) (lf 878301993096364056) (lf 7674728343549600366652) (lf 46730922074131)) (node (lf 66524816023607) (lf 1116992771199516712) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 107764957872176) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245805) (lf 7453250299084138692628) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 16644595832) (lf 8560280157574954451026) (lf 12550627467)) (node (lf 1564859) (lf 8043744286519220420662) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 1098986069003329604) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178765) (lf 9002947938064399990804) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 882806686598234160) (lf 11208417415)) (node (lf 100617059360903) (lf 864774695634141208) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717199) (lf 105015709261880) (lf 131405532717199) (lf 131405532717199)) (node (lf 141303419347177) (lf 6936777487219280986120) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222795) (lf 3457393) (lf 8560199075189475590194) (lf 11745222795)) (node (lf 11216124835161333628944) (lf 9297942725255005323292) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 121510330671253) (lf 846758100181942292) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077753) (lf 7231871351402665394188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 954870333855924252) (lf 8707908141265799938108) (lf 1237015)) (node (lf 1116998273120780440) (lf 14630469672) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1135028616763703452) (lf 134153237332016) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872510601273245884) (lf 1062930883168043028) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 86322065875085) (lf 83572547584016) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 8043744288718243676218) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 1044949469739343952) (lf 7449976939) (lf 7449976939)) (node (lf 3375385) (lf 1098969576328527910) (lf 3375385) (lf 3375385)))) (node (node (node (lf 83572548509830) (lf 3490127) (lf 891820483057057840) (lf 83572548509830)) (node (lf 57727649128457) (lf 7084387477402337886232) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174948497) (lf 860290892048072712) (lf 16174948497) (lf 16174948497)) (node (lf 16443662547) (lf 9002839845076273135624) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849055752) (lf 3539321) (lf 8117414170323392626744) (lf 82209907429036952849055752)) (node (lf 16443220147) (lf 9150449837458353291292) (lf 16443220147) (lf 16443220147)) (node (lf 14430150809) (lf 860290894061338662) (lf 14430150809) (lf 14430150809)) (node (lf 141303956185273) (lf 8707691942095406694412) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31337759301641) (lf 878307492130979886) (lf 8117513256112264724548) (lf 31337759301641)) (node (lf 9224227824150619963546) (lf 7822257252446690033710) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 990896933730746424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 8560117993903508357140) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939724) (lf 954842291477217296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007486173319) (lf 9298113881832055013440) (lf 127007486173319) (lf 127007486173319)) (node (lf 1941613) (lf 6567671468958578475016) (lf 1941613) (lf 1941613)) (node (lf 3227943) (lf 8560172046994641551398) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 7674674290458467172394) (lf 155655)) (node (lf 1237135) (lf 113259361976336) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 136354072559706) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 8117233999950018412552) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624369291) (lf 3440987) (lf 1062964968028782640) (lf 13624369291)) (node (lf 1941645) (lf 9150512885654113337368) (lf 1941645) (lf 1941645)) (node (lf 8929206034056095482002) (lf 747674510333100044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114419) (lf 8560181037701221892104) (lf 16712114419) (lf 16712114419))) (node (node (lf 10134659219) (lf 878301992559493136) (lf 8560226100085774745656) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 837765192095219752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 909820589593149482) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 9003056020057410568204) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416393353) (lf 1080971125435793466) (lf 8560280150977884684358) (lf 12416393353)) (node (lf 16980123837) (lf 105565330604086) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 909834889686761540) (lf 6912794663) (lf 6912794663)) (node (lf 3162371) (lf 8117459186528457113620) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 8707908131370195288106) (lf 4630683653)) (node (lf 12953329809) (lf 9150666003643397701648) (lf 12953329809) (lf 12953329809)) (node (lf 61028197556295) (lf 9150566961834990714964) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722695729) (lf 9002776794681489833992) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85771571798154) (lf 3342691) (lf 7453367409167124955186) (lf 85771571798154)) (node (lf 35737416622121) (lf 927827290380107804) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416787) (lf 1044912086343999500) (lf 16443416787) (lf 16443416787)) (node (lf 16712130775) (lf 9003074032256896827400) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182728842672787832836) (lf 927848735823216664) (lf 8707746011679214305340) (lf 10182728842672787832836)) (node (lf 35737953443865) (lf 1080966172666970152) (lf 35737953443865) (lf 35737953443865)) (node (lf 1567320846287716380) (lf 111063492804656) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224719085) (lf 8560054943508725055508) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 1080977173353726030) (lf 9003074085033454960744) (lf 1286173)) (node (lf 35738222010417) (lf 7600923351756606799930) (lf 35738222010417) (lf 35738222010417)) (node (lf 8121098345) (lf 990900776048754758) (lf 8121098345) (lf 8121098345)) (node (lf 3293453) (lf 8560280123490093989908) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3375433) (lf 945857082320945200) (lf 1122313)) (node (lf 126456052433063) (lf 1080947480969150488) (lf 126456052433063) (lf 126456052433063)) (node (lf 1071971074416656526) (lf 127556167467103) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 9445818464107210014928) (lf 8560090965708674318344) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13892968591) (lf 3178869) (lf 9002956961756329164850) (lf 13892968591)) (node (lf 12550856883) (lf 8043600157037493141532) (lf 12550856883) (lf 12550856883)) (node (lf 12617996332616565440534) (lf 909808494965243924) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259417144) (lf 882782497342357516) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268893331) (lf 107214061027368) (lf 7748524331441874059332) (lf 10268893331)) (node (lf 67624059232307) (lf 981897974504865832) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810641) (lf 882803389875388466) (lf 1810641) (lf 1810641)) (node (lf 1007727) (lf 7305712375291212873748) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230797) (lf 702640709391581200) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 113262583201856) (lf 1630403) (lf 1630403)) (node (lf 7449960523) (lf 1044950569250971730) (lf 7449960523) (lf 7449960523)) (node (lf 3490073) (lf 6936804525309719674918) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10201727113) (lf 3195219) (lf 990899676335603760) (lf 10201727113)) (node (lf 1400875) (lf 7600923333064909127704) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 891817738707189768) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 8117414143935113560072) (lf 16846315731) (lf 16846315731))) (node (node (lf 88520417976457) (lf 3391869) (lf 7305793459875714990136) (lf 88520417976457)) (node (lf 1548473) (lf 117658213859356) (lf 1548473) (lf 1548473)) (node (lf 2040021) (lf 909818390569893926) (lf 2040021) (lf 2040021)) (node (lf 2056315) (lf 8560136003903971360780) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598996) (lf 963877534318641198) (lf 8560280149878373056580) (lf 10330428900450345598996)) (node (lf 68723839311931) (lf 7822284274044454305838) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 1062950674377728056) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 7453331363877431509012) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 7084333429808762830864) (lf 270351) (lf 270351)) (node (lf 1035941177349128326) (lf 9298276011418640646208) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314408036) (lf 7305541231908302716936) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457321) (lf 9002902911963730853926) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 8117414162626811232298) (lf 1138823)) (node (lf 2214830097) (lf 131951059927056) (lf 2214830097) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 138555109113976) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 747672308155727880) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559947) (lf 3178845) (lf 1098999263142838320) (lf 15944059559947)) (node (lf 26941189349415) (lf 9298113859841822457880) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995624981) (lf 860285394758287372) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980582645) (lf 8707773004689676255240) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013723795) (lf 927848735286345744) (lf 9002956965054864048184) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1080959575597105192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126020867820241098) (lf 1044928579018416170) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68727329366109) (lf 7231871355800711905300) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 13087801408) (lf 9003074066341757288518) (lf 6107144219)) (node (lf 16980091037) (lf 9298023804341949300790) (lf 16980091037) (lf 16980091037)) (node (lf 15638257831) (lf 945863680263340100) (lf 15638257831) (lf 15638257831)) (node (lf 3260675) (lf 7674755343157132083220) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 882803388063301680) (lf 4764852231)) (node (lf 352291) (lf 6862891440528599253016) (lf 352291) (lf 352291)) (node (lf 114912858300615) (lf 9150666044325327929434) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225898279995991999184944) (lf 882780298319101960) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3154255887) (lf 3178861) (lf 8560172053591711318066) (lf 3154255887)) (node (lf 62126769446959) (lf 1134992876326158364) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470319253) (lf 860278798225293332) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781975) (lf 6789068428839538032652) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046451145187332) (lf 1116999920173121560) (lf 8117459208518689669180) (lf 10182981046451145187332)) (node (lf 12953526455) (lf 954868679756480552) (lf 12953526455) (lf 12953526455)) (node (lf 16980353243) (lf 115455096930352) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527069) (lf 846758097833033748) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537319477269) (lf 1117009268907638868) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115557171361) (lf 9298023806540972556346) (lf 106115557171361) (lf 106115557171361)) (node (lf 108807751488355205487820840) (lf 1098987168514957382) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457297) (lf 9003074038853966594068) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1677795335) (lf 3162443) (lf 1098979471933243440) (lf 1677795335)) (node (lf 31339370061863) (lf 9297942723055982067736) (lf 31339370061863) (lf 31339370061863)) (node (lf 7583965263) (lf 860278797419986952) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731804368) (lf 7231952413996934955016) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 26939175837705) (lf 3342709) (lf 8707908135768241799218) (lf 26939175837705)) (node (lf 16308986035) (lf 7822257242551085383708) (lf 16308986035) (lf 16308986035)) (node (lf 16577650899) (lf 1044916484390510612) (lf 16577650899) (lf 16577650899)) (node (lf 16712130793) (lf 7231925394598193938444) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282159251) (lf 1597480) (lf 9002902928456405270596) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 1135023662652096552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1712289) (lf 1044932977064927282) (lf 1712289) (lf 1712289)) (node (lf 115457138689183988937637950) (lf 8117369114535909539860) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682645) (lf 7822122127965194256400) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940565910645915652) (lf 131954281152576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 1098999263142838335) (lf 15906726091) (lf 15906726091)) (node (lf 3440925) (lf 8117396146029278461990) (lf 3440925) (lf 3440925)))) (node (node (node (lf 5033271307) (lf 3342675) (lf 936857579513495600) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 9150449835259330035736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020455122562727954) (lf 945830694914506760) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))) (node (node (lf 720655664502898824) (lf 3539325) (lf 8560172056890246201400) (lf 720655664502898824)) (node (lf 16443187349) (lf 138548935098396) (lf 16443187349) (lf 16443187349)) (node (lf 136353804877976) (lf 1044926379995160614) (lf 136353804877976) (lf 136353804877976)) (node (lf 8255135803) (lf 7748515293456293724172) (lf 8255135803) (lf 8255135803))) (node (node (lf 84122774184073) (lf 1135014320159031342) (lf 9003056050843736145988) (lf 84122774184073)) (node (lf 1423205656064114716) (lf 116559910174766) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315726437) (lf 891816086688284732) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 9002857866071852417044) (lf 8658034753) (lf 8658034753))) (node (node (lf 778267) (lf 9297942718657935556624) (lf 778267) (lf 778267)) (node (lf 7047012421) (lf 131955220676686) (lf 7047012421) (lf 7047012421)) (node (lf 1639378441600868452) (lf 8559919828922833928200) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3260715) (lf 828755793683021866) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597579) (lf 3178813) (lf 7748515309948968140842) (lf 1597579)) (node (lf 4362346513) (lf 8043735258429244735504) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 8043744299713359953998) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943791) (lf 9002758780282980319240) (lf 16040943791) (lf 16040943791))) (node (node (lf 1206973497100812292) (lf 3342685) (lf 9002839868166017318962) (lf 1206973497100812292)) (node (lf 91277957943850287122137102) (lf 9150666008041444212760) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045637) (lf 882782497342480396) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 9002947931467330224136) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 1116999919636250640) (lf 9003056044246666379320) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 864791188308672552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020317460381850) (lf 105015306240048) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792889672658419804) (lf 765693303735009300) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550643867) (lf 14228676692) (lf 8560235120479169036368) (lf 12550643867)) (node (lf 516155) (lf 136351656640566) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 1062957271447273535) (lf 16577781927) (lf 16577781927)) (node (lf 3326211) (lf 7748569341049868779540) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 1044932977064558640) (lf 11208302727)) (node (lf 30239724199943) (lf 7822122132363240767512) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858267791) (lf 105012756471820) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279994892218925104) (lf 990866690986606600) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9731956875) (lf 3342701) (lf 7674737345251296985138) (lf 9731956875)) (node (lf 62125695639569) (lf 7822203199355556839452) (lf 62125695639569) (lf 62125695639569)) (node (lf 16443416773) (lf 81370236190740) (lf 16443416773) (lf 16443416773)) (node (lf 2039929) (lf 8117234002149041668108) (lf 2039929) (lf 2039929))) (node (node (lf 10537345173) (lf 10469269532) (lf 8560226102284798001212) (lf 10537345173)) (node (lf 12953526425) (lf 1135012667535654952) (lf 12953526425) (lf 12953526425)) (node (lf 16980353237) (lf 127556167467056) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131196) (lf 936830091722620948) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569869) (lf 1135024766928781398) (lf 51131384569869) (lf 51131384569869)) (node (lf 1153027620231151776) (lf 131953878499386) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16108036326) (lf 1044946171204460618) (lf 16108036326) (lf 16108036326)) (node (lf 3227925) (lf 846767993437683750) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2751602697) (lf 3293515) (lf 990895278289027120) (lf 2751602697)) (node (lf 57728185999399) (lf 7822239225953552613400) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513271052884099088) (lf 74773166424072) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7852679219) (lf 7748461248061741924360) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907356971112272592904) (lf 3424633) (lf 7305757431078695960632) (lf 82209907356971112272592904)) (node (lf 1515699) (lf 7600923335263932383260) (lf 1515699) (lf 1515699)) (node (lf 135804116164807) (lf 860280998456541222) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249018101) (lf 7305739392490930634764) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429905047) (lf 119859854393384) (lf 7748569367438147846212) (lf 14429905047)) (node (lf 138001260109979) (lf 1135039055815114792) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 882810542673657912) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 7231952420594004721684) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730829) (lf 819734300642836496) (lf 121508719730829) (lf 121508719730829)) (node (lf 5839118407) (lf 9298086860234290741312) (lf 5839118407) (lf 5839118407)) (node (lf 16846250187) (lf 1099005860212703327) (lf 16846250187) (lf 16846250187)) (node (lf 3440927) (lf 7305757421183091310630) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5033517067) (lf 3359063) (lf 1098989367538040880) (lf 5033517067)) (node (lf 12550758539) (lf 117657945423896) (lf 12550758539) (lf 12550758539)) (node (lf 120410819158163) (lf 1062954524547579912) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528306045013) (lf 8117450172732132589576) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 936836693155233928) (lf 3441023) (lf 7674737348549831868472) (lf 936836693155233928)) (node (lf 2007189) (lf 8855392004271011168284) (lf 2007189) (lf 2007189)) (node (lf 104576584825608357357961242) (lf 105014769352746) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 9002893890470824935436) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393367) (lf 954870335600754742) (lf 9002920943954426413126) (lf 12416393367)) (node (lf 12685107357) (lf 8855392014166615818286) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 990896933999181884) (lf 7315693637) (lf 7315693637)) (node (lf 2105597) (lf 7748515297854340235284) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614215221262) (lf 102264245534736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047012361) (lf 119860995244116) (lf 7047012361) (lf 7047012361)) (node (lf 16980517101) (lf 6567707497755597504520) (lf 16980517101) (lf 16980517101)) (node (lf 3211569) (lf 990885382684278826) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 90117) (lf 3309875) (lf 9002812842170206535722) (lf 90117)) (node (lf 1269911) (lf 7896071233846752313360) (lf 1269911) (lf 1269911)) (node (lf 1477224662940811272) (lf 131955757547606) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 7584211023) (lf 7453151213295266594824) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476787339) (lf 3539287) (lf 1098992666072973360) (lf 11476787339)) (node (lf 15906201741) (lf 7822347312344609701912) (lf 15906201741) (lf 15906201741)) (node (lf 8043744303020015894674) (lf 860268902083624972) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936101522781798484) (lf 7674737322161552801800) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570207763) (lf 878287698908119056) (lf 9002902921859335503928) (lf 5570207763)) (node (lf 65424767508531) (lf 9298239962830412316700) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003542139083) (lf 882810541734133802) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 8560280119092047478796) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715631349897) (lf 13087752250) (lf 8560235114981610897478) (lf 101715631349897)) (node (lf 1581245) (lf 7084387493895012302902) (lf 1581245) (lf 1581245)) (node (lf 7047274535) (lf 1098983325056270396) (lf 7047274535) (lf 7047274535)) (node (lf 2105585) (lf 7453376399873705295892) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 8560181056392919564330) (lf 4630585349)) (node (lf 10805780625) (lf 9150548910053085855760) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 8043744303011894837332) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 7305676339897124077576) (lf 1974385) (lf 1974385))) (node (node (lf 9731940491) (lf 3228003) (lf 8707709977384637136946) (lf 9731940491)) (node (lf 1071961176664260750) (lf 837755296490520604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262509879316) (lf 945860934504169484) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986667575) (lf 9003001974662858768392) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509587) (lf 878304192119652376) (lf 7748515319844572790844) (lf 46731190509587)) (node (lf 31339772715033) (lf 1135007169977434152) (lf 31339772715033) (lf 31339772715033)) (node (lf 1567320846287716436) (lf 107758515421232) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 139105067245789) (lf 7674611227969055965204) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 16913031292) (lf 9003002015344788996178) (lf 14698111115)) (node (lf 1564855) (lf 8855419040162426601526) (lf 1564855) (lf 1564855)) (node (lf 8121032807) (lf 936857580520210502) (lf 8121032807) (lf 8121032807)) (node (lf 3195149) (lf 8117513229723985657876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 891813885987192880) (lf 13355901063)) (node (lf 127005875364007) (lf 10200875032) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 105015977697340) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057856721) (lf 7231925392399170682888) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892706443) (lf 3482023) (lf 9002920932959310135346) (lf 13892706443)) (node (lf 1466419) (lf 7084369465202851627036) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 882810540257738772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259515496) (lf 7231889365801174908940) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3691192343) (lf 963877533110681628) (lf 9003056046445689634876) (lf 3691192343)) (node (lf 1531963) (lf 16107044904) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 134148203995184) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 1098959680723877908) (lf 1056887) (lf 1056887))) (node (node (lf 103914386186389) (lf 7822104113566684741648) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 8855419042361449857082) (lf 614467) (lf 614467)) (node (lf 8255283307) (lf 1062963868517261392) (lf 8255283307) (lf 8255283307)) (node (lf 3408153) (lf 7231925408891845099558) (lf 3408153) (lf 3408153)))) (node (node (node (lf 83572548509830) (lf 3178833) (lf 909834881834975280) (lf 83572548509830)) (node (lf 57728185999369) (lf 102264782405656) (lf 57728185999369) (lf 57728185999369)) (node (lf 131955422773392) (lf 846751503112175624) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662515) (lf 7231970428395444469768) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 3187075) (lf 8560136028093227171896) (lf 79724190736521)) (node (lf 1466517) (lf 9298023790048298139676) (lf 1466517) (lf 1466517)) (node (lf 2040023) (lf 882810541465698342) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 7231970430594467725324) (lf 17249018041) (lf 17249018041))) (node (node (lf 18143619751945) (lf 11677319203) (lf 8560235113882099269700) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 8855274920576303972398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1044940129259290680) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 9002839851673342902292) (lf 2023615) (lf 2023615))) (node (node (lf 8117414155484147122316) (lf 1080943082922639376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127008023044231) (lf 8043744292016778559552) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930667) (lf 6789032397843495747592) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309863) (lf 8707745999584586399782) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 8560118005998136262698) (lf 155659)) (node (lf 1564815) (lf 116557896908816) (lf 1564815) (lf 1564815)) (node (lf 12175328519692063694914) (lf 138553095848026) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927759) (lf 8559955857719852957704) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624500363) (lf 3473755) (lf 1098993765584617520) (lf 13624500363)) (node (lf 15906349197) (lf 9298086838244058185752) (lf 15906349197) (lf 15906349197)) (node (lf 1744981) (lf 860280996711710732) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 8707754990291166740488) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10403094675) (lf 878304191582781456) (lf 9002947957855609290808) (lf 10403094675)) (node (lf 101717107957927) (lf 864786790262095912) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 936842187357421610) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084797) (lf 747678905225494548) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6789122479188201341064) (lf 1116999922454822970) (lf 9003002008747719229510) (lf 6789122479188201341064)) (node (lf 139101174472861) (lf 7822284278442500816950) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040927463) (lf 909834883244310596) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 8560181044298291658772) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3506497) (lf 9003056036550084984874) (lf 1105927)) (node (lf 1319057) (lf 9298239956233342550032) (lf 1319057) (lf 1319057)) (node (lf 43435743043599) (lf 9298239993616737894484) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722499121) (lf 801715503818473480) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1171471) (lf 3178857) (lf 7674728338052042227762) (lf 1171471)) (node (lf 26941189333009) (lf 954848888546983964) (lf 26941189333009) (lf 26941189333009)) (node (lf 14295916693) (lf 1062954524816015372) (lf 14295916693) (lf 14295916693)) (node (lf 16712130743) (lf 6272559594774731063308) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046451145187346) (lf 963877532842246168) (lf 9002893916859104002108) (lf 10182981046451145187346)) (node (lf 66524816023593) (lf 1135009369000722472) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788973043740) (lf 114362027737136) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 9002776801278559600660) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15944730714125) (lf 1117005970372755534) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288241696) (lf 7822284280641524072506) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 1044943978019749958) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326221) (lf 9003001981259928535060) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271623) (lf 3424585) (lf 990893079265738800) (lf 13745036271623)) (node (lf 126455515504774) (lf 1116976278524985368) (lf 126455515504774) (lf 126455515504774)) (node (lf 1071971074416623758) (lf 860264503768612872) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1153054011731837160) (lf 8707664918298619166728) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7600842263877932630150) (lf 3228021) (lf 8560280139982768406578) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 9150404801462079504412) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 936830092729516052) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710125199416) (lf 936825693676109836) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10268893319) (lf 107214597963816) (lf 8117459212916736180292) (lf 10268893319)) (node (lf 32439015923739) (lf 1117005965339246632) (lf 32439015923739) (lf 32439015923739)) (node (lf 2105565) (lf 936846585403932722) (lf 2105565) (lf 2105565)) (node (lf 1007711) (lf 7453286327881157722132) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730843) (lf 6862891436130552741904) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663171) (lf 116561118134336) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 1062964968028889170) (lf 7181262891) (lf 7181262891)) (node (lf 3522841) (lf 7231952430489609371686) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1138699) (lf 3227987) (lf 1044942872669356080) (lf 1138699)) (node (lf 10994520702000933650442) (lf 7822284261949826400280) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438020456222141603906) (lf 891787499385962504) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 8560136001704948105224) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697043081) (lf 3416479) (lf 7674728341350577111096) (lf 114908697043081)) (node (lf 16443220153) (lf 119857237147676) (lf 16443220153) (lf 16443220153)) (node (lf 1745049) (lf 936839988334166054) (lf 1745049) (lf 1745049)) (node (lf 8389615707) (lf 7305793435686459179020) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428896601853558792) (lf 981891932828155950) (lf 8707854102468317904964) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 8855301942174068244526) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 1098983324787834936) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 7674692292762348781588) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 95667175669776) (lf 778273) (lf 778273)) (node (lf 1035945575395639430) (lf 116562057658446) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639371844329750628) (lf 7453115184498247565320) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162411) (lf 8560235097389424853030) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 7305793452179133595690) (lf 1204359)) (node (lf 4362346525) (lf 136349106503696) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 7896161339924160348238) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 6789149491433807593480) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944059559941) (lf 3244381) (lf 1062977062656868400) (lf 15944059559941)) (node (lf 26941189349391) (lf 8043744270026546003992) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135158341) (lf 860288693293219852) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114389) (lf 9002920909869565952008) (lf 16712114389) (lf 16712114389))) (node (node (lf 14161207443) (lf 963877532305375248) (lf 8560280143281303289912) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1116988373152940072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990912328639266970) (lf 1062954526829281322) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727329366077) (lf 7748380189865518874644) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 1080971125838446656) (lf 9002947967751213940810) (lf 6107389979)) (node (lf 16980091037) (lf 116560447045686) (lf 16980091037) (lf 16980091037)) (node (lf 16040911047) (lf 990899676537126980) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 7748542319452104507412) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 891810587452260400) (lf 4765048839)) (node (lf 417827) (lf 7084252369413516525592) (lf 417827) (lf 417827)) (node (lf 131405666967755) (lf 9298239996915272777818) (lf 131405666967755) (lf 131405666967755)) (node (lf 111225344864161882050265136) (lf 891787497708060680) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5301739535) (lf 3244397) (lf 8707746006181656166450) (lf 5301739535)) (node (lf 62125695688721) (lf 6862972507520915324956) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832804037) (lf 747678908379611156) (lf 14832804037) (lf 14832804037)) (node (lf 16577781943) (lf 7231790286609372577804) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657363) (lf 107212853018652) (lf 8560181066288524214332) (lf 86321931657363)) (node (lf 12416639129) (lf 963875879145439272) (lf 12416639129) (lf 12416639129)) (node (lf 14832853149) (lf 120959097602096) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527037) (lf 882786895388868628) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537050976269) (lf 981902379597906006) (lf 33537050976269) (lf 33537050976269)) (node (lf 869299194305118368) (lf 116560715481146) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136905372803303) (lf 936859779543466058) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490065) (lf 8707628905994274553894) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2751537157) (lf 3195211) (lf 882808885621522480) (lf 2751537157)) (node (lf 26940786663433) (lf 7084369463003828371480) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465169) (lf 747672311309844488) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011597586640) (lf 7305739390291907379208) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 44531361882121) (lf 3252619) (lf 9003056040948131495986) (lf 44531361882121)) (node (lf 16308920467) (lf 8855274910680699322396) (lf 16308920467) (lf 16308920467)) (node (lf 14430134423) (lf 1062954525352886292) (lf 14430134423) (lf 14430134423)) (node (lf 136905775456441) (lf 9002812825677532119052) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642899) (lf 113262784528424) (lf 8560199085085080240196) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 1080981565829988392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140752254009504) (lf 1062954527366152242) (lf 140752254009504) (lf 140752254009504)) (node (lf 2105595) (lf 8560090972305744085012) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638221) (lf 8043483056850111528976) (lf 103914654638221) (lf 103914654638221)) (node (lf 1614018) (lf 136352327729216) (lf 1614018) (lf 1614018)) (node (lf 15906726059) (lf 1062977068226936936) (lf 15906726059) (lf 15906726059)) (node (lf 3490077) (lf 8560118003799113007142) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2885804043) (lf 3375445) (lf 1044943972181000240) (lf 2885804043)) (node (lf 12550791339) (lf 9298023787849274884120) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222074355730) (lf 990866691188293640) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306159701) (lf 7453367386077380771848) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7674566190327676371080) (lf 3359103) (lf 8707746009480191049784) (lf 7674566190327676371080)) (node (lf 1548437) (lf 7822347314543632957468) (lf 1548437) (lf 1548437)) (node (lf 1794139) (lf 1062954526560845862) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 8117450174931155845132) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893333) (lf 878307492667850806) (lf 9003074065242245660740) (lf 10268893333)) (node (lf 1423205656265465884) (lf 131953073193006) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7852597349) (lf 909832140706365500) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 7305793440084505690132) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 6863008529720864587792) (lf 188431) (lf 188431)) (node (lf 4765294601) (lf 136353267253326) (lf 4765294601) (lf 4765294601)) (node (lf 139104396091627) (lf 8707493781512778776584) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309867) (lf 846770192460939306) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597587) (lf 3244349) (lf 8117450191423830261802) (lf 1597587)) (node (lf 10805813401) (lf 8855391997673941401616) (lf 10805813401) (lf 10805813401)) (node (lf 981897982089117834) (lf 9150548944137946316878) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 765686706665242632) (lf 16040911055) (lf 16040911055))) (node (node (lf 1206980094371930122) (lf 3318163) (lf 7231970451485188653106) (lf 1206980094371930122)) (node (lf 96218744414351) (lf 9298239960631389061144) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 882810539720867852) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147495) (lf 8117513223126915891208) (lf 8121147495) (lf 8121147495))) (node (node (lf 7748434236364146507923) (lf 878287699444989976) (lf 9003074058645175894072) (lf 7748434236364146507923)) (node (lf 1515577) (lf 12214255656) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 105015708942384) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 6567806583544469602324) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698127515) (lf 14362894422) (lf 9002956978249003581520) (lf 14698127515)) (node (lf 516151) (lf 138550679928886) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 1062957277017636932) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 8117504222524730900500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 1062947375842476080) (lf 13355786375)) (node (lf 56628540203047) (lf 9150287705672744402968) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967695) (lf 105013293342740) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107241) (lf 1044909887320358920) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956871) (lf 3285391) (lf 8560181060790966075442) (lf 9731956871)) (node (lf 62126769446929) (lf 8043564128240474112028) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295802005) (lf 860285395295158292) (lf 14295802005) (lf 14295802005)) (node (lf 66528440393833) (lf 8559955859918876213260) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14295441557) (lf 10469531676) (lf 8707800054874742849596) (lf 14295441557)) (node (lf 16711688377) (lf 13825065000) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 127550328922160) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345000124) (lf 945837291111579668) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127537679366701088780) (lf 1080983770423492698) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231119008) (lf 136351925076026) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16644907238) (lf 1062960569982378058) (lf 16644907238) (lf 16644907238)) (node (lf 3277077) (lf 882796790993518630) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2751668233) (lf 3359055) (lf 1044938474622779440) (lf 2751668233)) (node (lf 57727112241161) (lf 8043600154838469885976) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 801715506838388744) (lf 16174948559) (lf 16174948559)) (node (lf 7718199347) (lf 8117396129536604045320) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907429028706310520840) (lf 3449251) (lf 7453331383668640809016) (lf 82209907429028706310520840)) (node (lf 12416606357) (lf 7822284264148849655836) (lf 12416606357) (lf 12416606357)) (node (lf 1108003719927611542) (lf 105014500917286) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114409) (lf 7674674273965792755724) (lf 16712114409) (lf 16712114409))) (node (node (lf 7896026202252887867526) (lf 131954482479144) (lf 8560226106682844512324) (lf 7896026202252887867526)) (node (lf 7010609527555859234970) (lf 6863008546213539004462) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 882806688410271800) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 7674674278363839266836) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 837748699420753936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821735768159698950) (lf 8043735284817523802176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 1099008064269221996) (lf 16846250155) (lf 16846250155)) (node (lf 3490079) (lf 8560136018197622521894) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597722763) (lf 3408215) (lf 945870276460675120) (lf 9597722763)) (node (lf 1053944579064422538) (lf 119856968712216) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133604958691475) (lf 1062924286098661384) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434676557187077582389332) (lf 8560172030501967134728) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 936836693155217544) (lf 3506559) (lf 7748524324844804292664) (lf 936836693155217544)) (node (lf 1098981675520901268) (lf 9298113862040845713436) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 104576584825608357357895706) (lf 93464864096298) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 7748524300655548481548) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520954912905) (lf 963877534855512118) (lf 7748569368537659473990) (lf 88520954912905)) (node (lf 16980091067) (lf 9150539919346505515054) (lf 16980091067) (lf 16980091067)) (node (lf 7852564549) (lf 990895278490615868) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 8117450179329202356244) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319067) (lf 7896044212248988041232) (lf 1319067) (lf 1319067)) (node (lf 7047094341) (lf 131955623329876) (lf 7047094341) (lf 7047094341)) (node (lf 138554573168874) (lf 6789068426640514777096) (lf 138554573168874) (lf 138554573168874)) (node (lf 3244337) (lf 1044928579018031146) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 7231952432688632627242) (lf 155653)) (node (lf 1269903) (lf 8855301925681393827856) (lf 1269903) (lf 1269903)) (node (lf 1477237857751449608) (lf 136353804124246) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 7584210991) (lf 7674512142180183867400) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 3359067) (lf 990907372917112880) (lf 13624270987)) (node (lf 1548429) (lf 7896134288639582126104) (lf 1548429) (lf 1548429)) (node (lf 8929188018558074372242) (lf 666609717040283660) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250566740) (lf 7748524298456525225992) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3422773267) (lf 107212047712272) (lf 8560199078488010473528) (lf 3422773267)) (node (lf 93696104730989123407855654) (lf 9298275991627431346204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 882798991828877354) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 9003001976861882023948) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805780617) (lf 927848738104918074) (lf 8707809067571555745862) (lf 10805780617)) (node (lf 12953559197) (lf 102266795671606) (lf 12953559197) (lf 12953559197)) (node (lf 7449927719) (lf 891820491177246788) (lf 7449927719) (lf 7449927719)) (node (lf 17248952513) (lf 7674737328758622568468) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 8707755008982864412714) (lf 1409392645)) (node (lf 12953329817) (lf 9298122862643030704144) (lf 12953329817) (lf 12953329817)) (node (lf 44535523139655) (lf 8855401042256591503444) (lf 44535523139655) (lf 44535523139655)) (node (lf 70926084186217) (lf 8560054936911655288840) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10537246859) (lf 3260771) (lf 9002857882564526833714) (lf 10537246859)) (node (lf 1071961176664227982) (lf 864776894657396764) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832804051) (lf 945832893937762316) (lf 14832804051) (lf 14832804051)) (node (lf 16712130803) (lf 8707908112678497615880) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190542357) (lf 878307490654584856) (lf 8117450201319434911804) (lf 46731190542357)) (node (lf 66524279136297) (lf 864793387331960872) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567303803656110108) (lf 108864469516336) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 139105067245757) (lf 7748398204264028389396) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698373275) (lf 963883583041880142) (lf 9003056058540317540434) (lf 14698373275)) (node (lf 1564847) (lf 9150666024534118629430) (lf 1564847) (lf 1564847)) (node (lf 8121032805) (lf 945864778902454335) (lf 8121032805) (lf 8121032805)) (node (lf 3244301) (lf 8560235087493820203028) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 909828284765110320) (lf 13356032135)) (node (lf 127005875298439) (lf 954846689523728408) (lf 127005875298439) (lf 127005875298439)) (node (lf 1071971074416656582) (lf 107764958093380) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141303419347153) (lf 7674647250169005228040) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11745222791) (lf 3506545) (lf 8560226096787239862322) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 100066027552796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1761367) (lf 882786897200971796) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 828739301008605196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838675991) (lf 981891931620196380) (lf 7453376426261984362564) (lf 5838675991)) (node (lf 33539064487979) (lf 16643981352) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 860290894866645042) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 6936777493816350752788) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230805) (lf 7895891089861657165840) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 9298239979323086733370) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 1098992666072973375) (lf 7315742795) (lf 7315742795)) (node (lf 3424537) (lf 7305712385186817523750) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9664798854) (lf 3293521) (lf 936856480001851440) (lf 9664798854)) (node (lf 89464347826477860678582280) (lf 8043618169236979400728) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1728595) (lf 882810539452432392) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 7305757404690416893960) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059469) (lf 3219847) (lf 8707709980683172020280) (lf 114908697059469)) (node (lf 2007219) (lf 113260167282716) (lf 2007219) (lf 2007219)) (node (lf 1761433) (lf 882796792805621798) (lf 1761433) (lf 1761433)) (node (lf 16712016057) (lf 7305757406889440149516) (lf 16712016057) (lf 16712016057))) (node (node (lf 31337759285257) (lf 11677491246) (lf 8707809066472044118084) (lf 31337759285257)) (node (lf 1548349) (lf 9297996778346138517550) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1044936275599810616) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 7231970434992514236436) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615890572) (lf 1116971880478474256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035945575865442498) (lf 9150666030031676768320) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930661) (lf 6936606350433440595976) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326247) (lf 9002893904764476096550) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3522871) (lf 7231970447087142141994) (lf 548875)) (node (lf 855771900466610318) (lf 117657408552976) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12175256455500754599946) (lf 136355548954736) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 8707529810309797806088) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 1044956066809086000) (lf 7453250302387237781643)) (node (lf 129754989936780) (lf 8043735262827291246616) (lf 129754989936780) (lf 129754989936780)) (node (lf 51132995625029) (lf 105012756086796) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549875) (lf 9002902895471056437256) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013707411) (lf 878307490117713936) (lf 8117513249515194957880) (lf 12013707411)) (node (lf 135802102669479) (lf 11677319208) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855771) (lf 945860936517435434) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558125) (lf 6567788569145960087572) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269787) (lf 12885426211) (lf 8707908146763358076998) (lf 1269787)) (node (lf 1548445) (lf 8043645207327418089526) (lf 1548445) (lf 1548445)) (node (lf 16577798375) (lf 936856481008582724) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 8707754996888236507156) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 828760191729549360) (lf 2617319431)) (node (lf 1581217) (lf 9298275985030361579536) (lf 1581217) (lf 1581217)) (node (lf 61028197523471) (lf 9150566962934502342742) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129454063665) (lf 828737101985349640) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1140973579) (lf 3260777) (lf 7748515314347014651954) (lf 1140973579)) (node (lf 62125695688745) (lf 1080949679992406044) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330785941) (lf 1062926485121916940) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880279) (lf 666609713886167052) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981044251920580612) (lf 981891931351760920) (lf 7674737350748855124028) (lf 10182981044251920580612)) (node (lf 66524816023577) (lf 12885426216) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567320846287667228) (lf 114355585286192) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 141304224719037) (lf 801722100888240148) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 33537051025429) (lf 1135020368882270286) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788228421268288176160) (lf 8855301948771138011194) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7584161833) (lf 1044943972181205062) (lf 7584161833) (lf 7584161833)) (node (lf 3375377) (lf 8707908119275567382548) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541129293831) (lf 3490121) (lf 1044936275599491120) (lf 22541129293831)) (node (lf 126456052375686) (lf 1134990677302902808) (lf 126456052375686) (lf 126456052375686)) (node (lf 1071970524325265550) (lf 630578720997998600) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1085498367919587536) (lf 9002812823478508863496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1187857) (lf 3277173) (lf 8707854092572713254962) (lf 1187857)) (node (lf 16308953267) (lf 7084387479601361141788) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248573974) (lf 945837291984273428) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554793) (lf 990868890009862156) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282175639) (lf 327715) (lf 8560181070686570725444) (lf 12282175639)) (node (lf 67623924949035) (lf 1080980466318344232) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810593) (lf 990889780932476978) (lf 1810593) (lf 1810593)) (node (lf 974959) (lf 7674647256766074994708) (lf 974959) (lf 974959))) (node (node (lf 88521223348365) (lf 7084252365015470014480) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 117660629778496) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 1044956066809110620) (lf 16040960235) (lf 16040960235)) (node (lf 3375389) (lf 7305739406784581795878) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006739467) (lf 3277139) (lf 1062957271447273520) (lf 1006739467)) (node (lf 10994736881380318601250) (lf 8043645190834743672856) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102157552558725185994768402) (lf 909801897895477256) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 8707709954294892953608) (lf 16309182643) (lf 16309182643))) (node (node (lf 114909770817677) (lf 3441021) (lf 7748515317645549535288) (lf 114909770817677)) (node (lf 1515669) (lf 131951865233436) (lf 1515669) (lf 1515669)) (node (lf 16711852185) (lf 945847187588923430) (lf 16711852185) (lf 16711852185)) (node (lf 8389615675) (lf 7453367388276404027404) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428900450345598984) (lf 1080971124630487086) (lf 9003002007648207601732) (lf 10330428900450345598984)) (node (lf 68723839311901) (lf 9298023799943902789678) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 882810542942093372) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 8560136008302017871892) (lf 8658067521) (lf 8658067521))) (node (node (lf 221207) (lf 7822203192758487072784) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 117661569302606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441600868458) (lf 7748263089678137262088) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3195179) (lf 9002956955159259398182) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 7453367404769078444074) (lf 1597575)) (node (lf 2214797329) (lf 138548129792016) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 8043735292514105196622) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 6936723444023752441864) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887580933094851559428) (lf 3277149) (lf 1099005860212703280) (lf 9887580933094851559428)) (node (lf 61026184060971) (lf 8855419023669752184856) (lf 61026184060971) (lf 61026184060971)) (node (lf 46734814781461) (lf 860290892316508172) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 8560226073697495678984) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013756563) (lf 981891930814890000) (lf 8707854095871248138296) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1135002771930857512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820241050) (lf 1062942977796333610) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727329235005) (lf 8560036929110215540756) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 1116999922857476160) (lf 9003002010946742485066) (lf 10537361555)) (node (lf 1564735) (lf 117659958689846) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 1044942878508122180) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 8560199058696801173524) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 936846584397054000) (lf 9597689991)) (node (lf 1368103) (lf 85772107743256) (lf 1368103) (lf 1368103)) (node (lf 114912858300559) (lf 9298276037806919712880) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991998988336) (lf 936823494652854280) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3154239495) (lf 3260781) (lf 9002893911361545863218) (lf 3154239495)) (node (lf 35737416572945) (lf 7084333436405832597532) (lf 35737416572945) (lf 35737416572945)) (node (lf 16443482325) (lf 860280997248581652) (lf 16443482325) (lf 16443482325)) (node (lf 16577650871) (lf 7453151215494289850380) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876947) (lf 878301993364799516) (lf 8707755018878469062716) (lf 10268876947)) (node (lf 16711622839) (lf 1080969471201902632) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766869) (lf 120952655151152) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104127525053) (lf 891794094777827348) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237020685) (lf 1080981571400237142) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231151800) (lf 117660227125306) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136355549880550) (lf 945866978798223434) (lf 136355549880550) (lf 136355549880550)) (node (lf 3522833) (lf 801731996492890150) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 936852081955274800) (lf 22541666230281)) (node (lf 57727649128487) (lf 100065759117336) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843434513) (lf 765686709819359240) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 7453313342881852227592) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398541) (lf 3375481) (lf 9003074055346641010738) (lf 44533509398541)) (node (lf 1089973376620322962) (lf 9150422815860589019164) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16577650887) (lf 1062930883168428052) (lf 16577650887) (lf 16577650887)) (node (lf 16712130745) (lf 6936804511016068513804) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159239) (lf 116561319460904) (lf 8707773037675025088580) (lf 12282159239)) (node (lf 102816351084699) (lf 1080983764853276712) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 1098983324385181746) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 9002812830075578630164) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 9297861653864642740240) (lf 121506840682637) (lf 121506840682637)) (node (lf 14228693186) (lf 138551351017536) (lf 14228693186) (lf 14228693186)) (node (lf 16040943819) (lf 1062977062656868447) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 8707691956389057855526) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033287691) (lf 3424597) (lf 1062958370958917680) (lf 5033287691)) (node (lf 11745452171) (lf 113259898847256) (lf 11745452171) (lf 11745452171)) (node (lf 120410953392339) (lf 1044940126038065160) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727329415253) (lf 7674728314962298044424) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 936828446616682632) (lf 3383707) (lf 9002893914660080746552) (lf 936828446616682632)) (node (lf 2007229) (lf 7896134290838605381660) (lf 2007229) (lf 2007229)) (node (lf 51133398278219) (lf 1062940778773078054) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 8560172032700990390284) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094462601) (lf 13087719478) (lf 7748542346939895201862) (lf 101715094462601)) (node (lf 12953559227) (lf 136351119769646) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 936852082962071612) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 7453367392674450538516) (lf 17249050873) (lf 17249050873))) (node (node (lf 778263) (lf 100065222246416) (lf 778263) (lf 778263)) (node (lf 7047094343) (lf 138552290541646) (lf 7047094343) (lf 7047094343)) (node (lf 16175177963) (lf 9002641686692668473352) (lf 16175177963) (lf 16175177963)) (node (lf 3326251) (lf 882798990016774186) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 106662426919046) (lf 3277117) (lf 8560172049193664806954) (lf 106662426919046)) (node (lf 10805813393) (lf 9150539902853831098384) (lf 10805813393) (lf 10805813393)) (node (lf 1053955576127045770) (lf 9298122896727891165262) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 6567806576947399835656) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206980094170578948) (lf 3514795) (lf 7305757427780161077298) (lf 1206980094170578948)) (node (lf 131403384971431) (lf 9298275989428408090648) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 882782499154460684) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 8560235080896750436360) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 107212584583192) (lf 7305793462074738245692) (lf 1220629)) (node (lf 35737953558569) (lf 954863182198259752) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 105015977410608) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 6936741465019331723284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627475) (lf 14631329882) (lf 8707908152260916215888) (lf 12550627475)) (node (lf 516143) (lf 7896134305132256542774) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 1062957271447494724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178761) (lf 8560226080294565445652) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 1098976173398310960) (lf 11208351879)) (node (lf 56628540137479) (lf 819738698689347608) (lf 56628540137479) (lf 56628540137479)) (node (lf 131405532717255) (lf 105014501302310) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107217) (lf 1062924286098276360) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11745239183) (lf 3375473) (lf 8707755013380910923826) (lf 11745239183)) (node (lf 11216124835161333678120) (lf 8855220867485170778140) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16443416725) (lf 860288693830090772) (lf 16443416725) (lf 16443416725)) (node (lf 66528440393785) (lf 9002677717688710758412) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14295474325) (lf 13087506460) (lf 9002956967253887303740) (lf 14295474325)) (node (lf 16711622809) (lf 14227767336) (lf 16711622809) (lf 16711622809)) (node (lf 16980353181) (lf 129755190755376) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 990873288056373268) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280084) (lf 1117012567442522202) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 138550948364346) (lf 1597507) (lf 1597507)) (node (lf 16644964585) (lf 945870277333106768) (lf 16644964585) (lf 16644964585)) (node (lf 3293461) (lf 945847186716229670) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79790579942186610048679940) (lf 3440975) (lf 1062952873400696880) (lf 79790579942186610048679940)) (node (lf 31339370061833) (lf 9150404799263056248856) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027448465) (lf 860288693024784392) (lf 14027448465) (lf 14027448465)) (node (lf 16577896691) (lf 8560117987306438590472) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072140) (lf 3473785) (lf 7674692312553558081592) (lf 82209907429036952849072140)) (node (lf 16443187379) (lf 7896071240443822080028) (lf 16443187379) (lf 16443187379)) (node (lf 1761493) (lf 860285396503117862) (lf 1761493) (lf 1761493)) (node (lf 16712114361) (lf 8117396131735627300876) (lf 16712114361) (lf 16712114361))) (node (node (lf 1253401) (lf 138551552344104) (lf 8707800059272789360708) (lf 1253401)) (node (lf 9224227824150620029098) (lf 7084387489496965791790) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 936853738202202168) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 7748461254658811691028) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 864770297587630096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 8855392024062220468288) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 5460866824533992112136) (lf 15772246187) (lf 15772246187)) (node (lf 3162407) (lf 7305793449980110340134) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10403029131) (lf 3424599) (lf 990906273405468720) (lf 10403029131)) (node (lf 1548459) (lf 131951596797976) (lf 1548459) (lf 1548459)) (node (lf 133605361377491) (lf 1098953083654234120) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681444) (lf 8707745983091911983112) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1204243) (lf 3539327) (lf 8117459206319666413624) (lf 1204243)) (node (lf 1499191) (lf 8043744272225569259548) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 860285396771553322) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 8560181039900245147660) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805780629) (lf 981891933365026870) (lf 8560226107782356140102) (lf 10805780629)) (node (lf 12685107357) (lf 9298113871936450363438) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 1044940129527726140) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 8560172037099036901396) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319063) (lf 9297996761853464100880) (lf 1319063) (lf 1319063)) (node (lf 5436383241) (lf 136353669906516) (lf 5436383241) (lf 5436383241)) (node (lf 1957999) (lf 6936642379230459625480) (lf 1957999) (lf 1957999)) (node (lf 3162419) (lf 1098971775351783466) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 7453313361573549899818) (lf 90119)) (node (lf 1564827) (lf 9298023783451228373008) (lf 1564827) (lf 1564827)) (node (lf 1477237857751433224) (lf 138552827412566) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 7449960527) (lf 7748299118475156291592) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476885643) (lf 3391835) (lf 1044950569250865200) (lf 11476885643)) (node (lf 1941693) (lf 8043708241229526974488) (lf 1941693) (lf 1941693)) (node (lf 8929206032956583854226) (lf 860278797688422412) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028083) (lf 8117459179931387346952) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570453523) (lf 878297594512916496) (lf 7748569360841078079544) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 819750793317302312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139035) (lf 891806191083634730) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 8707908114877520871436) (lf 2072701) (lf 2072701))) (node (node (lf 12416458905) (lf 981891933633462330) (lf 9002956972751445442630) (lf 12416458905)) (node (lf 16980123837) (lf 8855274924974350483510) (lf 16980123837) (lf 16980123837)) (node (lf 7986798663) (lf 891820484734795844) (lf 7986798663) (lf 7986798663)) (node (lf 2105537) (lf 7748524305053594992660) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 9002902914162754109482) (lf 4630618117)) (node (lf 1319065) (lf 9298140877041540218896) (lf 1319065) (lf 1319065)) (node (lf 61028331806795) (lf 8855419056655101018196) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722695761) (lf 8707628889501600137224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537279629) (lf 3309923) (lf 7305793456577180106802) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 10469310492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916741) (lf 990868890211549196) (lf 14295916741) (lf 14295916741)) (node (lf 16712130791) (lf 9003056017858387312648) (lf 16712130791) (lf 16712130791))) (node (node (lf 46730922074117) (lf 13087473688) (lf 8560172059089269456956) (lf 46730922074117)) (node (lf 66524279136281) (lf 12482723880) (lf 66524279136281) (lf 66524279136281)) (node (lf 12839492372788973043740) (lf 108858027065392) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180253) (lf 8117333085738890510356) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 981897981551394894) (lf 9003056064037875679324) (lf 8043618171440365453450)) (node (lf 1581121) (lf 105565599039546) (lf 1581121) (lf 1581121)) (node (lf 7047258153) (lf 945864779774967878) (lf 7047258153) (lf 7047258153)) (node (lf 3260685) (lf 9002956945263654748180) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 936849882931986480) (lf 7305658333200028598407)) (node (lf 100067236438150) (lf 981868287690604568) (lf 100067236438150) (lf 100067236438150)) (node (lf 936862535504150670) (lf 115461539487826) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 141303419314385) (lf 7748434226463977652232) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892706439) (lf 3539313) (lf 8560235103986494619698) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 7822239228152575868956) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12618104422856248672326) (lf 891794096455729172) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872496543863466164280) (lf 846753699786522636) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838921751) (lf 1116999920441557020) (lf 7674737355146901635140) (lf 5838921751)) (node (lf 33539064487963) (lf 16912449576) (lf 33539064487963) (lf 33539064487963)) (node (lf 778319) (lf 882810542271004722) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 7231925398996240449556) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186381) (lf 9297843639466133225488) (lf 103914386186381) (lf 103914386186381)) (node (lf 1614019) (lf 9298276008120105762874) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 990907373118521426) (lf 7315742763) (lf 7315742763)) (node (lf 3473689) (lf 9002812839971183280166) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10201669766) (lf 3162451) (lf 945863679390810160) (lf 10201669766)) (node (lf 10920940896786848227336) (lf 105563317338136) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 50033618231379) (lf 882780300131205128) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 7674692286165279014920) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697059465) (lf 3375485) (lf 9002857885863061717048) (lf 114908697059465)) (node (lf 16443138197) (lf 116558702215196) (lf 16443138197) (lf 16443138197)) (node (lf 16711868569) (lf 891803992060379174) (lf 16711868569) (lf 16711868569)) (node (lf 9445854497302812360888) (lf 8117414146134136815628) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330320810210796666888) (lf 13087653934) (lf 9002956971651933814852) (lf 10330320810210796666888)) (node (lf 35738222026781) (lf 105564793733166) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892547) (lf 1062954527768805432) (lf 1892547) (lf 1892547)) (node (lf 1153058960071049406) (lf 7305757411287486660628) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 270359) (lf 1134986279256391696) (lf 270359) (lf 270359)) (node (lf 963883583311200390) (lf 9298239982621621616704) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429788193594314408036) (lf 7231754255613330292744) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424553) (lf 8560181054193896308774) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 7453331375972059414570) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 119856431841296) (lf 2214830105) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 138554572243056) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 9002677715489687502856) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155085) (lf 3539291) (lf 1062970465587003440) (lf 1155085)) (node (lf 1433647) (lf 9150539907251877609496) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 76972189679628) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662549) (lf 8560199052099731406856) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161191059) (lf 13087408144) (lf 8560235107285029503032) (lf 14161191059)) (node (lf 135801968418983) (lf 954858784151683112) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407790235) (lf 990896932791222314) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889558077) (lf 6936723450620822208532) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3959660571) (lf 12885450816) (lf 9003056051943247773766) (lf 3959660571)) (node (lf 2072765) (lf 9150449851752004452406) (lf 2072765) (lf 2072765)) (node (lf 15638257863) (lf 945863686705791044) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 9002902902068126203924) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 846774590507466800) (lf 4764803079)) (node (lf 319523) (lf 702645107438092312) (lf 319523) (lf 319523)) (node (lf 100949364644900102929432590) (lf 9298140915524447191126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991999184976) (lf 846751500763267080) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1140973575) (lf 3309929) (lf 8117450195821876772914) (lf 1140973575)) (node (lf 35737416622097) (lf 1116978477548240924) (lf 35737416622097) (lf 35737416622097)) (node (lf 117112149942421) (lf 1098983321835044876) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 6567707499954620760076) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046450943836164) (lf 1080971123154092056) (lf 7748524327043827548220) (lf 10182981046450943836164)) (node (lf 66524279021593) (lf 927847081589604392) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853205) (lf 115461539381296) (lf 14832853205) (lf 14832853205)) (node (lf 141304224653533) (lf 828743699055116308) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18143888187405) (lf 963886881576763476) (lf 18143888187405) (lf 18143888187405)) (node (lf 96718788228421268019740704) (lf 9150449853951027707962) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121032745) (lf 1062958370959122502) (lf 8121032745) (lf 8121032745)) (node (lf 3440913) (lf 9003056024455457079316) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1140924423) (lf 3539273) (lf 1062950674377408560) (lf 1140924423)) (node (lf 1035927981531652230) (lf 95667712540696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1712209) (lf 666607518017028104) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837136) (lf 6936804508817045258248) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 26939175854093) (lf 3309941) (lf 9003001997752602951730) (lf 26939175854093)) (node (lf 12550824083) (lf 102265050841116) (lf 12550824083) (lf 12550824083)) (node (lf 14430134471) (lf 990873288258060308) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 1044912086343614476) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429659287) (lf 548904) (lf 8707755023276515573828) (lf 14429659287)) (node (lf 94905178124558541550665770) (lf 1117009263874179112) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2105553) (lf 1044940128856637490) (lf 2105553) (lf 2105553)) (node (lf 974943) (lf 7748434233061047418900) (lf 974943) (lf 974943))) (node (node (lf 103914654638229) (lf 85771570872336) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 119859653066816) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 1062970465587028060) (lf 16846266603) (lf 16846266603)) (node (lf 3391773) (lf 7453313359374526644262) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2885787659) (lf 3293523) (lf 1098986069003108400) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 8855301930079440338968) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438002440724053245970) (lf 936823495659749384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 9002857859474782650376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114909770817673) (lf 3506557) (lf 8117450199120411656248) (lf 114909770817673)) (node (lf 2007225) (lf 136349911810076) (lf 2007225) (lf 2007225)) (node (lf 2039961) (lf 990883183862710310) (lf 2039961) (lf 2039961)) (node (lf 8255266907) (lf 7674728317161321299980) (lf 8255266907) (lf 8255266907))) (node (node (lf 10330428900450345582600) (lf 1116999921649516590) (lf 8707908145663846449220) (lf 10330428900450345582600)) (node (lf 1423205656265465914) (lf 113261375242286) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 133056612319426) (lf 882808887433527356) (lf 133056612319426) (lf 133056612319426)) (node (lf 8658034801) (lf 8707709960891962720276) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 8855220860888101011472) (lf 221199) (lf 221199)) (node (lf 5436399685) (lf 119860592590926) (lf 5436399685) (lf 5436399685)) (node (lf 1639378441399517284) (lf 8117197971152999383048) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244331) (lf 9003056034351061729318) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 7674728333653995716650) (lf 1204363)) (node (lf 4362346521) (lf 7896161305839299887120) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 9298113889528636407886) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 8560036922513145774088) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887580933094851559428) (lf 3293533) (lf 1099008059235991600) (lf 9887580933094851559428)) (node (lf 25841409253391) (lf 9298140881439586730008) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 846753702135431180) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863572) (lf 8707800026287440527368) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161240211) (lf 1080971122617221136) (lf 9003002001051137835064) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 837769590141796392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020867820175514) (lf 1098983323848310826) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68726792364093) (lf 9002758786880050085908) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 13826023502) (lf 9003056054142271029322) (lf 10537361547)) (node (lf 532543) (lf 131953610063926) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 1044942872669577284) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 9002920916466635718676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 990889780730806320) (lf 10134560903)) (node (lf 30239724216359) (lf 7600761203478323494936) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967751) (lf 105012488036360) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991730552880) (lf 945830694041813000) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5301985295) (lf 3309933) (lf 7453376416366379712562) (lf 5301985295)) (node (lf 62126769446953) (lf 95667980976156) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832803989) (lf 105013292957716) (lf 14832803989) (lf 14832803989)) (node (lf 9150697582724241866934) (lf 7748299120674179547148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312403) (lf 878304192388087836) (lf 9002902924058358759484) (lf 10537312403)) (node (lf 136901614297241) (lf 1116998268757737512) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103053766813) (lf 127550328660016) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 909808493555744788) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569877) (lf 1117010368419266646) (lf 51131384569877) (lf 51131384569877)) (node (lf 9445602264933595545760) (lf 119859250413626) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136355549880550) (lf 990902975072010314) (lf 136355549880550) (lf 136355549880550)) (node (lf 3178773) (lf 828753594659766310) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1677860873) (lf 3260747) (lf 945859281344233520) (lf 1677860873)) (node (lf 31338833174537) (lf 7600878297068635340824) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965201) (lf 105012487651336) (lf 7583965201) (lf 7583965201)) (node (lf 7852679251) (lf 7674674271766769500168) (lf 7852679251) (lf 7852679251))) (node (node (lf 44533509398537) (lf 3408249) (lf 7231970454783723536440) (lf 44533509398537)) (node (lf 12685090995) (lf 105563585773596) (lf 12685090995) (lf 12685090995)) (node (lf 14430036119) (lf 1098983322371915796) (lf 14430036119) (lf 14430036119)) (node (lf 141303956283625) (lf 7231952416195958210572) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 117660831105064) (lf 9002920942854914785348) (lf 14429642887)) (node (lf 138001260109995) (lf 1117024657037197352) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 860290895269298232) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 6936804515414115024916) (lf 2105583) (lf 2105583))) (node (node (lf 121506572181645) (lf 783705503087001616) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 7896134310629814681664) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 1099005865245966440) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 7231970444888118886438) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033385995) (lf 3539285) (lf 1098987168514752560) (lf 5033385995)) (node (lf 15772016811) (lf 116558433779736) (lf 15772016811) (lf 15772016811)) (node (lf 133605361361107) (lf 1044909887320743944) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 7748515291257270468616) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 936836693155233932) (lf 3408255) (lf 7453376419664914595896) (lf 936836693155233932)) (node (lf 16443220117) (lf 9150512887853136592924) (lf 16443220117) (lf 16443220117)) (node (lf 67626206978123) (lf 1098983323579875366) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599003) (lf 8707745985290935238668) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893321) (lf 927848737836482614) (lf 8560199086184591867974) (lf 10268893321)) (node (lf 1548475) (lf 138550143057966) (lf 1548475) (lf 1548475)) (node (lf 7852630117) (lf 945860937725395004) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 7674728321559367811092) (lf 17249050865) (lf 17249050865))) (node (node (lf 778255) (lf 7084387473004291375120) (lf 778255) (lf 778255)) (node (lf 5436399625) (lf 117661971955796) (lf 5436399625) (lf 5436399625)) (node (lf 16980484331) (lf 666607514862911496) (lf 16980484331) (lf 16980484331)) (node (lf 3359023) (lf 909820588183650346) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 872488965) (lf 3326269) (lf 8707746001783609655338) (lf 872488965)) (node (lf 12953329821) (lf 9298113855443775946768) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173196812426) (lf 9150566958536455831630) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040714415) (lf 6936741458422261956616) (lf 16040714415) (lf 16040714415))) (node (node (lf 1206980094371930116) (lf 3162467) (lf 8117414167024857743410) (lf 1206980094371930116)) (node (lf 855780147877691534) (lf 783712100156768284) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 891789698409218060) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 9002956938666584981512) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944596496403) (lf 878297595049787416) (lf 7453367414664683094076) (lf 15944596496403)) (node (lf 35737953558553) (lf 981884780365135912) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 103360468844592) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 7231889370199221420052) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 16107724912) (lf 9003056057440805912656) (lf 14698111123)) (node (lf 1581247) (lf 9150539923744552026166) (lf 1581247) (lf 1581247)) (node (lf 1908841) (lf 1098986074036666436) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 8707800032884510294036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 846777889042399280) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 837753097467265048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 105015306608690) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074449) (lf 1098953083654111240) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13892722831) (lf 3441009) (lf 9002902918560800620594) (lf 13892722831)) (node (lf 11216124826914795094032) (lf 9150368772665060474908) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134705007206597) (lf 860290892853379092) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926621122617) (lf 6789149493632830849036) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 954848893111279762) (lf 927848736091652124) (lf 8560280145480326545468) (lf 954848893111279762)) (node (lf 136902151184537) (lf 14362001448) (lf 136902151184537) (lf 136902151184537)) (node (lf 139103053717661) (lf 129749620613168) (lf 139103053717661) (lf 139103053717661)) (node (lf 9335178535360133824700) (lf 1044916484390125588) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280076) (lf 1117024662070427760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 9298113878533520130106) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 990906273606893648) (lf 1925227) (lf 1925227)) (node (lf 3326229) (lf 1044926379994775590) (lf 3326229) (lf 3326229)))) (node (node (node (lf 84122371432583) (lf 3457359) (lf 1098981670956531760) (lf 84122371432583)) (node (lf 57728186064937) (lf 9297978751853001097240) (lf 57728186064937) (lf 57728186064937)) (node (lf 132505178595473) (lf 846751500964691976) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846332147) (lf 8707691939896383438856) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849072136) (lf 3506553) (lf 7748479288848530505784) (lf 82209907429036952849072136)) (node (lf 1548467) (lf 8855301932278463594524) (lf 1548467) (lf 1548467)) (node (lf 16711868629) (lf 860288695038050342) (lf 16711868629) (lf 16711868629)) (node (lf 17249018089) (lf 8560117989505461846028) (lf 17249018089) (lf 17249018089))) (node (node (lf 13745439023113) (lf 878301994572759086) (lf 9002947964452679057476) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 102266258800686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 945860937456959544) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 8117396136133673811988) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939732) (lf 9664004112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393151111) (lf 9150539929242110165056) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 630578717843881992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211559) (lf 7748515307749944885286) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11476770955) (lf 3473751) (lf 1044949469739221040) (lf 11476770955)) (node (lf 1400973) (lf 136349643374616) (lf 1400973) (lf 1400973)) (node (lf 133605361344659) (lf 1098983321566609416) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172250681428) (lf 9002893888271801679880) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1812111379) (lf 131954482479139) (lf 8560181064089500958776) (lf 1812111379)) (node (lf 31339772796967) (lf 8855419025868775440412) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 860288695306485802) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 9002902897670079692812) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876937) (lf 1116999922186387510) (lf 9002947965552190685254) (lf 10268876937)) (node (lf 16980091067) (lf 9298140893534214635566) (lf 16980091067) (lf 16980091067)) (node (lf 7986815079) (lf 1044938474623066172) (lf 7986815079) (lf 7986815079)) (node (lf 2105593) (lf 8707745989688981749780) (lf 2105593) (lf 2105593))) (node (node (lf 1319055) (lf 105562780467216) (lf 1319055) (lf 1319055)) (node (lf 7046995977) (lf 138552693194836) (lf 7046995977) (lf 7046995977)) (node (lf 7584211051) (lf 7231790284410349322248) (lf 7584211051) (lf 7584211051)) (node (lf 3227955) (lf 7231925411090868355114) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p33372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc969438b843e0e2a905c3a324154bd630a8650a5e704041629255025d4bc607c92ef807a092a3e2c8db0f890a8e123824d0b2a0a8a976c29f018a02f403047e791b61f9a440c89d1101202646d8808a5d7413c3899050a5d3185432552e784e60d6a972c22301f13fb641c88ce9e273c4c7f652e38f7a233a970c03d25ae092a96fc5990b221b9a96ec5f30add4b6e0d191eca5b301142cd83eca5af0314060801ca5ab159c00a824aa5a70e8c355814d06293b3679e905903663b327efc6f70a6e1cea242c3cd09093c4e9698f13093e3f7a969c49709263c42968c3a5017a47d2967c21306ce4b360c781bca597125c8b052c9893e125c8b152c7834602e410652c5831e15149618467110a221c47a88eb0f9a21ec0de81e709951f5641787d4a587064c378846709f14b06111818aa57f1be41ae52bd8b2216ea95dc6110c1e15ba529c3a3029a0c4246cc8db11b128f652992bb14820c8451e52bb865a0c9c58c4a53865e0c941958a52a573029c0f14defa57237bc0db81b91bb937be70481b31bdd16de2c885b6a57337f46f281b51cd129767d5916d092a468a242c66d0909292e52e8a4aa56f065c05281daa56b1ddc2fc87389fdb3c5c7f684951fc944f67b8913d092a44aa959d06f1e8612548454485823212125c7c567002a09321afc3a106bd2c860fd8203031529c601c80608feb20843fa4a5d94ba0ca418f8b2094bb2cdc1918b8e94972974525831d14e14ac60878486a55f005403052ad80260182955c03904994aa62cc85950ecd4a9e139835c858b08cc16252a58436062a951c3cd021e1212950c6f906bd4a7e5e98aef06ce2eea916c77724594a763bd83b6a5370f3424252998bee15ba94bc9270652264294ac17f00cd4a4e18b814d02aa019a948c3c90b1e0fa2947d15122ae10948af51dd8b2209223fbd1dd0fed4a36058829886c30e841b0528b87421be41b0528983320782943c21d014e03da152c3a505494a161cf821f07654a0e15092818c3a18642b7527f846201bc13843bb8f0e0eea93ed27d1c5a034c762527d81aa035c6f1527b8ed61c728e9c3c30b96474c93a5279804e49ca93bc3a10cbe198c1ae5275846201e413852738af20f4241cc89b10711ef644d87bca4e30cbc340526f877e06d4904922924db20ec3dfc8210f7d49ae74d8ea3092639e2934c5630aca1c128dfc59b237d499e2c89244a4cb02fc2245263873e1e1c11683b6a4c31e1c11683b8a4bf02f407b438b871649763bd83b8a4b71db41d5525984520ee23a0c0a7014a1d0401e801ca4af15dc38985eea4ab03ec3db5253a48a1dd43b352438456490a928c6d30dc21d9a3fec07904dd03ee47187fc81eb03ec0ff80f493d30ab415b89e8a49f02fc079524d8ade1a1c2fd524b82321222183c39b060d20ce3cf8832a493020420d524791ea1fda3e7c8eb0f9d491637a86f30add490e05e80f8a483020420e523f8bb2106437d856ea47b0e7c1dd523b83de037291cc6f70a6e1cf28d5c0c9235548de040841ea46b0e4c39f5233873608dc302829903e60c22918c6f103260d42917c3a10e0248b63078766a4570e84381876683cb02f411480f083c7078c0fd81e4a433158490c85eea453127c080812ea44f0ca41918b888f3f23943cf522581d60192911c6150c9d488637c8766a43f21e447a87c0a43b1c442f7521b803e034c04c52199162238c44f52178e22127434152158b8a17aa909c5c70bd548462f7920f906a22ce46988b2a41b1c4c34147938f262334341520b8d6a056418a485190a2238c41852098af600a424f83d0a40f190431d8766a40b125c081812ea4070f1432b810308e11eee45d87ba8daf214447187a08d9b1b3436b8766a40306d404f51ff828a1a748fec16d23f71b248fcc7c9113a237a8fbc6130c9d47d630a82a4a3e70e6c0a1869f06121b248f8c80711ea23528f6c6f70a29194e36886df0ecd17c61e591ec8bdb010412645578be2155c2f6464d8c9a1d5c32951ef8b8a17ba8f6c5dd011610728f5d1eb1ee20bbc7ab51eb85ea0ba47b151e985ea0b7c7aa51e1a3c23b228f3c70106b947962b786210cbe1d9a8f1c10b021208328f0c28920d946ae30f844890b30e9415148458c3e11323a0c1c1039a0294106810910891cfe39f87530e812116054801d038207348d547e5829a0ccc0c5479b8f361f923f1c7e3113621123f5c8590fd5477e3a8863711e6477647a88bc907b238c428478b8f1620f28edc8e30fd547562e391d4a3b3053c106486d8b8e171480a483f8f2621b2400c79310011e363c6883ea3af2154469886aa3ab22c42f751d3881e47463cb87f2a39f17bc8e6c85110b3238c45847df91ca1f7a14fc3a5053d1e5e3cb8858a39712ec1eac3c707a91f7647187dc87a70f1c1e951c98ffe1fbe46987ee8f63230c3d8415382a6055c00e51c782aa054400e51c58296052400e43b9873e0ee28e1c19b0a29470605882af01bd46fe022824ca37b203c47a88e6875b0e5c1d651bb83fa080c0f051b9832e066c20f51b78eae0f241e5844ca36b07fc10281e0a3631264246911093272674233899a92c31d643a9819906bd24368d88993121a0acc4b051b1a36225b41578916a35f46bc4c851b3a36618ac313905aa36741743169140a3630ac415d8906a35f259c158899ea35b00f48d5c0410419) (ReplayFast.packedGroup 6 0x82418c53d580ae05b238fc6eb0e3d4f4e1598634a7a305b49e7c7c910154ed69da81bca79b1d6c35786b5254614529e5c0691c591d464068750a7934b5c15253c7879a0f2c28953c581920a929e1c19903bd4f069d9816ca6af4d5c42e53bf833e08329dec7870aa54eee3a987570a2e4ee61028448a76f1f540df53b58fa62052478c18f0dda23c40df53b38f8a1f5a9d8c02d0b0649ba9d7c7d50e394eb613a8858a7570e64407879906a205041618314a753064427c52e781924b9a9d3c7ab10754e963ca87f2a7470a0c91153a18ebe1cf29b0c22126c14e7e939801c80c349cc030539d840a03e29cdc7c5104e0eba9ccc04309ae165c1f553978bf2193a9cac19b0a6607829c9c0b901ed4e460d2835e837704940dd538f875a06fc9c6c7d310554c7e3bc931ea7171ddc2fc9222a7131d7499853878a921cf29c2c11d02d14d8e0c79362a70706540cb801ca6c70dac9b15381828605b292ec22924b9213e3da884ea54f16b402c92a6a6ff0664945537d8eaa1d6c39e537b8f5622e29bcc7790df21cf29bbc4eb00d14dd635687668ccf199c3b35373843e4dc63c283b88fb3103c3cb87d8a6df00ec031536d8dee14c439e536b84e64cc4102928aa6d3063c1b381bea6cf0db43b683aca6cb063c9b1c6ed06a54d863c18552a6bf1db41d6935d8e3e4d6e4668824a6b304cc00e535790fa13329aac05701bd4cbe3b9932ea6a71f143d75351a48e1eb29a7c20903154d361d5934ba5fe05b29a4d1c7062d4d1e05b842ea68b1c0c28c5343824a05a29a0c0a300394cfe1ec86a3267b051c266533b844603c299cc14d06294cde059842f07f218da99ac2af016203761d6930b01b94cce05d80f8a66309cc42c532fa61e4c0431a48f18e3e1f563ea88f0a65b08ac05f80f8a657064c3788352a653064c27d5327829a0c5a992c039049548ee91d81bea64716441255321831201a298fc2210a7a154a98ec613017e1944961844aa637066c28b531980b2037a98bc49722b14c562cd83ea91df21344775313834a1c0c28b5311824a06f231cc1670f96223a319c6390e8a18ca987c213261b1dcc1d6530b8f6620aa984c0bd10b14c1e05e92f6a60b230431b53038c060f642175301905a231a97fc7c9105510161ec8404a5fb49cc03252fb83221bac97cc46709f148ce91980dea5ef185442c52e78c3e216214cc60d05314b162c892aaa587163c2dd52a781be48cc31b5293907e20da946c6eb09f10eee1cf83ba8feb1fd43ed5283843e48f2939c035006e0832937c7950fb1496e112923ca47f07e445452338f6a231a916c613089548a60088060a43b02cc06f521789263cca900c615054147ce28f92c4a3d30e8c94951d3874a4a0a8e0c2ad2465292e0129200947b15dc90b49e98aee487247ec32723e523ee1d092e691f3150c96148f78dea48b247ac07923a523ae1ce928c91d30e9495348e5947a292a471c2b913d1236e1cb925a91a70efc93948c3805249ba3fec5cb0ff922761e5923e913700a4914488d85e647a21d7c397075d09b6118826c84e308c4138426f846209ba209c3c3082520be10c91c086130e6c184423f845e08fa14cc39d0531103e1e1840e860b0e6c182434f87320d3a135c23104d50b1e11982c687570e5c1d543d1877e0f42237c3c508dd0f6e1e083da88d70f142354473878a11ca236c3c508d913ee2a184fa905b20bc4164817905e205a406c82f10191f2e41787ca8f6b20bc3da41f9913a07e23e9c89d0fa5218644e8860909b227444647b3913a1eca410c89d10991f2644e87c8801f2084007481f9042207a3d5c8210f55201641088048f2b226c3ca48979136225a432c89b10c91ea644d87a890df226c43748c19186230242fc8c310bd1fa646187e890eb236c43a487d91b621f2425c8db1095233647588e8910f23ac443481191d62042452c8f511491e6647a8798910b23d4442487991ea21e242dc8f510b5203e47a880e900f23d440348bb9176233244ac8bb1129207645d881c9127234c449485591a6215240dc8d310351fee46987fa8f4b234c3d247f991ca1fe244fc8e3113d1e26471878890cf238c433475191fa1d42479c8f70ea122a647d8750914f23e43a848a591e61d422b0c8a50ac1228e4518560914322842b0489f913e15823edc8a90ac11f66453856083f31f6c0fc47d78fb207e23ccc7d703f1003e3cc800e8f2b1e5400747918f22003a3c7c78f001d1e263c4800e898313041ea435187320d421a9c39906a513e62a184f8898f151426344cb8a8a132a264c545099113362a284cc885f151c217440d87861032208c3c30821102e1e1840a88e30f1423852bf87424afa94ec39f25390eee11683baa5430e8495052b1879a4ac293ac5cb24e949261e59248a49719b49255237879648da904c3bf241148c61cc9230a4830f2c92051f5874a47d28f3c3a123cd0a861d282a0854f0e9415344218796108220dc3cb083510661e5841886270e8c189431787460c5a18cc3a3063112061e6848086c70e841b1435d87420d721adc3a106b512261e6848889070f3424143eb87920faa188c3a306210c561d1831487db0f241f643e987920fa21f2c3c907c90f9e1e483e6883b0f2c20e441f8796107a243c3cd090d0ed61cf83b4876f0e7c1db43b3873e0eca8dcc3cb23714b661e492d8a5a7)) (q (ReplayFast.packedGroup 6 0xbfc6b34d13820e196c238400b80160b1a686c82d11c132fe45d88b4997b0b1c40287da995703ec40c4ca38ee20eba64ac5690d2d322e5628b8906ce2e12641c58f19c10c0664582e328f230f416f82d919560c046ac8cbd1abe34346ab430199560b7c64582e505c651e461e8301193635b413f8d0328d63482180c301190632fc13f8cb528d632da180c7590bc21d7c39c8ca30602343464a4301835e0e7c13f83011a0233e4389825107522ce2180c1030cae127c01481af074a0e7c6868d1d04a20a4468983011615344e1d183a5160d34369068caf919e20e49044ca3994635dc13f8d2f28d63432655c2d905be0b946578d831ad609fc68b946b1a81322e6458cab05b2359c16f8d8104fe344c69e946b875206bc12883a5073e51aa645c28919160b646494c8b85be0a0464581af074a0e7c64a8c8d04a20a441d48b0aa8f351e42bd857719360a246cd5479a8f215e41728caf0512376aa3cc2e51b3d51de00b80a8a8eb0f4490785eaa8e7152407b5471805a059402e546f8b8e17bc1b59274a41b125c32b920c8d03124c340546d8d821a02a35c291161551a62e389e8a8cf13d4208546587e23492566c3451599312e6258023003e326a625cc65004e312aa30d461116d518e01c944ea8c31ea4a20545fa8521fcc3d4942aa8bb198494d4c698c9e16d20d7c1af07460e948ee8c68a8b715a413d54598db616d2a1fc06f00e2340ca1f8d88a86f190c2da4c6987a631a40d74dab89524a6a634cdab282e50dc6348dab282e3194a1b83f91b0931a61f883ff18d136ae6ca94371b56505c1f98c74a8af06dc09754558ac617eaa29c69728a315a42fd544f82fe018aa26c14527da4f4e8fc81688fef0acc9e987f711d52e7e18e8b9ea897174492054498e621a5aa23c8bb0d01511627e8480a8870ea41b9544180de0262a1fc3a1074a50f62ee808b04f550ee2e5840ea873158c20e543787460e942cd8045049d50ce2e89236a85f018c90dc011015133de9c681bc99e710c42f84ce389fa48da670c4cf19bf00ec1f54cdd80f2172c2084cdb80e2486a66cc80b0f9205a2259c4b307a932c60c08340990f14845ea4c518cc21a5a25fc4bf07a930f61d083a316db046433682d496bb17442fd4ae3916617a2566c003000a09c48e482c6872b22f431b430388be03e20d7c75f07421d641d2839f035e09fc144828519b633646798ce10606337c17782d919ee1ce466e8713068a2cac5b282a917610c0e0d7828519c209fc66c8cdb05120e843b28759074a0e7c1d4839505ca33741a28b5d164a0aac156825d13ee0c0c5d6439599c2336c1d48cf30ebe1d943ac83a5073e33dc39c871316da2ce415582ad04ba281c5f3830398a203ac32741af990e50bc658802519b62b3466f8ae319c20e3c16f82f5050e09f41c68cdd19ee33cc66c8577035e338c32c810106020b1440180fb0f7a2324096832d0d010c06190831f286906be2bb8101190e009461e83a1072a0e8c1d2839f286606ac0d78ce324e22c9458c8b0b16720d341808303052a0a4c386923ea4e319640809437058a200c07d87bd119249c4096543786460c94a1ac12d25c61a02a19c02507460e7ca158aa515861e9c19187bb02512b8e66f8cdb1962321c1008207073e0d940d983a903b62b5a566ccdb285e32c4643875f0742080410383a5073e0ba417782d919c2076c67b8cdd036650cc5528acd156a0d141568cd915be0a0495a8ae319e550ce67083a1074a50cc1408cd9068a2a8c1548ab2a86733dc670875f0eb20e9467987390e262b041548ab095c71c4c571542f99b60bcc67082e319ba0bb466f82f907420e8c1cf83a9285e50cca1a828119b20d145c1832302fe2982a1acce119be33dc3af875907460e7c67987390e262e44191817f14e550ce1798ce105c6337417c8cf70ebe0e843ac839f164a0d1466c828119e650c639c8713167150be643820b04020e7c62880f101a209744ee542d8ae218a42f5542b80de0272a14c34524ff171c93f542789160f52a12c4cf2545508e26794218b1e0faaa0fc65b020e11baa0ec4b907a9338e245849f07aa338aa0dc6590d01506633092b0a82f0e8c1d294158072091a9e9c60527a548b622f922ca8270e6437688a481bb1dcc10c82bb01b9199e3358666a75b007496b93aca8231e0c11584610aa5503e34e86c2a81b1d543b0864aa8171a740a284cca81308941d95407834a1c0c28a5405817202ec00e5403832e0654a00c05f00394c2e98583aea7ff063c3768350a77b08b49de53fd8d660c629f5c6a3028e0c220f2c229017a07949f58858a7f7051434e84caa7f341cc1f9906aa7e308a49f853f786761e0491e48f186d623c29fad1c7003a0b2c18a53eb8eae4faa0f2c27f03c94fce19381430d3e0c229f8c38307654f7e46a818f06d61bb49ef53ef82b2136a9f6c69d0d8907960f293ed017a1d5c152803904520e0c1d9833900cd044e08b811304194d965a38b2726ca2a9a9f6c22927d70e0c1dc525d8022019a43bc38724b921ce0cc837903b513e6251887310ee22143e584f903da059a9f4c3a1033208329f3c5330aa54f9602b9380a7c7187c064844aa7c30d4c4088824a6ff0e049bf53df901e0d4a994c6f126514f7629e8221251148ee10887b30fa648ea9edc0c504820a929e2c61f27894f669738462a7af) (ReplayFast.packedGroup 6 0x152488b4f5b9ebe15247ad55ab8b1616d2a73c61b29cd563610a958cab531da433b86c4ab4f1d94ad2d1e3027d52de29e94b6ab470bbc39c55a1859a0c4aacfc3cd0cda15baacec2cd06291d0e19993388d970b3499c46c78d961d0c36351779d0245dc1ff9144ab37066c0ee559986d21bb4acbc6770e39565699f8b3eab2702dc981c14726051f5638e87d503794c0e1ec86a3260556467f38fe0ab1f442487c83f121d553c6a78917107ea4542203c5af080d4bc699292f08a6f14dc98d558d80ae487a3c7c78f0139562e9e986c4ab1303649a993e4ab0f005c00980caab0b056418c5373870a4dcaac1c339247954a619c925aa7d7051c26553578b5254a2317c62f2a4e1b2a3a8c39b0d461d449f55303a6ae10ba90fc1452af221fe90f816c90bf050c1ec86a3099a21fc441885f0f964c0c0f4816cab0353c48af5579828a55e2abfc2c9293d55f60a19500aaf7145c288819f253555e61ec869d099955de46688d6aaeb14c428b557390120c22ab8c1f3085d55762d4955caadf1a7c19386c8aadb4ecc0b4556b822a0832ab4c69f028647f2ab3c7170e26445aab2c58907b5558e0d2819d090d55860b691f90d89557e0ac8316aabb1dbc47e518d9d4a45bc1f9918ca93b1624a4e555b867654c2aacc22b01e1079e443882482df044c243416b82de079c0b5555783da06f2aaad54d008a187c74455538ee24d32537c32f14dd384eaa88e5d04aa384aaa8c2611fa7094c7e9534d842e4d32aa7c03709b55536022824aa3f71a7c8fd93e4aa97085ca9d55338eba1d5ca994e8d9d1a3a9c1f88e7eaa93010c26b83eaaa8b18a48ae4f9faa8a3e7aaa3cf7d1cea3ebaaa2c62d0c563eb27cfcf9f0c523e72aa1c69f028648faaa0c039006e0c62a9fc5490e6d54f61ec8405099a21e4424553b875652eea5d8826aa730f642665537841203c2a9ac3f907fe453aa99c5390e6d54c6114923c9dc3397c0688ee0aa5f044c244409fa9de02f4310409b8d3e1b22001c09f0006026aa96c03b252154ae0cc835e9fdf3fbc1298ea6aa531dbc34f862f0d92549e46c88beaa4b02f414f55238dca16f2a90c1fb040a03c2a8fc21d03b554762199240aa3700ec1f455198cb204041635517804e5282a8ac101292d544e45288d50d894cde22b9336a40b125c902546d8ae651b2a6bc49129ad544603794d28cf715dc33d547184ae51c2906c5772419034e00f80d28fef18143fb53e5842a4f9299ac219266948861d09220a92b0094a4a550f804e0f42a86c57923dd520e2b89482a607114498152fb8a3e4beaa12c78524794ffe1b593fea83312aca1253e784424f9a9b3c21326cd4e561109394a4f30efc93c47fd84621ff28e0c3250d3e4702258c4b1283148b605f922caa1707ec10280f6aa1301bc2e3826eaa0f13f420f55058db64af2a81c58b0b1a1d9aa80c69f060d53fe13994a2a9fb14cc9b054fb80fe01ec42c54f9802e03b40ea80a8a9ef1d843ae866f257553d62b385b4a9e7010c1f3517d840607f40ee51478b9a15ba744c59307d13a0e01f820c9ceb126424f8fa89ce339c473a917d07f23a2273ace711d0639d41fa8e7a9ce339c48be91471d1139c67418e70a28f45f420091469d133a248ad517d87fa45f2a78d4f107e20fbc8cf54f1a31e0fec8bf423f8b0608fa8bec3ff07e645f2744c40107ee4532741ce891d2a0fc47414e8987f60fbc7444fe787fe0fcc7f354ef817e0832a76c21702d153ae1e4859b248924ae495856ea9d3224c43553378c0602cc41588290f662184460933701bd539e30b856ea9cb154c0fd81ff0a2e1d7422454e38cc61a5aa70c0890a0a107aa6fc7570eba1cda9dfc223258e4efca00433f8f020cfaa6ec22b08c203daa6dc21f076d4da61099368a92f1964162522580724892a33c4f5292e519aa6cc18900cd531ea6384cca9af06dc38a9204a9ab08c414887fca9a706e404e467b8e2219ea15fc291057d534608382c6a74f0f449d3809ca99f196c17f82c4a99b00e403354cb8d86532646c88a6a40b195c9719204806300c43c454c790fa1f5aa62c32f23fd530e42888d2a983129c1ea47938f2620daa5fc4f5091a2fe2a5ec569091151fea3f883aa977236436454b5857652d238dd35b0e3552e609692e3a5c61a0aa5bc3930e7952d63b9860304321154a59d305075d1e3e3d2878ea60b4c1441454b1852208faa57c10f0905492e1e6924aa95b174420c54ab80760f9aa54c69d028a1dc419683af104e1f1443e88d902da529e26694a587f21b22a51c703034a0d82530c36d06d62982a50c5c528eb15e4a3a433f844a0cfc91e5315808a4c52a4fc37b254148863bb9220a4ab49541634dab822636aaa4ec033047d526e2dc85bb0c264942a4cc6e50b75519e0389466a4ff0b1c8e4927ea92f157c238549583664812a49c6f70a215246358856ea91f174420e548d8ac6092a2eec5dd083d034e069809ea9170344a44c0710131521e0c38179041952163a88308a907171431385ea881f01c42e2840ea41b48340d988cf0f7a48123edc6f90e711e6e3cd87daa90321c4a3fc7bf02594fbe35a93eea7bb004420e51cf80e217148e7840e8fc30e049ee427984f206841ad42bf847e0afc3fd87e0a8fb0b1c44d947b86d61a0aa3cc3ab1a1a1b129c7c8a511aa1b226b5c213271d357e46c87d09a2f))) (q (q (ReplayFast.packedGroup 6 0x2f1cb2f8b8f00821fd25c7c59504911fd63b082e5062918c6318963a8c4317347f88e2d20864134820823104b60f042c085751f6e16541268b8f0c420044940828f291e195482285cb0fea1ff2b43d525171e4a0231ac6352c755a1616492be96532ca459a565b9c5a413412d8fb6a00f17142e3900681e703cc927965aad07290c596831f1635555e0929556ad032d14596832116354ffe3ae875705ca4ffaad1c75d0eae0ba4ad153018b2610dc3104631a60218c2b3fc635261959f65508aaf26ae2ab2b3dcde307fe3b5ab3cd04d2cef41041ff8e2caceb016c0b64df189320f426f4cde907e237c28c7c3ff07e6463aa54c217295118d69808634a87701e4a1d5673a5b6523ab38c499091a3a7ab37c7652cdb044c94d48c39d9e42548358f3f2072230c846566ba0e203d2b34c229070e4a72b33d1c5258159965878b3105622d32b31c023294159865218b45065a2cb27aecf591ec6124c7ae565f8b2a092aafec4ab2bf94446b2f849f092a4442b2fd0f5092e43b2723c6570cb2391ab2ed65d1bfe381c2498e0eacbb597424f84951d3d597673f84971ced12b625695fcaa6754cc9594f379e6e3cf479994bf1e7554ce24b849f20cd4e1e32b8682a0e34e1ca99858b0eba0e3c95a90618d2216ea719ce3320ca41847184e33a0e241841f78e32a0e341c471a506187ee0ff48305533ab924e1e14493872b6e4e741448765045654cc07c94ef07aa596e05d8e891ce154f62d5953cac9f0e3cb27565987a64fe29c3c75d0eae0e3c9c3565787a65952594cb2906ce2ab2b2ad6551c6a41fc1ff9064acab59541fd84011c61595671d83fd20d54fe69fc8e3b1c660fc471853f9a7f20fe41ff9060aca71d743ab87390d1a4aeab26c3672c9944268758e5707fe4422b0dc5af0b5a303289cd1391cd6398c1fd8e66a27344e420083ff224144e689383fd227119b6336961aa0e30fcc8385651a082410c1f98e2cac7341b483a83f31c7941ceb28963920d60fbc8395651a0ca41c41f8907eac9f1d743ab87390d1a539a982c773260a4c3ab17caed08a22b92ac0c22301e658bcac0564d831e35aab25c12514f55926ac783fb07ea43a2b23cbd317962b5c5338bd117121dbcb22c125041e0c9cadd553d8ee254f41d756438eca59060898482ac7f16a431b416f8eca05ba4bfc85d12fd3e8e7d184931ef558f63ae875705d20bbc39d563b8ee60eba4cac321065a295242ec995065a217231ac7730c69485e90b8f3aac730fd41fd90609dfb0fcc77e41bb841e06ea318c7730c6158de3ab87612c6b1a4437356338ee618c4b18d301261958be0fe820901e5131e34e84c6ac5b043c3374bc7871e1d743ab8739160b1a34940497f92fe24c256acb0506d20db456a4b05960a0d9c5e35239872648e2b15c9cb140d58a61018209011a4712b13c5d508661062b12c7650bae09ecafb8083041954f668686c69db73b6c0688e56a62304f40f149f78a424c424e6c05708ae16a434e81452a79272e4e589cd06d627da98dc5332635588e4119600ac43015c2a48e0893970da41b689caa2db457c2a4916cac3f136c27855fb8eba1d5c29c95faac3b17342fd436186ee0d82af7c75d2bde4aeab0dc119090d1cde2988736ac3339841f990f4ac2f04e495254c78d460f640a394c6ac2b1a7c190953aaacb00ccab2558980ae5622b09c53b26c158460fd8552ac1f0f7c023560d86da54eab05c5c52431534632c94d0ac130e3409b81da932b2174190892092ff265418f897eac0f0ddc1648278a96f1d743ab94b6ac0b08ac05f845d01ed580e3b983aaabef021cafb56018ee20eaaaffc369159d57f6087813eabf71a5439d462f8b521dbc317513ba27618a489c51f18d3e026c8f88304abf302fc223553b8ee254eaaa5c7712a9557de2eb827aabeb087405380f0abe7164c1f2553783fa54da0aac0bb02aa011a5d6cbe715be0dac5d64abf957e2b82af8c3cd29cd57be1c7868d256956de0fe95b6abdb0a341af827a957f2afc1588b00ab67159cad955eb8eba1d5c2a4873aabd3175420e55e7a2da469c1f8918aabcb16a4af1cea12bc346241f99168abbf01f403d820ca47b062491e5571807e0fa2266c69d07b255c426655dd8cc21442ae3d1c52b8e0072aedc69d282548c61619230a73b07ec9ce55d98592527c1018314abaf005c09f55d5896a1294a7b55d38a765042ae8c539282156d60fe95b4a94f0cb4a5349258eba1d8423e8924ab9f0cb4ade55c3ab861f02ae6c38724c14f4e9e986c8ab971da410781250cee56eaa95c33107754d0e107934292e70b44a95492585a219ba42ec925064e25ca264c33b0775100e1ec8145268e21743e2884b10fa059c2018495099157262c585b8ab03062c09a9404aa7f1d743ab863d2a7d53c6a789580ab8f04d40c546cb86661b2aae2c21306da236c68695a8ab8706443cc55c18aca15a431055bf870a4982a53c1450d3a085c3b8836d11b64d34413887d11b2529aaabc20f2aae0eaaadec125042e0db429088db2aaf209c41587c50fa6555aaddc1430d3e562a655ccab06e14e461689390ab730c541898155049556de10480f8ab6b082407b47d58a421f52ad9c56b0c4156c60cc837905920d7aa99c6952a65555eaab8168a827504c376836b2b5f239c38e53ff85be1ce29dad3ff06d6063c9da55ada216) (ReplayFast.packedGroup 6 0x5b6637292c2ad7f197c32e8766a6330ad410c845326314e8e09b92d6944b1df491149fb944a0da44fd4299816e0a62983d3070f0611849d196beadaf468c3a686c8adab17e432646a58d4e1a942b756d3875e07cc41387c527a95b4610c831f27364f92b67d2990e714b763be92dd0d4a1a1c373530b84324c2ab66c33d0b790cde19b93268daf522436b840ea6174c2c06f56cb857658eab64c45b0c265b1e3c18650ad8b1e04a9853d5842a4f5297fd2ff2c755b0e2ab937b000511fe23f85188a57127490495510a555b062bd889b0cb24b8ab5fc0bd29b95ade30280b1254d2c46b5b8b1113c60abc59a56bd87ca57ccb5dc5970ecd5866a8185b4a207586488156b987e641bab5bd6b705760ac44eb56b796160acc4ee56b5a62a0a9430f95f2a34b123424c91a4ad67007496b803905495aae10c83acad470e3409c81e2ac7f16a430296a3281d468e3b7963e918b147423391a2917f180c3b785a90c6e22fc462887d2d555ac60a6818aa28f451c7ce56af8ec20c5ab56cf872302126c8a456ab90c21332b54c66109015a9e2b285b4a56b4ad48b856a58aca55c2838d07120d2424424f8f3c88ab126c83340dd88aa0372b51d5270c6d5a8628e867714b95a7e01d80649c7341a41ff8e38a8cb3484a328d38ad3b421c83584951e7d52eea5d83aead0f41a484284951e7958260ff8205014e5824a02567d8bb21062a6dc3850672536ab37c2b70c06114431b564fa3664152b1bc6912bdb0e3c39f55eb8eba1d4c32755d98b664912098c77d0ca104ae0988005025551ce2c785b8953f2a7c55682b1154951662c5945895470da455153ff836a06e47985357870649828a3cf7707e23e125d4cad917520dac5ec4b05954a2ce41b58b2496070da458147f5853a589a079c5ad0c65027e128825f1fb501069ab80410eae1d741c7809f0e7a088c14693ff0bae152407b950b017a02e4af6404181e60104075838f20c2027c3ab875d0e721a541ea94732c6e4d5cb3481772b1e55543ab875d071e1fd439c40f3813e01041e4964f2c79027e0209357013e039c075844f07a617dc2fc85e128e60e3c8309637044659a43ae876102fe2c14b13932708ba139427585492b8259bc07984192aaa078c8a3961b220a43c488794bf2225451e2fe91472cf92c169ab82230eca010404f80e702ee08340bf838f01d651cc3ae87610c3e1524af581e309ca13ac3468b0501e6006400d81a72bb209ccb43409fa6ae01041e985f70bf251cc1c790612c6e017c11196690ec205dc144809f2566164c18b959daaaa563eac7964921e20fbc87f5471804251c2906c025241912b60eb84acaaeb1bdcaba557d8c7656aa4b9c6fd12e5557e357959caa9f0c9cabe53918e064e429a3c60d268d1b2e35786ca8a6f1bdc29b554d8d6a557aaa0c59b2a9954762ea951c997b08cc65e52a788ae4a9a9abc38f26ae41863ae87570b165a5c8308738a6af0e3c3ae87572a9e152439e94732c6e0e3c02095fb2a9e1174b1e8549089e59a42fe87610bc217e41e995eb0ce21a34172828105f2019caa0968725722394b4088e52c8e4d5c15482b716e55a06826904107e2410aaa7d4732c6e0104ad1838f0eba1d5c3b096810e721cf434686950a6213c424380670076553ab40c22b00820a2403380bb01ed5556b40969d2aaa2f4ab4ec31d06562e62aaac3251711027e3b2950b013e03da2cac5952aa95a6eb0d8b3cad3310dc74456978c765722547c32906562a3ab49c2b705622c32b30d6612d2e5a4c5e9569786560cbc53356958456154ab49c32914fd568e0098066a8e751ccad1569184ca1f9c413568dad1a2a9ab47cbd117720d9c576568d964e0d9c596568b810e0d5408a81a6ac7b00ec7445473851201040c4963d00ce02eca39535796862c6c9ab8b44acd70aa45b95473845651cab14c593087a546ab13c0392cbd56ce1e895818a4655464498834aa67022428581a6a5b7125c7784b6196c22da41b38ab8a5832c2454f836716154ad68d284951f5d4ace92f965ea42f54cc90b92b2a0e341c47a184991e6541c624e849b20dd2de615482b716f10106838804108c203d27e9c63f01e92afe31e80f48c5f0e3c95a46218f5622e42ab4041a0e208ac5e3924f2b8256ccb45838f2bf61d743ab804109ca56042a495eb0e7a03ccb1382f9050258a4960416f86422c72079d57b291e005c94d92da80835a2c838822b178e493cae496372b820e3cafd876109e20104a5b853d263e4e548dd91b50b9a05bc98084da808341c411595c9071e57ec1ea875d0eae03cc55f968b20e208ac5e3924f2b925704ad980410c5e58dc43b8761071e57ec278955f11ca59ac31085492bd60be4aa88dee957f18bcb45907104562f1c92795c92c6e21dc3b095c12b6601041c795fb09e2557c47283d50eba1d5c55f862101e71cf42a480f28c435a2c838822b178e493cae4838f2bf60f542e6966b05024c043104abf957e16bc7e98e5c8c5f5a2c838822b178e493cae4963710ee1d84ae095b300820e3cafd84f12abe23943ae87570bfa2a9cb35844f0a9257ac39e86710bc218ba8a3c75d0eae17f439e873b0aa61784338844f0c5f2d0c3178b3716260ac4b4640418b2a451c020568d842618d2b45d66b0a9258f2b44c2d90631493e115845d249d2f1e05e80f080831d743ab838f0e72)) (q (ReplayFast.packedGroup 6 0x4f4c6d3854314f629fc33b8a810ef21bdc1c7873a9b4f113c9de81d90a8e369c8fe8bf29b4f59846d34c27889e4ef40ec854717d62ff453b8bcb2dde0cb41ee8c270b6a015ca088a0aa9070f540ec8da10b62365c5e58bfd14ee0cb4a41562987a6365aa74c44f03b2524420b93bd29d24cb62a28bcd17ee13a42758c0514f20cb4613804900ae4cb450654e9a922105c1e581d91b42150c2a2844f091616c4a748c01180a10543bf86d10aa65a541008a0d08ae300c30996f10df61d9aa74c48b089e1ae433b84f1044e154c3bc8c06a923151c2a28beca9070ff4613546d865a369a9e9c49f093a364a8fec5bd0b76163cb764da78e9e07ac0fa874727a5286627284dd0a8621946148a8d17b60cb4613804900ae4cb450c4c379b5a0fbc6cb444180b611022d8cdcd09320f546cb4441865e309a20bc4170a861514600850309fa110420b851b1b42113c297854b0a6214cc1e585470a8a2fb45fb8c0715d2105433b8c050d4a13bc53c81250b62539c225820b0ecd16c60f585450cde0b0c16893b51769110620b85430a8a30042828503082e0764297854d0a960f54220843f087a16c4aa48cdf041a30dc62245b18b1e165c624876688830f94b5e858f1891105e0ec844f0b62105c2208da70832107c04283d31b2e31148fe844b0a9a22aa8fec7570eba184c27196189b4f105c2d88c388883105c2d8854d088230e6044841e984f1d3c0f581f50e8e47f260ac761087a136a220c4170b62106422084cf089e305410587650895305622084d30b62083404295068883105c2d88da10a86110425b8419182a124c5fc4c15988e22ac1f78da69157135c21f820c8883368420b85b1088121962a3854309ba3052220c543246e107c0428441199a127c26e8bf8888315ec249846b107e20dca878c39041a135c1f78c9e882f16c427e85030a0a2194613841709ba15342a584e509c614cc45581d918920f2c0a9820d087e110426d96e3292122be1fe8c7691570f2c45788aa986f0ff461b48af8d5a054c09f84db021a163c45748ab87963684455849f241220c41f786ad10ce11ac6238da7087a1d9a455cc3b11565862634c8372411309e4318da0915f19bc2b748ab8c2622aa356c58d0d5922aea8187670d5b1ab42b748658a06076426e854b09c60f546cb8c452a0616ea2d8cda10b621054431c54709ba14c42718beb0bcf2fd433b8bf28b6317542ec85630b6213741ea862303b236842a184dd0a96138c2da8c491b2e1d9c2688bf9092637222d8c5b10baa17442b1844f0a96138c63445b18baa17442ec81d91b42150c2278c4909ba152c3248767184e13446e483d50926365a22cc4cf094a13f4a83856909010766b1485e72e36368445583fb0a8615142d88c9d10ca362c0ec886310ce11646c886572e4211aa22cc4cf2e2507661fd88651b16020462286270a8e113c22c8401019a319c01d8063015206140bb931f03b207241068d6f087e1c4c5fa4865881620f445894828b6358a4b8d8da111560fec31385730a8e1004633803b29b251b46ad86c129d216c443288aea9d3097c691486590ca53a422c56298966179e1e9971b1b4222ac1fd86270bc215cc2cf8545089e364c29187111b22179c2678d8b0802319cb148c0718061de4324571bae46368445583fb07ea361c6d485232e360f52b91c3fb07ea12cc6c357138a86151427e8c00a83317442b74c258d0622b643788ce8b973294a0c8c9f189a159467044138a8e150c03c85cb082522ae6d083fb07ea10041e98d9d1b0e319c456803b0ae6113c691862d29b2356c360825f184a51b42d888ab01f6219cb918d9119c2133c2b2859b090a4a6c6728d4901fa5c4ab91c5430a8a195cb90c49708e63314083971f85c63522a36c03b0afa0fac2728066984b00eca6c8d5b0b3e30946c8865708d6219c464946c984b151467084cf0b265b1c61248ad87f60fd420083d31b0e319c01d8da10ae6122cb8f8d91094a33846c9857d0b363394a6c8d5b0d820964691862d0b6222b445d86850e2a0a1c6b7571f891600ec32b846b10ce2324a3694d91ab55c762678dac8bcf171420591cd0bcd5c1e205970725255c6e2538da6ae3300ec0335717802604fa206c5470a861032a0ccca5190a506464f571599520a0c688571385fe525a949c543252511ae2a185450cae11aaa74c0d51a45148e2a185450cae123c29194e908d5148e2a18711091e148a6ecc5430a8a124c32b8dd911a54a4e38885229bb34a4c2354db180f60204224440b8a8e150c2e2840a881b01c42064da187a636841fe83fb07de32046ec8db10b1e00ec66f85bb2e23139c033570f836a5c2ca748524ae1b06d4292570b8a861514081846cae131034b83c83d11215c16196958aae07196c16257018ef60ed2b7fc5c508215bf638985770bd15bee01c8064adf350f422456f787461aac3b356f58bea15baa62c21500aa5312b79c2b50ee65ada2eec08b0bb95b9e02296e6ade316cc2b756ef889e5bb45fd845714165a5405f875708955bb63c186130aa607fc22556eba35a093ab74d013203a0fe471056e78b360fa2b72c5630b75030600880c1049a47d2b70c5f12dc21072332c6690cca1d9ab71c6ad0ece19a426d56e181822162b6fcbeb07b22fdab6ed2910b1e55c402291f4adb7164412651bd8ed21bb49b191bd0e39) (q (ReplayFast.packedGroup 6 0x1514601876503b2122c2d886b90d2e197cb0c83d5152a3522198c33124c52b265e68c072b9e29e24cac6970cbe19848e148af834a1c0c1af45b1829e151421e85b1180a053c2a284ef14f116c60a781d909160f5422793e702ba13c436d8a47082e337c30d94e5089e076436788af2456151460385b1176922be37b85310ece08042a9486386da27da26cc58f19bd10f62a18863029f150c21e814f09c630220a7c48b07aa13640a784e5018e02fc457899507de01a4635499580c6319a457c3fd07ee361a26cc14f03fe113c2a986b90416122c0ec844309aa5afc3b387230d2d105e20b88af1b2d10f621e844f029e265426c8445082a0f2c358820b03b25afc2b744d98eb613649dc4995841608242278767132a0f241ee86fe932b136c2848444924b22c4909443d8ec2053c104844309b6076433095f0882f0fec2008c66829f07645aa841709ca053c22793e70ce21d3c3a581f103d607d43a3843d0892111c30984cf124a11f428d8995163e2bb42d48441154d26565408a63146a29f41b585a924f6185eabb86c2887b138c2458b55082e053c272844f27ce1d3c30b844b09aa10f45d18c0b150228d453395c5132a0e8c5644c0b83b219c43a7874b03e207ac0fa8747163e2bc45678ad7065a0da45ddd5610802552a5d1c39f277a140c3b34b1f8ce20494ac5831b065a0c9c5d18b9b17aa2c7c9054ba393ee0d941b59263174d27de29093af13ed2d56245814f07aa138c227853116aa302a4e9c1252e09105e245814f07aa138c22793e7082e274c2988b558aa607ec8f684cf152a112a21ec4d5087a48aa4e9c14f089e4f9c20b81d909160f5427186170896133c34b96bf188e311424a89d295930764455d6bf0d2d185e24583d51529105e24583d509c6139422784471816133c492847d0a3629fc5778c11082e2eea0a7c44f1592053c4558449088e185c1e4856e91570f2c0a7844f1156133ca73844a9157122c1ea88aa963f08b417083b69593186c1ee844a9157138c2278a9508960f744554a958c2610f4ad58a47986e0fec1fa8d869157139424584e3089e112c52383a3115616ec5aa8d969157113c22584d507461d9c2ec83df09ca0fec2008c67152a30e44554a47889e112c1ef84e509c62b241fd840118ce291c54ac22b00c5291e227844b09aa0fec62287670bb2167c26b84e5029e122c0ec85430aa622aca2487230c923674382862727d20d6454a8c3115fe2e8c6198a472b952b26227844b09aa122c0a784e303b22b2458f876696ab372424a848d19a237342a688ab23c6071409f4b1f8bb20f2c2b74ac9840231242a985b5289247da0a7c1d916aa1a240a785431811053e3a381f503d6150c3a781d90cc2198c338814f09ca274cb5f843d27de291cac58a7a948f291c1978327163d274e33086630caa150c2a281af188e30fc61d810708e60bc44388c41100a533a0a7c1d90cc2122c4e9814f182a5afc623849507aa31124e9c54303b2198c2b489d314f5291e18d920b14b60c9452349d3823a122c2a1812513a60c6c196832724162e349418ac893a70764338874f0a8607ac0fa87470d8a237c3e4816d27aa01241fe8d5113a648dc9274d5184420f5491b91b91ab60bac0ed4b55889e112430984e303b251645aa81d90cc2198c32a8d5096ab0764a2c8d490a8630c42d78b549a93076433086630caa354431383fb0c5a509c6a493d30a8615146c58d91193a041c23991d708194f4e2a1854527a60f4c6c58d911a0a041c23991d708254f4e1418d3e9aa3150c2a28db91aa23724083847310d621542058413081a5c546ea53bb879650629dcc205087e14628fdc32723f54d769ae83aaa71b4e341d55345888a111c3b0820909b536860d1819f0039249628885130eba4ee22f3c58f09b516c62908417824a105a23ec1a52689105e0f881eb03ea0dac9dd81bc83b3105c2a2847d0bce13a449285b103b22fda2d8c44f1816151460341d98bce1dfc227892527ce13bc274847d082e07646d085470a8a4f4c0fd81fd03fe153411685170a2616c43ad875d090a1b942248315150a2bd45eb8b9d063e56f29e9c5e709de11f42a28a7908fa179c3bf844f124a4f9ca7284e907aa520c9e9833b06ca0edaa72c54515d1520e2f384e907aa11f42a293d306da2f329e9c12503e207ac0fa89f727771f443e2816707fa33149dac2f31add249623e892498171de460545e788fa36842a285e7124a14c42978c05180e19dc5fb49258a86218e2a28c008bcf11f42a185451802105c22785e7277653922f3d49108fb138c20b8da1089e11f43bc88630bce2494605c5312c2255d2492c5470a8626745f78445089213541ee820b248a1d9a431d3d309ba0f540ec8da11b2e124c6e483ef2e39179e2a385432b5655f430994df10c62fba23ec4dd27a6138c20b81d91b42151c227847d0eae152c3c185b10b6a163c22285e688fb4f4c27184e5082e07646d085470a8607ac2278c0b27ce520c5f98a7f13422bbc60881250a4253a43b0875d29ce249423e866f17760b0c9da54e9888a112426783dd040a1bfc28c54838cee2a042208b469817302433b8c0aa7a7138c27284dd03b22ff453b844116791bfe37d86ff0add369e3a781eb14ee2f2c5ff8ae7065a5832613c6130891105e20b94e909ba1394271844f277a520c1ea8da1184e) (ReplayFast.packedGroup 6 0x6cc6cf87390e262b0211ccd21035e0e8c1cf8239055208dc5c4423994d2366c13f8c9b287e34843af8759073e08e415982af04fa35b411d88b70f522a0c66182f92862367a541c0250366027211dca691b3609fc1d283a1287a36242e2827d1ada0804103839f24ae155c6cf870705f2076c582423994d2366c13f8c9b04fa35b411d82391a8d17ae45c925684770e841d18b6d05ca0b8c6c78d9f241a330a11cca8304fa35b41d283a1287a36245348d9b0b8a0f0c0d7822f0ebe1d641d1823905f2367c39c86590e26486411d8b22847335b41d283a1287a36245348d9b04fe326ca1f85c5078634840d7822f0402081c1d1839f1986076c0128101036652243d087ab0f1222e411c85eb05622b0a541c27d1ada09fc64d8a691b3634841008207073e15dc6cf82f905de330c0ed8d5903660ea45524a6d86d62e9a534ca6906ca34841008207074a0e7c14082891a06299464d8a6d1a8e0b8c66181db03662ad41d482d91ab129b664d8365035e0e84100820707460e941a28b5b05fe35641768cc303b606cc5594a69850e35b2532c1af0522340a52dc58f0b7216ec3be864e94af1b6c2dd4a4786664c9a51bc60d2b25288e18e82371f6d28862e385ee943b4ffc75681b71d8d2866118806f0f11285e249950f1fda4e1a501c103092e11c632b847093f727ec7aa84931e9d27ee24f84952191274eaa080c92dcd27160cd82210a66077a4cac51d11f1221e02b816690f7147c9d44863910e21ea3a7d5c302d11d2e1d2861d0ecd110610e80a703c1076695d8650829f151c0ec814f0a86151460c84e3183e139454384411691105eb04928683e3163c1f241d983b213744fd41d9882e218c0ec844f03e24c7c4ca41f1882e218c22793bd029e0764338874f0a8e07ac0fa874703e21de42a9822715ca29d45f58bc913a62fca0f8c417089e4ef40a781d90ce21d2c2a381f103d61d1c4fd84e5138927ee0a7949090c7053c2a3854509c62fb220bc14f03b214bc1ea886309c61b6c52394ab082d218e2978547029e14cc2988a0309ca218c51b8af708822aa2431c52f0a6614c450184e503b2151c3a7814f26ae538c4318a8315162a2453495c5163e0c6c9058a5690c70764298852f0e8e07d40f581f10a8e1d2c3a78671029e14cc9ab86970a36285c4318bcb17fa0db419689fa90c7218c4fb836527222ea250bcc171842274c5ec4a0383b215143a381eb03e2151c3a5814f0a9a152c57a84f10d2e280cac18bd69407307460986710a42218c1b68a8509de306c36589fb06422e724e2cae517922fd453a886317d525ce36d92c292c335ec6b7849b19811b169db871c858b1df43bb8696829f053c3c387830efe151422782c5091613749968c050b52300a162c14f0ef21dfc162869703b116c611483b2858b053c2a189c50efe30240ec8671029e198c4e2877f0ef21e1c16284e50a8616c418d920b0d8a0cb41908a5a8d8b29b41938b8c8b63053c3bc877f03b219c433189c50f0e0b1426e85b10f0615942da84e50a96150c5e786610a861b146198961152d1b163a787470ce21b14470882d03d658041b283af0cc2150cae28369140625cc93b8aff04e60ac455d4a038a8629945e189618b5251b46e484911b990b163aa874f0a8607ac3a38545185e2f8c616896128f215142a18be306360b141909339174125862a1854506ca0db41b48afd12c22f024fdc71d26b658024e2c14f0ea6076433089fb280e470c501874f03d61dfc3c187790f0e0f5450b84e5138a2bc45768a35159e2b5c57785a9065a0da4a9d49c58aca16d40ec8a170cc62714905831b143228745fe8a7f2b7a2f4a50ec1d90ce21d3c0f587470d8a23844168a1d14fa299c5309602943b0764338874f03d607d43a395610092105a50cca81182211045a349c583b219c40f587472c8e27145ff8a8118222e6c092832d2b7527160ec86710e9607c40f5874706da28644e28bfd13ee29fa4e2c74f163e271250ccb931732573c52a4a178e9e15145fb8c07180a2ba45e68ac9163e1b2c5ca4a038d1e07624fdc54b029d10f61c681de829f076421e84b513f6053c2a28bf693f710f40ec84b513f516c62a184e31852139454681d90ce21d3c0f581f50e8e113c5ed85b1143127ee27184e5029e29dc5fe8b3d088316bc22049c594ee0764338874f03d607d43a38bcb1b4e16c619684012ac110f60a781d90ce21d3c0f581f50e8e113c2a99695277a089c21e84dd09c616c44e18a1d14020cb41ea9561009247f420b45b1889e154c21e84e309ba089c9de814f03b219c43a781eb03ea1d1c53b8bcb17fa015c2d8443d889e154c11393bd2d2a053c0ec86710e9e150c0f581f50e8e151421e8a2117c62a4c61184e900ae16c4616443d889e154c11381fb277a5a540a781d90ce21d3c0f581f50e8e151421e8bf7179a29e402b84e9180a16c61969560887b113c9de81d90ce21d3c0f581f50e8e151450b8a03138a13a42548a2323da501c19689fb17750b162a1854517c60cb4549414f8b62113c0a786b909160b142a9822709e10b16162814f0a8615142988c00858b1514162814f180d0b160a7844f087a4f9ca7281d9091616c435c86970cba198432f865529c6150c2a28a950ece06bc6238c3f020e11cc4388805058a0b1c17f836b18820bac6214b1f8642571254ac613029e))))) (q (q (q (ReplayFast.packedGroup 6 0xf241e580c90899252610181fd03bd241e4a482b50552241a4a4c905055e25228b0c3c7079a4a248b084971ef54a261e483cd25120fc48c084951f114a268d084951f514a1e1e483cb0c261132703c2890c95246e48d8015078e240c0318e06a50b26644bf893c9c0f015c7038e9b1cf212547044e9b892212346ff4e07878e0f347038e9b093639da4bfd411002a08ec77d897f00c6513c2728c0aa30b0f1c1e483cd229645242488f7298170f1c1e483cd133a265c4cd846707b25ab24bfc221003250446059371011e4d84227823b003600541e483cd121e265c4c880b3043246144cd84e509c64fbc493897512fe56228c2cefb133a006c00a8019078e0f241e6846707b246048a48e850936015c7c38139124d3bee0cd93c6981708ec1109411002a46ec0f193952512513c6058efaa2630f1c1e491691cf244be1fc914a9df7006c00a8019133a268c4c1851d1df60da49b88b489df70f1c1e4912522620fcc7344c0b8c460f241e583cd0e0e17e49be899d132e136c4cd846707b244bc8c08efb230a45d4742801f0aae4dec605497987920f340a1814512f121160648844942f0b2454449af8af6285a4bcc97927de26ba93dc5650b66296a93bc6ab06264b7cadc523d8dd64bec3b48677110a56ba915c195026e077a8fec669090147b68df93c4a3b3086c9f451d793a621628e1c21b2b353a26197832b14e5117e744845e978b2f145a14e8980765a7c05e91c3278a3a2415251c3874a00ec033969f017a5ad411191d907925b9c8df92e71b3e0ccc04393f48a131d9c28490c8a2b71cbc393876688bf00ec22f8064a27710c4a474d499a922d9c15589fe97eb1e145fa50c98cca121a6cdcd9b13bd3ede961865088bf00ec22f80669ebb0b2418c4d9f8b2e1ad466f445f88be2da455d445f88c2117c6cf96c69b4f1184b63445fa58600ec033845f067e2aea22fcf5d08be369a7aec03b1eba1df46cf86510b1e5c4466f4f5d80762aec19f80669d8f14242614da780765c44a554d9f8c2658f22e6c5cd0b9e1d9a6cdcb2d055e2c325b5cb6b07712f163118d510576277a5d6c68d28a5280615b8a0096070e340f145d38b9a174c9844ad3975a2c0c569836d17892c0e1b38b029b134f14af48d889b2b0adc15a8a109aa327fc6a88b2c90ff1a8c0a2887f2679363e0ff875710b136262f882a09b0b22cc2ab4d7b8cc2121a6b6c6870add18b66b6862d2a8935b68ad862b22dd351e11580f69437286c6a38b4c9ab34f142f84d47856a2f72620c2b905762cc25bcc2e9051908fe8d9913a800f0a442e3823f000e09ba5b4c3391a8d28165bc8b69055a2f724f6c9ed05560aa450049ed96d20ad44f649ef8ad23102471c8e3140a27ba6a8c2b917a1352615a82a913d52dae0ff82a4940b0aac1548a0493df27bc15a8b6a9a8f0e0ca044d21870a4a12681c6612775330e05295d6835b277419089d881ff06b407f812e94d74d5c5354cc18eaa1d843284293852648fa005c345001609c264dd541237e4b9c90592d898cb1cc42fd4c4b828a21fca054c49817a0a92623c0bf0c26117c2244c458d6a5612621c4fd0cd9310613b91d2987f0bbc172920a9877107c617948c986f1764281841e986310c4b734c2f8bba4b9c20d4c2d810a10d420d4c29849a477401e8858984313f424343378d560cda60fc367261d307618f82b10c69306e2f787eb24e930660c7836b037d305e60b89e705762ce260bc2b70572281a609c2912a11302e03894d29813190c2fd4c058932543a11ec0fb045e1964080889f0f1208f4a4b4c018ad2121a5fac22524792fce2b285ba97db0e249b84be38cce0b525edc657020650d223cc19f08f2144a0f4cff1205a0d1481f40e186ee53fa06dc0db03d203825ecc76f104e20a446c88c12dad2f5e1c7961c9787080c1af40dd816603725e0c6af059a0c625ddc367261e063c9f04ba987060ed25d1c78507692e861c49700845308a49fb4b9d8f0a54c25cdcb8f23ba19425cac4ff09012e368888f5c96ab19b49f74b4993220072493c92700392c7e2d5826495ff05ac57ec21727352bde083970295eb1d84b1383169593174420f4a238552288a55dcabb165a2d9c1568bd095775a4cb358b42955319dc5c84a998af215d42bd91a894df0cac5374a9795320ca45f24a958ac616d2549c3a50f0618543b34a898d560c52543c2cb062129a69c181da94cb0adca9e4a5ba576192a11dc45b26c108e652d823b0602351c64d8d210472299468183a1074a0a146b683451611296e11d83011a8e326c690823914ca340c5348d9b035e1d7c1d08759074a09446ac82851ada0bbc1a28d9f0e721c4c5b2423b847229a469081af011e0a3411d825105d2356211dc2391a0629a46cd8d2114ca54243f687df035e52746c2823b1b1208e46818a691b363484532950923b622c42e38765285a36545438a5b086254b2543c2391a0629a46cd8d2114ca54243f987a9287e023c6328c4b150b034404c423b8472340c5348d9b1a422994a8491db11621fcc3cb87a9011e171c207942d08463654a968c651896522a11cca691b361d7c3ac83a504fe08e411d827d1ada2a1417c8d9f0e721c4c58a4a8586ca0e841008207074a0e7c0ed92c0847708e413f8c9b14d2366c69081af0ebe1d641008207074a09446ac827d05da35b466181db05de) (ReplayFast.packedGroup 6 0xd0c98f899d134215ac28d8075125a267c49e935b132e4e2c13d89670c1a02dc14a86ef16910a560c986f10a860e6400d801500320f241e6877104260d9c14a899b27de13944ba9543124d0a563b881930de2150c1cc869d11f2223c426882d102e22a41d6829506a524b60c6899880eb06344cc931f127a01d44c848ff8ede0f241e693a9115222f634e869f2312266a03ac9a10ede26740c986f106ce22f403a487b85760adc48240758426146c00d80150032243c15d96ab19ee20ac092884d124e01d443d48bd86ce0e9c311851b133a064c37889a10036005400c822b117a023c47f930f10561f4c42692cf10f6049403a892691ff497c8d748bd86ce1dbc6b582b712a11f261c9897e8ddf006443b85f917da0e2410f80a90519172623393ea876f180c302896925120eda29fc69f12e914d67d084931eed11a61e483cb079a3e4c7cc84251f0d0ef600d83c707920f34af39161027e05fc935913107fe0fcc8a6439d9cf23a1c1f88ea0831b2684a3c84eb03190e1e1e483cb28b10636a13853f117a14d41e383cd028a1a541c38945041e06343e08539098604744ac8168831b22f429a853f070e251410781450a8a201c43c83bd2af2269c944896b073a1e640c6818f130e55fca4f897d05860c9ca80442d91924e1a1dec8bd070e02ac34a853507920f2c29c9579134e4d6c22694df17ae57ea1c3c8bd0d2a051429f869d0a8a0f241e58387077a240c4c883970ee20cb4aa9816d18960d943e087c5100e1de429c95fb0e761ba437c88a708d21e64055842d089a26141b3893e88d3064449643bd870e22f44988935028a1a742a2870709160ef41cb8771042e05b4ab08c4b23fe1f043e285730b0221e49fd8469270e22ec2d483f10b921584ae888fe8b9300541e383cb0dde229c2e480671ce50e1e1c387c10f92237c43c940b0d3a26443b8832d29490e1e45e8695028a14fc1e383cd1282240c49b8b49070e14e493184c306364e1249bc695078e0f341968936928322f434a8145078e0f344988935126f53b408e8539098524d645e8877169124c618d832d2cd22d22496c18d032624dca4f957f0586553c49a45358a6a250229fc8bd0a7e0f1c1e6869525b124ae10e80a7178d24a61f88f329207083c10a890292470f241e6869d12bd24660338e70917b13ac4c089a3243e22f426e893d045624a41e383cd1df604f429d84c313160de43389435133e26244d0899b275216a434e94ca917b260449e891909ba26044d1921f12520f1c1e68efb027a14ec49189890986262c4958671117a24b410a890e925b24bc2d493a92995246626e89a31302487c494848b078e0f344d88931128e246409e8215117a130a494c76b0ed226fa45ecefb125a0f241e589b3040a22f42fe844d135224a448889a5135616a402b946d23fd22f677d8923131626244968671117a25bc49594cb12da16a448b496d816225b49448991135224a44d282bb295125b62d4896c92df24644d580b112dd22f677d8923136606344c58989117a0e340f1808f125624c44db8919137e051402b84570f3226d63d680d89257005403194f50ada15ac2b383cb0d3a24ac48989b52582520a4d9c22108790de61bc93c293170e5c4c849898a8a150c4d949238dd21bb437594352b62248c48a89bb137a25f4486c5a923f522f677d892d04420f241e588a5104622f421e818d040a066491f89cd2512111c8db844f121a2d241779282921b0e9c48683ad06d2262c8d18988939b24a40a289a4925b005403194f5078e0f241e6917725820f6449689cd2912015c48b8e85123152261e383c9079a24c44978e858b52579427a9182939b0f241e68e8709ea3a12496c915137624b44e689bca58315b42b583c70ace0f241e6892b136e244c4da89b300ae16a496095e4a2ef15b42b58567079645dc1ec892b136e244c4da948380ae16a47475177878e0f241e59176a43f487c48795d31279487e00d80150032249c9ad899728f2487c4d0547989ba266a90fc057042a487ca36c31b065a23424c0c9a309ba006c00a80191342249c4cd94a71321248e1e583cd124525de3c184610c9d2566197895892d30f241e6897727de26924afc69f13010ede1e483cd12be4fbc4b441fb86b60d740fd8753076d49d632d9274a8b302fc22654498b56477aa1fc76d261550d637686eb130d4d1e1ec9346a8631dcc1588636a73702cc058939a936326c429d8946a85b0ce49314cf799ee5aaaa13c01b002a006449348d187762d22340c57b0cb22bdc40288d10d0150663558312a4eb041c8e4c345058e472493a53ff83320d6a9fbc38317454fa63fe93e7a3b624929f0c99b07b2265a03ad2a709ca264a018c075006111ce2a2854308e54f4e3c09258a7734dcc5a453b78f020ed29d7c95707b2254a5e1c2c906260c443ad8bc2a7531814301939b92ce4a244cb496fa51225ba94bd29712a126e63ad8738930326049f789b8a6e31a5439f535b87920f2c309845b08894cf622e95f8885710acab652a78a6225025a4c01b002a00645a45233857202cc30192a6924724b423e8922a3134fbc4ba514d878e0f241e69189229a12348c14991a6ae2642079c0f300b248ca996c76f0b5653124a0c3cb079a524a48dc91b12813c167828ea301a2424296cc13d09853bee2998efaa58313d474e52898c3e)) (q (ReplayFast.packedGroup 6 0x6cafa80f9027e1524362918488fb1dd4b1a446980ae2412215c781175110a6417935111d5109e3ae873a877b0ffc8114387874e4a5a1c0c3cb07924cf214ac6ab062d063611a8bc282d3150c1de40758036005400c842909ca249c14a83c9079a10a49f7842700ea26840c68983133211f44ba86f90702150c1cd869f02860c9c49e820f024a147c0c881692ada1f043e188070f9e0c1c0de82c306ca4afc1af820309b61d841c38997016e09cc4b3429587920f3421493ef084e26840c682950a7a266423e8975121e240c49e85430736050c193939b077b04943a742958852139400a8063052a109c03a818d00360f1c4c18999121e0e0402b813f077a3a6c0928e08877b006c09f891a852b10a427283c9079a4fbc21380751342063400d80150032260c4cc847d12ea249c1cd8143064e11a41c0893d0856147c14a888e87031be43bc8381077910ae23e8543002a006c00c8927031a26641e483cb079a24f409f8191041e04947c9842b1f0d11a621484e5084e0f241e583cd263e4d14234899688530f1c2b383c9079a10a44cd84cd09ee265c1ec914922f60fec2dd918288d324f40c689990036005400c8927027e049423444f7885213341e483cb26b657e44cf890f13420f342d4845729ea4662214c9a1031a0f1c1e6844f08520a542668999132e266c487928926b6259c4cf94f505661dbc2d4963f22c612642a491a0885310a4266c18d0e322662214c42907b2266a214c423084e4a9c4c489a1031a0f241e583cd22ea36942a49181133211f428f84f7099a15aa213c9a3084e24b428e847c884f1f5440b856d031a1a5c213892d134219dc45486990fc2217421487690a8e0f241e6871d11ce22f445248a99ba215246e2485d8792462c2a4917e8fab2644454892d134219dc213856d031a1a5c1d387d509ca21741a095ac8fab0db41b2892d134219dc3ea48a986ca24b44d0867707920f349f7833116920db43eac8a90a921f52454c56d031a1a5c1e383c9250a53d4af348178dd611f603a83cb079a260c23e899c8fc324b42b6818d0d2e26841e383c90fc2268c4cb867726b653d4a7847e1925a15b40c6869700ea26841e383c907960f344c189a3132e11f433b935b133a53d428e85492bcd1f5649689a10faa24b4213856d031a1a5c1e6919b0e331c644c94427831a109c4cc46c587920f34362849909264602362c3c9079a461c246918a884f1c6436287e1029e113c2b6818d0d2e26841e483cb079a268c4ce87690cee1bac40b846713364fbc9a284e512ea265ca13839b0d3e0c9c2139512902f0f241e683ef230d1b1603a83cb079a1b144d087d5089e15b40c68697078e0f241e583cd251e459c4ce8467132e4d144cd47e18ada063434b89a1078e0f2c3f087d522ad1f862b6818d0d2e0f2c3f083c907de45e23f0c9a10fab19dc4d1471980ea0f2c1e686c588fa260a34cc3cb232615248ca453f8eb61cea1ded37f0a7a1f84141873c87730cac53240d58082193a03ac9a107721da4376856d031a01d434b839907920f3406a8efb1332267433b85430a3a0ef49f7899b0d3a23144ca8889110a21342a4854b11b2239c47f88a90d861c644cf85fd0b3e178432443bd831a26641dc80d513423bec4ce89750d3e0a2c4cd84e50a3a150c3b486ed0732509c19395a911aa235c45288cd275256649dc899e81ab035449e428b8b92218c4ca40d5835215b40c680750d2e268400d83c7079a0a2c06a854107720dac4ce89992d4248f409f84e513350ee603a89a281ab01d406a86ed13450a2e4d185211331035603a89a107920f2c1e683bd07721a643ad87610a321444102851b01aa11342a4950b051601d44d0818d134626644cb899f0ed219dc2a393a928250ef61e583cd0ea6152c28843b980ea0e644d0818d07920f2c1e683bd278e146428d875d01aa08ac1c383b9134626644cb87690cee151c8de871d04d2233498489670c1a205c47993ef0a7d0a2e047838707324c1c32785e1051649845a4877104264da447887d3124626b44b885470c1a22a206ac51b031e15b40c680750d2e268400d801500320f1c1e483cd13462664487876906d619dc38e821111da27dc36287d511b2249c08e84e5242e266c2a480d50d3a457c8bf83f10d850ef60d4856d031a01d434b89a1002a00641e383cd077a02a448689a31332243c29086771e0a513c52e490d87920f3410184db040e24321dec3c9079a080c26d8207077a243628d85070ece17f440bc075134206344d1899913361da433b85452bb50ef62b6818d00ea1a5ca0894f50352268c4cc852107790ee61b2836707722d221a9c5f90c9501d69538399134226742a186f100ea0d4c2668817031a266428f83c9079a223c272899b08ce0f642a49180911f243c4cc81a90036005400c8063124e04fc0929620899b113c00d801500320f241e68461133e1dbc9d488ff0b52220443084cd13364fbc2728975124e1a7ca64956e902f0d4c211856b00e91f263b7890c8ddf050c19393b327c915ae0c68999127a14f43e4846286a701d4227899d0de2150c1cc89a107920f3414a899725124d6c4b3899f121e1814159876f0b5222f48ef429588ba265a116c22d17d901d64ce8779263e01d49de85531692089c4d08771031a006c00a8019133224f4493851f06ce0cb4aab40758032) (ReplayFast.packedGroup 6 0x5452d49b1802a36824d6c01514d1076600a81d893570054b5949a9802a4e0a4d3c0152c11269600a95d89347005496e46a5802a1a924d0c0152745267e00a9348933b0054b78499b802a5bd24ccc0152ccd265e00a965293270054af74991802a571a4c5c01529cd262600a95d4930f00549df4985802a53da4c1c0152805260600a93ac92ff0054a02497d802a4fd24bdc01526b125e600a928092eb00549cf4971802a4d024b7c01525c125b600a92ba92d700548e94969802a4a623a0c0150e81259e00a926692bf0054929495d802a49324adc0152489256600a91e492af00548e34955802a47120a9c01502a5007600a801c8adf00542b749538e22155a4a8ca4b0e221e9c3d588bb11721a0c4a5c55f13d1251e080865919792516622834092871d743284941840e1d9a3c0c2bb0f0124fe3029430927b0dfc9b5493784325bca49ac0b3263124ce19a8a16926319a45ca492f8af63012496c2192d95249e0a88a8688ff116cb76419f833e11fa491c37b2d0924860a78cca923f053c696491d829e363248dc14f18dd24660a78dc0922f053c6df4915829e33aa489c14f1a9524460a78d0a921f053c650490d829e370a485c14f1b6524260a78dbc920f053c6d14905802a4b5a306c39b2a85100e30684029207167cb2447518a8a1d42480c6611b5523fe19393e491e3116c98f48eb84321eb43d89247105223ac3a288f091f705149e048f1855e0eba476c2270aa5239e3bc936c91c7053c6ba48d78916121a112c22525392346059930a918b180c2d688bd842e0ca403a478184321dcc3c048a9988a13c2431c32b0b5601d2351c86311f10a2e351828a82d701540b5488f8dee1cea43fc771261521ee00a822310f6017ca009341272521ee00a80f525ca02ec9a0485d87264ae2417c3d910b621e4217874d2a71105e00a8416902f133c98a47e1805215ec9384303817e0c0a3eac6cf0db21d9a3e7c1d70f3302040544701805e162412982be8d3318f432296be89ef4c546cf9326899b126c24a910c88d3185457a43cd8d4e16721e5c61307931df4372865084b7096c78943c7802a1bf438096f0876f391c726865b1d3d0e1e50e8ecc8703238c58842e19436310450089e0815735446ca8bc480eb1dcca59401b9c2a3f641f98fd68033006473183f9224d00661f983f11cd5005603a80ab1322006415b84f708d20e044c880ab00320adc4a982e100363bec23480750702138c0ae8991015600641d38623002a11449f083870dba46bc03380bd09990e1e03a84e9070e0f1c1e483cb079a43e487b90fb21d21524a5f90fc85c301d427489910156006415b89548037006c0ae807509d204fc4c880ab00320adc4998991070e56f4234838100ea138c1c383c7079a0b8434892a7171a302c37285490d310b864c880ab00320adc4ae40198f3202ac00c8451132d006603a84ef0036005400c892701560e1c4c882172c7620a446088270f8a01d427484e30efe11a43b983c707921f3c57f816d115204740a0814512f20edc4bd81250c6e1aac19a83151286167cb2486e705c2152495c47cf80b625423ccc38108d32644055887b08d11e0699b96ca8e33015c985446980ea0054277806308d201d41e383c910fd15b61fc90e88ad71df49744567a662081447d40ab8fc21f3c42e856b015601d42b384ef0fa9159e00a94d90f9e21743f0856b015600542b3824d122e15b48d79525017a09fcaac456d80ea1e0445e40ab802a159c126888f1212264400a80650e320e6c1c3882f120e244490091f50a8e09cc0558205121615b44808143042e05b43e087990a92064c40b48bdaab601d2454c387270115ae2b5885d002a01d41e383c9111e019443f488f80ea0054277846100ce1c622b5c56d0ace16e400a83c7079215aa43fc87f0dca4fe243fc3871c591f8600a80cd00ca1f8403a83c7079221fc37293f900ea0ad419d8b4890ff005406680650fc20e1c1e383c92ca20ad44c84719870e01d41e383c91ce21b9472887191ca51f8642e87cf12b6252c3f08905070e01d42b6891d042a138c9ad8957275e21fa3f0c3c9245a254c03a8015078e15b403384611ce21b943f0485d92a221743e7888f067a01d2447c0150ace09341e48049070e0f1c44782532ca1217600a87cf0ace0934234885d0faa4b44454888f870e0f1c1e48fcd07e63f2a42ec46900ea1b9400a87cf0ace09341e383c910ba4b4444788a992a2016c48f82371241223eac88fe707f23f7242ec92f00b6256a3e7c075066a1f3a234c46910ba2472417c3cb2512311c483446980b611a23e7c56d0f9e1f564ad892f070e00541e385670792019c2dc805b0f8639423e7c8d10ada01d41e483cd27de20bc3ea829525aa4a243e7485d80b224023eac209250e0f241e693ef0f9f4abc1c383c910ba1f3c48e8905275e1f523e7c38707920ad448989010f9e244242ed2af070e0f1c1e49650905f15b400a8067079248b41e693ef070e006c00a801912a24f84493805b1ca51f3e02d87ce902f4f1c48a47e1870e0f241e58e531caa109472b47d580ae394a3e7c3d91ca51f0e72983f11cb91d3e1f983ff21fd1c661f78e568b931a8c2e4438780ea13bc1c389908d8b39ec74e848d1d411a6603a8015078e0f2427789188adb13bc03a456b80ce4fe227bc4ef1239133603a84e90456))) (q (q (ReplayFast.packedGroup 6 0xd02977c5650d2d2ea60108ba8a5c70cbc1948ae08a0b0204282841a9fb300bc0168fd8a5c30e8c2b791af0cce56e296ec77d137e503432586e70c1e2fb27e6ca871f9a083296cc6b502b20c5c16c8c44a5af44a473683ff22814b5609d83d4a5a30ffc71e52cfa0b638bc1ff90529323088c4c852c1899e122295fc23918ae0ffc69c52bb808e26a2957c7770e714a9eb738e3292533cfc4948f3481ab1ddc06a52a18cce267294ed1af06294a668d7933899b3050c66c93f2a2db45b498b8f76a52f015c4e4522fa7ae47d2665c49f1995479646c8888a3374af49fe40b9817602e44c850bd8ede1b22859ce4b217a0fcc85947258e4a5862880c4991eb143ce1d08767245e47922efc75b0bbd260e8798e5f07e64402050c0e301d2260c050919a8bbf177c8d744c396da130a6aed58f07d235746b183fb04714a3e3bb864aa51b482c98a52898cca4a6a943c201041603c24a1c75312854a1654383eaa50346b4123527b843a0772938c0ed01ca08326e8c1ff1ba21f92933d1af0ecd487e01e824ca26700448994efd89ca0f9a6f4d21f1bd20ffc77e5253950e0f9a926c31705ae0c62922c6ab066a11f291fc615074a1df4352876696470c7c591523da552093290fceeb1dea0fe46f351fb8936197a8f5c65f093e29728f2c6fd0add1ac69ba86b10add005600a89ee9dff3bfc77c83f31be9475e2b191929f5b3eb47bf83ff1c19377675d8ddd07fe3aca780c495093e3c028eac6652cd9474e7598ebd09263ada8e2d1c5238f471c24d849d21e9471e877849f222d47168f58f59237b12647af43e98d460fa28dbd1b71efa382c1f98f8aa36f46dc1ff83f11c0146de6ff83f91ee53e267c48f7b07e638228d7c6b30d5e15ba8cdc955041946662ec8766a32b1dfc2a951938ad21ada8c6c49f093a45aa805c11b1209399e36a86e30ecd3996733900b1cca0fbc731500b87ee0ff488e4ed99c9e435c1f990d89daf378c76b83f31db14026100820b01f1401610d81da9afb08e4630cc6107fe35f2745d2e3025d3896802900b07f64022711d18d2a6a39f41f88e8a877b5ba471283bd1c4538961f883f31c49462e3be8bed23131a9437350f782e605f41064019803243dc88e5187acf63b7a8c2c73b0eb616744ad517faa42547a8bdd1750eb611f24d0c20503fe26840ed51798eee265c3255177846a06bc333830f0b9a15ba8bac69122c31dd439c514d849a26a44ab820ca267004c4d55131840a07fc0ef512d8eb61d4c37350ff83aa072410650fb9426282c33b8a14a1f3056c10650f7a2660ffc7324e67a25a399c1f99120a1d316d4811c6a512bd3f9e3bd8b6a9fbb1ca4b5f4fcd89ae0f9a0c1c18302ea577a7d5d2291f4f05dc0c2820c9f472fb44f74f93935208327c3c10d00393de6388871720bd3c16020895e9df7080410580f68a231bfc2884ecd834e0832763c295062e16342da4e9d8dca50442de4e9b8202510450c87a09d0f1e14a944e85a64e0cdc2c685ba9ad714344a04c1b866e16ec2c68a469733171c60d497bad220eba0a3c147126923ae37f851691071bdc0d3487989de16f2425d313091120361d083c70ecd182e08181b5004a35ac3db812e8c0f03dca85811b12fd16960d08347833a00720bdc84b0fad05c60b8817b2bbe25ec05481c124e50c1e18f832d173105460a8811a828f0c7411b88ea820b1a743b8930307364cfc19081470c16181c4418879101a20b446a83072c024fb43648659020a0d1c2d28cbc9d0707fc9a74e7b874605341064e53a94619b2723c58f2a91374609a89049b8b088c05e820c872b1144417839491df0cccb0b471f8e3e23bc946497babbe25ec0544dc38ece2a1cb4c439b8a8e0e6ca634dab8a4236aa5cac65717293706aa684849b7f16548eb95409b7b0704106465f8cbe36f47d384991ef136f6246848f1f01197e7d18faa8cbb1a5c6d9865d0cbe18fc32387669b675a9c34b4dab8ed2565a6d2c21306ce4e349674da38cca54ba6d0ca8707d1365624f815d1995363601c93229aeb15942dc4d6d8b12227a6b5c83d10ce519a6a8d209106203ec08086592a2a15ec9048ccb106e0c9ca234421a97a1082658c6e51961352e32c8b489a5b1a0c2af92569a1716a42d68aae99d715d401483d099974824014947e973f0cac5cf4ca18d3a1dbca244c6f802201925fcc4f509222fe2623c39103bd1bce24386610de61cea620c3a10ef21be435149b5842a26d2281c5031d8d29863bb93969463298451883691465302e4bc89bc980b0624b404bed8d1215ba5edc7770bf2264c3274bd7842e1dc4ab44b9d86362e744724bc58cb215dc38985c70d0623248ed80fb00152ea60b28bda972b040c24a846e969315ec24c87110f26234a588c40f239a485257ac12515fd2b7666e883d23a92b663028074950f010c741435f834a1c0ca03848506bd29a6a19841f0bb21cf2532c0c92d69296e10d8b2103b5292e063801c86c70d8c106829b25dd286eab192a080030004004812c942f16442c780470039280637b873893ef2ad45618ad9146e2b724f7c7610eae1b9a4dac0b3028a015c41789b4939b0e4c0f147e38b2216e2351c5932d7500ce2c4803305220f6c3f1949c8b931a8c2e44015802a35b24dfc01524f526f600a93c8937700544f749b7802a5b3a37fc0150dfd1ab600a86ac9367) (ReplayFast.packedGroup 6 0x15248388606a63b105c983c54903c54b2e5988b5106da2aaa959c68913dd474636786d90b9a17ea7decd0b1f7a0964b4e4fbd9e163eec24a8fbc9a174104797849520912e0601b82951b192bee14091d095a32b4457d836915b52c0610081da81ef4d5c07b4a2b9a162c042d78aac93e328ac15682b913e128ae51582ab17014a564c5844aa4b725e4152522d85560ae45b940f79a9201a414080f70b7a019c01d966123a20f4cb4050d9a1b2438c1f890d681ef01a411582ed06820a1c1408d4923a2568ca66897f25b203dc913c4f10a924c441c38aef15ae28d4a548ae8a3a32aec2e9c5d3261201042fd50f9ab46255ca6696af135543761968b569fa74f6c4c04fc98b5a16a459b4abd953e0aa455e4ab5953e0ab455a4fb9a2e212748b44efb95da16ac57742a3a82e00e4a0a80bd05453716121856e8a2f412476290452096145c7974da7a35e267a6cdc9570621357694f968f0b565a326a4c0d500d133de333894298bb1ff48e88cdc98a3267c359c6af0d66266ca064c1d87060d025ebc1fd03b520363be880c828f0ad40a34ba9892e2ea25cfc32d17ad26d622989b480630f0401840f3857203ca4f6c21713d91f8624f87e093131dcc4c448bf88a222fa5cec49f2d812d867e48c5c8dfb1bf49d14b2b874a3712477c14d11dd0d663358358961f08d499e4abf8b321d9a511c21119ed05a6107816881e7115c07949ed8c0a3072214c2af0851275e2bc93e8931316b4b37497785725ada4b8c4a918a1250e4cd896d0b391e165e98bd50cee2f2a307cd491b35181e1c38ae68a330a444eb4507973e2e2c1928bde88c31e1492d430393da2cc44f082af161d067e916904681ab118406a819e85a7019cad181a724e5067ea08846104561e0c1818da70c9a250c3b286130a0e2afc07c95b7014e02ec4b881d9033e150416989888a0f1184181864d05120c0c6d3860f0c22141c595918a8a0f537401a846104560c0c6d3864d2b6a184c3b2894328221e0c28384eb03b2105c0cf85408a0f0c0ca6e8035165611841158da7256656d41e98613128633043c18317173a3572181d41108c2141c27485b30da20c0c28c900901ea481c05386ff0a81146618182890c0d0c0e28386e5045613bc18186db0b6613a4a08846112ee57ac3078a231fa64e7405392410a821464acf84ad050a0bea511c9770eca1184115850709de0c0c99986e507764c1c2d992f10db61b4427484e328220f4cad18607014e038c09f854123d243e40d28501050a36345c690dd15462d845c98a2317953636b418a55a44e2952303c50709de4b2a283c461278e4dd49e38507051216ec2c6941108c208aca6e8efb2b6a00d490392952596139427589310c0d141e9e385bb0b1a2fcc9838d8d07a650441158fb9011e028c0718301240e141c1ac92731f4e019a283c5bb0b1a4cdc4ab8f5d0a0e49ca7dcd3c70b761634230863b0f063edc98e93071b1a0f4ca6e95b5006a4a549e48b2b07760b9416f8067082e25fc2758119059e55545c690dd1f722f2c5598b3ca793536418b53c792ee162c2dd53c38c7e191c4a0537f92ae0c52954d2a926fd466e8cd85baa7830b7c1464cbf997e17a28fdd2bd1835459e24891fb22cd4efe1968aa4a77300441254b4f969e2cc41968a44a5431df431d92a0a5c318ec320859125c14ecea6691e8a75f090c8fa53ad9cd24164130913ea6db46bc18b50fda1de43f41f98e5a82df2d3c0b78b30a6bb0e3c8ba4fc9835e095c1288c5698bb06bc68d825318b9393e81f8e4f04a63f2286ed0d721ba0fbc86c4fd19cb6412c1298fd0963b2c745224fb9a6da411a52aca67063a295252cc329063a2962709c77d0dcd2b0e570832515852b06709965a813f027c7dc825920b52ace5608ab2960b3f2481f825521c502e611180b926752a8e5828aa297232e445394b23964629325b2cfa30ca103562fc80d4965711849ae828912ee1934308949895830aa41b6836716c92ace1548ab306d22b02582cb0506da0d9c5954aa395622a8c55253a9859e0d6a9d1c2d106b94d7623080f503124b2ea6e80bb00cd47ae3b6935c8e371db438d88da946328c45404a5d94ba47ac965865ea73f044c4b852c7822643224d3c9a72be9067e963819ea6674a44a969332a7370b344b6539781de039c1065393859a5062358c6b10ecd26fe3be89bea71b1ddc39e53858c2a2e3a9c1c9a50ca54e06044841aa6ff46b41255375851203d29b6c3d32a5a48b682083ef20850c0e916971906054dae10983aea6d3269436d92aea6b71be49575359a9560f54ac753518eba1cf24d1c9a322f54d3e09b801c82db05140b6882f0f814d26a309212a68b127c24b91228c170e843055341ab4604fa4d1c9a30d4e11f27d1c60f0c223e8a99fc23504924cf60d792a8a64b53cc99253398d464a12992d54127fa0f920d0c039264a5054a668565255239ec0d089b1003a0674382460b80ce16947d345078a0e49a228bc4910c150236101808d12ad0d661ac811505a9068e38185168343068c0d08704a66f0e8c4ab801d041a045418c419f803a523c0cf5319936230e25c8cb3906462e4258ecb31063e2c7287cd27321f108de11b82988a2f145c28c84a525354c5e352880ca61f2abc550832115494426884930f08020ff48785313ad120c5a987ce5107f63972981c95712aa)) (q (ReplayFast.packedGroup 6 0x8c0148dfa8baf175c2ed86cc8cff044416a45598d0a156433f4ebb842e58ea695c05b1c592f5e4c58444975f2a8c5698bd70b562b865708baf06d62fa25d6d607068e0d6a169cbad05a52efe0db8eba97572ef45ea836715e12b465df8ad117c20dac5d545058a0a0faa692c6fd034d2f5e5518ad30b562b52169c9790d2e17dc169471b8922448a33bc6770e352efe568836d06ce2efa5e0c369164d26c64d89380965f2cbc77981b71d652b8656a8ae0965f06e40d98f7a8a0b49a435142d38e521c8454f40e98bba46aa04cc20317ad019e03480d501d20e7c1d28abb01d20264033803b00d203ac6958d2507de0f4c11c40e9813201a407480d5299a0b4c17982ed07662cbc13f8504965f0264033803700d20b4c17694cd05c60c4407482f3076649cc0e09341007603ac06a84e90b7a2394821904707ea4132169c3d305a50dd617d83590ca50b4e1ba806901320b4c06a94cd050a09fc9e98505a5da2aea1bac2d3013201a4074806724e600dc01d80eb01aa533414290730dca1b6c36f86d12b920a5417d83590ecd0b4e169809900d203a40339273006e00ec07180eb2b4649749de83bb0f0e49840e48b2f06ea14bc28093ef09e10b4e1e980690132029c06a85bd00ce00ec075850517820264033806901d603a401b94cd24ba4eccaa683110eaa13c42a9852f05a52f06472958e8a0b026403480e900ce49cc01b803b01c603aca668341178214122efcecd20991416144827f26261d543b092950aa614142ef42d385920b4a0e9c1d3038e08327cfcf9f1e71297632f8a0482230444ab5465f94ba197c24e9166983b262c2264be597ca30728b6c2430799446686e8418a1f33ccc2468f3a85470a8ca924d6b9ad64b1a766d61b168616a45a243b1a1ba107a1bac39f07620dd47664fb98baa17649288a94973f551c5cf8fb8a1bb17548cc4fc99f9241c251cd5e91471254624e89509ccf17542ec8e669f9313f490b4fc189fa120a7c5c3ef1f153eeea558cdf0c3649927dac8770bf53a6e34887750bee46226e2c53b2621351e59282b116112f962d78fc917c930767e48b34973f551c73a849b234d2e4e3a4935e97031dd48c44b2f8682307492c4ab5886250e4a8d4a9f8746499a52fc329063a297a52ccd8915f528e644e876693db2b1c56d8a3915f227b455c481fa3da4f8a215c5f7235e10aa3fac81f156a0adc54f47e1a2da4564247915e885701048ad4099885602649f8806881df1fd483590951e7e1f8481c40998132568c92e8d4914b203ba23bcb2f179503be04c95a324ba01a4077842b1a9253344bf847715752c8e5918b9081330f4c077842b0132019ca668b80971732dc68c8b79893e354256fc501090d0d561aa945b05a92af65e5832914ed2a5e13b8dc4813301a4077842b013235248278d1b1d8a41040138067299a00ec01b8295033e4e5c8208d1b2d021b6c36f86d12b9241443b38359205a19645a48a6f8a92412a4d5c38f22f525f6355897c88ef26ac959925a81df59841e98d49085629bc22f8069152e2af4a668067006e039c07785bd2b46497455d8d89074a4bb44d5925b24e609f413985490ec2010430e90d908ee13c426d866115be2c765938b2d06d22d1a56fc2b72c361e1488c4477a62211da55ec42b14de352492e804915762b7c5a18bd1181a43e4b0d8b9f172d2a5e03495a312fe351a537c42b07a659846a485bd2e325a02520c71703725b0a42fc85f1492437459a485f94de2a5a3fac2591f6a3eec78587e11f811e961218bec8c0f158c2dc442b87a60bb455e86e50dba181c19d83350636352402487f500d210ac520804115762b7c30f854909c62c0c58e87a50b5a0adcaa3812515ad1e963d28b472b7a2a9a215c0691a922af4303833b08562aea3fac0991a922af43038b7906760cd418d804914821fd455d93c510bd29066a48abd06762904303485f95be138c2748bf717262fec42f8bea96672cf4597c2b717f52c765e88c0f2b7a2bb256fca7d14ce0adc5214a05940a5992520d25d2b462902303c3d3157a0bbc17482ed0dca019c01d907315be13a43034adf80764c1c8394abd9a9201a4ad18abd00ce53344bf803726ae2b7a57dc5dd115e50f256fc3411782496c55d4abd85d201a4ad1897f299a0bb49ab8d4706824b64913481f957a2b7a215c0bd1a8d105e40f88b881ef417c798849f20a502666a480f700d2026420b842b15f511de0d384770a212966ae48a4193562aea3d2cb33166a2904597885f1631105e07b833b013201a46a48afa813301a406680f71a924c74215828100ce5334976802b007600dc14a80990d221a4c17c82e507aa105c3d28a55a8aa16e23d2c5e1266641ca20bcec520863fc47979041205a009c1e08e9a81330f4ca66931d01ee019c01b829505024bb4034842b0d72352499b82e30f4a4d0420b8099089e178452a4099819a346c828904101324e5c24c81c520951e9627480f681333b147f89051208240b4037857b004e506c04c87a511950c8e58e8a5917160c8c535533da0a23cbc24f9040a66f4c7414382fb299a03dc0338037052a00ec14092ed0856568c6a493370b7257242b1856505aa0e8432986f90bf54cde2f090732d024cce2278a5594aa2c345968b43148627b458d531d85de01a407b806700760f4c37282ed050e13a498e90730c0f) (q (ReplayFast.packedGroup 6 0x2b8420083ff0fc122a60c082db11520d024a2c2db02722512781c95b0e753c0637b91fc95f32be422b89d09cd337bc7348b2f07fe3b867d481b31e053b6e5ec8eba9bbb06dc0dc8ddc9cd339a489283ff227d3b5e8d28ed69db32a9c2908b469daf458c24791709d1b469c8b484932341397eb388e77091e39fa5d9cbff17960da45d94e539fbe1bca727d4a30cda0d741ad86692ac538062d586329bc7045ca9949db93ce0dac4ed4d258d161c8435189688913349424447638eb61d843b186b09873174461c4cf78666019a660ce5316d928ee1958a3a97831764920488384922c3c37c8235035e09241239281161e0044009888295c34ad49648fa509263df2230ce8d231e45441fc9170819f033c27784609307260c17d4acba3a626f678092db1df1141e561930e82df141c0b746b3840a082c99c41a3834a22bc16781a288c32b8406784610d6655540678ae108c20354b3c910902b6139422d83e72be6004c4de860e8d671acc9934ac395860cac18e8aca8627171c2e2900e83b307641894ae1978216ec06781351f962b842c7846101aa55547274bc1819e3a1406784612aaa033c74191f508c23b825b2ce6301a23b8a56ac2272d612aa64ad873894b72a1c1068da10186007250bc777132e193a189c38d0625076609c81d88e9f46bc993432595462b4456a832b064a2aa22b6c27906b6081450b43138272296a0ecc0a512aa4a92067c783019e15b43a785f503b24624352831308b618f41dd8d8d0746489cb5f89428627033c0ec878316c907663a780cf0bea15b43c181d908b618f41dd88e5074646bc189922719ed0766067856d0f060eec66081d92b4223925c8c3eb250a00440d34abd9b1a489c9fc49b587ca0f9c2b193dc8f87138c1f3474f819e4b74067940d077615b43c188e506260b344d9456d8ada033c06a874f0bf244240ad918708b6489c1dd8ac12cf22c6c5968b4713be290c30780d102861db4900827317824d323a7c2890adb033c8848551284a1e0c97480d50c1e59e20adc56d0e9e1f0a067c3bb02b62e444da80cf0776056c2fa92a1283236324dac15b077659820adc0cf0c76190c3c180d5157a16cc4da8edb02b629842fa86a5262e4a843b3941909c613a437f828b942a282c4fc89f5141a0a2c5074abd819e0eec31d86430f0603542dd8fb7136a3b6c5308de3220643ec06786430c7603544da83bb14c23b6c55e4de381aa4bbc55ed61309ba283450a8a1313fe2704a5389ce936b0a24067415b9db62d844ef40cf8f0603541dd815b0b66295c27184e90da2033c6f1845b0c7e15246c683a328325bdc333899d0bb64f042428927011e4bb409f865f157a26d26f1c0cf02b60eec3c1864f12da4e4c6c64b9187463632067c15b09d2138c2d98a5707761e0c06a86231c02113c22d863f0a9207c476b80cf16c22e4472f8fd10ca61bfcb3e927d1f9e4cdc8d885c52666378a067c9b5167e277c5218b3b2ca2033c10a805702d93b5e13f920101aa393e3079650936b2cfc4ef8a43136a2cea700c3bb02b6289406a91bc930712145c6415b8776056c70083bb1c9e446c06a862317e65b942a4856f0b1e43f44c18ed72ca2183c90091f504e609f48da8ed914825a340dc82b515ad446e3c180d5244646f2803cae706ce2f2a727ce4f04fe48041dd8ee181aa16ec307858f2ca1393e0ad83bb1c032394aa684f08a131344284468581a239e20adc3bb2cc2446c22d815b01aa277c5a28a4316761374ac68b3e84770fbc700415badca122c1dd87830c46056c09e853b044208ec1bc8b610b761634a81868503c607741c8819b24d11a16920827f25da2394342415b89ba0eec88d845b0a9207c40ad96610916393c13e9201200d393e72f8fd10916035431193711c9e0a3438b85f12ca23b5c7708a1482b7446c2dd858d16c2154422d96e509ba122c1dd80d50c4651dc90d924104fe0074aef815b06260b8cb30868597221a1472f511b97e61e0c4b6864ea22b559c88d871522290d5e1ab9264a66f4104828904909264cda9d1d05f20ba1c4482c5341a1ba48da0abc15726814e66551939780b628c29afc4cf2be546f630791bca63b4f9c60950359d9e0ffc6ef4d519e7240d46a890829d7f03544ef4de39bc6094c75f4a5981162962803c0d50c46183c98e4ee19dc203448035341818e583a99bd0411c5a413cb319044a37b410499b8e2c9eb3471c7ac91bd1ec5401e7288de32a2e3952342c685200d4cde1fe9046a63b41048278ec5263a3fc2803d00728e915b6878856d1ca14cce0139474a63b009c2e39474811b082404653118cce5afc17d4321855e0c8458353078a724dc2976c0a5133d4aceaef80a8969f2b9c5e5836717652a3e5a78a8f14d60cbc5ef527d8cca12027e9c6151fa549ce06a860ea4cf04dc3a05167966e0abc5894fd5808a267a7e7d0451f9e094c72a4fcb8c2a26f272fce5f1faa094c8274b91a08239441298fca95c34af47424ad595aa2b82591c01322cd297e5c88a5f164549962ed8704a44f5b9c913525da35e090c99345d78bae2fb20d6c1ad13c935ae6b5820ca4b7112c06393229db749f476d9046a4b3540c2b75227aa9a0f94a798597062d0a9e30f82a6a3db0c4c9cc8310854f03241534c298b2230a28ccc7670d461ada8b3c011034e46b26fdd1af06251b36adc91dc8d0b) (ReplayFast.packedGroup 6 0x2c3e18a8b0f0841474e8e98e3c95332a6493d91710aee45ba93dc5710ae645ca929d1e724a53e161f98f84a4eb1d649d0526b9e7e0ffc6fb520f8aee17bc9079208a4cf248c7385265a4ca39241fd8e42a4cb10041fe90b09f77337c7dd8563263120ce01183d11066017292ec2cb0841130e26182fa88430c4418a859925e10b5e08b80890a16108216ad1d905ae077c0ca833305a92f662d48bd8a4a71bf42b749518aee2542296c1b50a59475e3029304a0b3065c8dc91d7076140de104811b14953b8682c9091211e40dc5e28ff8943b2874770450da67e143494051d39c3638bc71f8bc51c55474624c848d21152b8697b921f0541096eb2e825b15c146d63329198a3430efc1e091449fb7124487647f78fee2d9a5dfd1a10e9d2c3e3b088588d6717e45d646638e521c842fb92990e9e198c359424f961e093a5c7ce6b04a63f6a1a3c35b04f20d1a55fc249171e49a455f4b07855e2c1a50ecbbf143916763b3859d0dfd46868bb9298a2db04cc3a04e399c72417a842d0850926424276bc6a51c25368ea51835b040a368a746ced71d1945a60429294a2c74744a2943558bee1cbc8c4400784aa001a043c08706a9451e30e916c92fb0cd44be4ca196d2019a602c1892e310e5630183948e5b1514650436387420d8a392c72d0e492c1660293f894d30204534409f813e2c1282bc5ff0c02227a789d05720a5363e1da8d8f07653ba65c68ae104b23c4a5dfcdef04c246845df8ee882d70cbc0b54eb19daa06e40db8eb08d0b1a147795137935207826a8d0471aa2419276acf5721c206d476a5077a36243d2074c0e9054d223e3bc8531111d40d68da91bb25760782357c5650d5e56e2482c90512f22162730d049207e3fc4822927520591d0611a81af0e811d8e3aa87629cbf16dcb53896a9ca317dc92e896893fb397c93549d59cc239442498e58939758ac4e589fd06ce27527dac449088e186c1f54fa583a23e2e27483d49e7b09cc37e897905b2159a5d6c3d303a100f68df88450079091637e8bad048a15ba60bd1ab2a82305a77ed0830e2a41f2747c3d503a13a068428f3d092e4242475d4af033623aa71cd03d21163ff493a90789b43109cb0e41d18fc207426b5d62508993496904914707f63e2a620c4d309a235aa61dca4b089526be8328ecb20f626bc8414b238d1a262a3f0c18900cd174e3948d24863341dcb5c8e3e83a3548c0e887e127f2595418c86e3257e174a491d4ef24a5174e115845d09c61f0c1f296bd0022004c05d8a8728aa310437b95f5034d110681a8ec88633074418c81790fc20a2449193f886330a240e893f92caa1f8422e96e704564a1ca908a871b425a642b194551f6a0a0418c442b8ef25a520e8c7e126ea074437285bd03a31f840e8842b050e4f4a215c2890fc2440c55d41d183a20e0c93081d1850e0a240e885d30fc2269c3fa842b003237a40d982ed236d10ae2a8845d01e25154ab841d1871e2c8c3f0842b044611041448181236e0064a9081d11bd206cc3fa4441a2c61f82215cb230fc20d0421585d305120064a908de9088255fc3fa82a903722f94af145d38fc20a042e94b2396460a043f085f72602550418c81790512248e11192872a4230ea18cc5f706820e8c49191af1c72029c05180ed01ca4c0c1068319022a069c37b8779153d38e6a9b9312987753bc5438efc96470a0487e49f19646092a4f6ce811d1e0fc473949db93e22c545ac82b313cd1f8614387e0928b311499247e1aa461f82454d12b226e0fcc73747e1a4c21f8445483812ca9230e4ed8fa507f60ff475348a9a4c21f841c08549259e22a419e83350dba13a4461828905da2c0a461c5491c72113c4a248a98a92230c45488c324c21f841c093f92a8245a41448dc491870bbc93087e10702152414482d905da230a4a2c5e105120bb46ee907113d922a614496a28fc3474c73890fd24c2474cb2a8e71227247f426e82e11152138c2728341099e0a0c13a827315a630ecb738945188a0b743f04c3ba72a4f148d583df187522a673891fd09c613941a084d5099e137416987e105b622a42cd90faa3fb5ad406280c907cd474e23191bd85024b9a805cf771f3a0ffc7024e399c724232461c3871456230a23dc47b2015469639087292c3146860da81b91ed911ee4b5847b053f241414f4e1984aa098470c4ee1a75a37bc1c382611dc1463e2a4865ea0cf419c837848f20d109ae1a2826aa30f330c054516986824b6427851638ba60a0c5e3515fa5ce17744224455ad0e124422a5151838a5c5a89fd45128aa4eecb0e844c9a8f1c84394868d0d652d8e11a81af24cd0aa63fa83671a8e2ca41548b629a8f0adc6a350578926415a88dc54924f5440e05e9558982f111c22280c72cbd23ae95194af0aca23aa569cad31546305c15c89caa1fb4b9cb73896b2d4a0a7a87dc96912b619ba805c29f040a0824805500f840a07fc0ed410d854225ac14f87610eba2414086962c9fbf241442c4fd192fe4cea7e7d4a304f2107a7d4c5a90c66549c85e4fa59cfe10048b8403daa82091c5c7803d089915b61ad82030ad9023604683189497030c52549dba33e457c1ff8e98884f1d5c213453f8eaa14fa4e4c9db139124c6b3994ac8d672c3c4b4450192621acc99c85012c8107460c09004838b07440e2820c88570e8c21547e1acba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc366e08cc0811b0f4c046864303a1023614483d3011a0804103818705da0ba40ed87e1257e06bc1d0839f1afa2a8c129825518e90c2e1d2839f0c1d023604686431759096e0098064830f17e40e840cb806a032a0a8c8ff279e553a046d3210119051e3b4877117a90236177828905d20bb45d686450c7a051c0468333030e152458184e509d646fc19c83d30bf20c2a0a3c08d06720ccc1e982ed175a18f432285f909d6152422d84e516060ba414082a102a2051c36c918f1c9e136a0a3c303070e051c555415187ce05440098a1d2512463c0a3415187ce004c59e9289231d02361768bad0c7a054419a808d04b619141e993570bf215442a484e909c62c0c174830b85020b649fc830b1e7a0c3426dc461236e006424f849d0d0a272a186cad100310c2e181830b1b46463a185cabf060614348c7425b850236fa0a8c08d05da2eb4322863d07a64d5c1a0830b08b65b9c14081510c1e4fe2046c2ed011a1524581408d85da0f4c9ab8bad0a92023419a86d505d20a0431e82a10bf2113c22d84e909c6136c50e81470db2096c1868e4f156627da0a3cab915e62744563814715b5136e31e864508b613a42718b3d231e1994944894300261f0a046c5f50c7a191414082d9011905467e9824325ee266c1028150811b0a849ab845b068225148d7859d2232023201ed1bf007a142426d41518cca05424aec0231a950c365c7826104aa385205dd35707a602ec02f834105b211744a280d517c902ee02f81e50682440c05e80ed04fe5494984830d0eba02ea4a2d541128902ee05d8978920b41bc71f83ff2129240e968906c843b14e439f41c5843a078409b81c4917f1de4554487b845602fc22e80f88feb499485546fd89ba19b21f6ca6507d91b662a4907089a7134cb36466f8e2a3de484b460ba11e1c4c84843578cce0d5c3b34325a4d63cca111c1b31ded02e638884f515b9017e05c813900be081c05c8223014e4012111c38d017104ce24c8f9a814316f4303969714aa1a948ad405f817204cc050813302fe04cc02f8223250202e2099c1330172029c07a41338266029c05c41c592fe0712099c133064910863ab875d0e710c9605c9521223504ce05c81330172029c7e842d3840a57dcb7c423f847e593a151c6f902231de439c40e38d460faa05dc30b04824e7c33740b981aa297405c80bb05a6038c27785bd0222346c6b1845f120504461d1839f2aa9038e10592e4817713bc05c8a5d044602ec05e925f01f221ec0bb811104fe02f407c8b0f054502ee275832507aa03542de80b914ba088c05d805f02ee038c10693f109ca3eecace82230842044443d40bb864a028c05c8a5d044602ec07c432581aa16f405c8a5d09d64fc427280f502ee581443d93592aaa088c92e42d389d60f5205cc4ef0171055636c86cf0b9a25748b1861b0e421f52073cd1b1716350205cca5d09d6088c06a80b9074605340aa805f02fe03ac07383d51f4e4fc4272845d0a92261c4d896410c161fd419285bd1d9a1b2c37e8251117e197c78a82d305ea2a5c14648bf97fa0cac5e547f589ca16f47668abb0dfb5a7445f432589ca52ac1d1814d09d6088c06a89872c8216f47668b3d167e2cec5a083d908ce460a0aac0b914ba088cb5891cb27e2117491380d50b7a2f941118bc7014626441208154817313ac05c80e702fe05dc06a8a5d04464fc4272845d0a920c941d282a3130e17c4b2095550c1716f47669113220a3d845fc910e864b0c9422e80b909ca52ac2a48a5d27e213ac1ea80e701d605fc02f80d50b7a3a3c123860b174a027caaa87f4864b152422e84e514ba4fc427580b901ce05dc22780d5146e0e944c395550b7a3b345538b3d1682147c88940b98a92153c22e84e514ba4fc427580d50b7a3b7c1ea8b61044602e405180e505120a1413f8955133249c48f182f90e7e3a348fe890502b6006423086fd06493a362de83d51d1e46444fe8e8d07fe098413190409dbf139452e93f101aa16f427583d51dbe47f4aaa815a9dbf139422e844f146d02e652e80b8817702ec4c84be595764fe23fad6810fea0aa45f28edf03663d825d2c5bd06ca0bd48e28ba5173d3a3e2de969b02de2814826450f88660224287894086ab1cc41aa4a37946e2c325d2cbe50b5e16b418e8ba4965702dc1ca4a5d867a0bbc0bc8a5d01aa16f40c484eb04460f542728b2b2012499a595ce8f050a498427284eb07aa05e452e8b2b01aa060422e854921393a3e0bc8a5d165606040c484eb01aa493c07a84e50a920f5417492612139297606a85bd030206242758223040a3a3c1ea9521273a0a1413f84e508ba153c2a492610e7e426c16c903914ba21643ae88e9175e2e7c56850398b7a41c4b4d9038a13716f484d8a5d21fa006252ed19114b940e67fd9095207241ac8498f3f2603127c5e252a58b8e483a747c4eb01aa3a3a8c8c207040a4a9284ecabb213716f47668b9f117d3fae84d8e4107e642727f0d1731d520fcc8c84f159e2a3fac24a8fe096ab2d5490552f181aa16f28ccc7210e524662901d48124054a9608992a48e37126c38d4a3796762c6c51b8b3e917f2fac5fd8bf7117e2ff296dd0ef099a3d7a96cc08908394aee11a81af2d622c84b75450f8a1e107a95ac7eb2a114a96b3695c125114a6637b957aa50b1d8c26d5281871a26b293dd1fd22bd) (ReplayFast.packedGroup 6 0x63e64581430c5e4a7c34f815d11ca2b5c5d38399131a263c15e8bab06ca1dbc3cf88e7179e4c1c5a796450cf219cc9a181690f8a147c3788543031e0e643e88889114e06ec99486030bfe180403687d88f3f18bc94f86390f9227fa31cc2bd175617e45d6805f00ce18bc15e8bab0bf2357402f96610512440c55d85bd209918be31784e3179918beb46862f09de299a317cba7057a2eac56b869106ca223c5e786f100b616642748b4e8b330514107851f0322049431c44bb8eea1a442fc89930c5e269432543ed89ca2f321adc45b15c90af615e95ff15ad0af61b68a6c84f3190490395030d4a16ea0bec05f02fa05cc959424783a20a320fdc4ab254507562de92bd019d05d667b92aa821b05fcafe405d80720192001c00303f639340868ed303aa426481e80d104ba277a015c3d3019d000e0fd8e4d03aa000c015802f005a42fc7e391bf2a82166c90583ec8007000c3d1879f019a091c8698175216a075484c81fb1c9a098c0868ed3003e01740b283d509763d52001c0cd048e434c0ba90b5021a3b4c0fd8e4d003e07540019441200609f485282fb03721304867424781aa07ec72681d5048e0bec8e590b507e616e42c790be848f075402f81fb1c9a42644468165207a0974521417582ea07ee033817f048e043476981fb21aa075484c82fb04f2434ca39868504fa0e0c81e8067217e0e04801828f1cbe542496987ed258a1f7c7e38251293909e60ea82fb048e07ec86a810d1da642642b8827d070640f4033900304be18a402f8b352426278c15792b4848f035431181fb21aa043476981d5030e0bec13e903d20060f4c85a8579242622c4b7d91db18263f1a086c10d03aa426481e805f00ce393412e828527e242941d48b2c821b075484c827f050a40f480190a505f60ea41238fc7021a094414893571615091e0fd90d504fe0a1485281d5213240f417d8d5516c60d6c726825d057a0a3c054801104f2092c99182470b320c540fe83b3070245e4551435b82e229c215ec2fb16c6429484c903d0752400c12e879921861ff43f687f9057a188c31487e321a507ee0fd82891da507ee42e828103aa0a1c81e82fb03f63284033805f07025bec08641fba07a075484c8287214a0ea417d8281011e355472680d104ba07ec02f85b12a4254dc1ad81c5154a2a8c0dc85f70082433c94e915b0d4a23920fdc9dd1a422e840fd89c890bb0a040ea909901aa0a1c9fb903d214a217472680d104ba167242ec25b2df60a7c307481d89fa17720eac7e11c9a075486983d3216a0fccb6c90be83ab07541e990b483ab1f840bac3ff1c9901860ea90ff02ea01820c1c18324511fc667b82468daf03545d645a781123eaa029c90508c21fc4aa090fd050209fc23087f12dce108c4618c310b4e46a475391971e12016402986d68b4f09842d385ad1d523a4c5888df48fe338647f74371a8520d143f8881d06e11d8e97691bb062d1cae210928e8e471d544dc468b840e2c02343c72b0e465afc92c453d8bf24da21efc0d5257a0e4603480ce830f05fc03341578ef2061c1c8815707be1b6c34389b282af061c29e81572469174e1e996e7019d0e4e02b89de82af4c7c1c885d311e2061c0ab85510ef214f491c839326e62acc4a481df032a4df4a0e80d505de4dc417283150de65554307904520923cdc5fc904a8ba70e4498f818702ae15443bc853d07264ba40ef873f14ae2fcc2c8819518150e460ab853d0722273229bca7717f62ff450589cb17950e4698f8391030e055c2a887790a7a48e41c994b703be1cf45348205135211341f0895a87bf061c29b4391a63e118c29e815710b9061e1c8818685e3471c7ad91011ec5061e98f853d02ae061c95c85f908c5061e3b18157263e15443bc853d11e20e444a481df07a6081410381870bee26a417883df0ba61a2c60e43df82aa0f7c591844c87bf011421b83df26da5afc8cc42f19b420bc23b1c157263e154429e85d12372311a0abd31f02ae25d42e891b90aa214f41c9828903c11b3eaa883d08a6f14f491a43e3a0ce474484242f19e060f8422641578d9e0e4c29b931f0aa214f409c922b027a2b1c17891bb226e25d42fb83e302ae351c022853f2c3d0f8e01d928509e1055e2fb85f9072614f498f855103c2081c89b8779206a13c40ab876307c6118c781892b12b125d629e82f924690bc61c9931f0aa214f4915813d02721b3c17880a7038202945b183d5003a0a2493a8975019e13c40ab84628d9f0bc41c9931f0aa21de429e84ef0d9e1a44b1b847d0e763c0c4b3858f00ce0a2481a42f18a7a0bc491a91cb030d1b3e367853e821304249384ad1a44e4fba563c7790a7a12ac2588e52957350ac9bd8a20956749249c081dc94cb392c72087131c992976525899f0ec2367c2264a55805215ec90245f38eee1c842f9863b1fba496251bc6852d3d27de86d90df21c252fc86b49d188b647da4e5c2bb08ae25120c8c19125f126c637292bc93330aec5ec892c932319640808e8a930f0adc19483ae92ff0514b3a4979865a3b6a4a2c21500ae1dc419688ffada64c2a370c0b3243a20bc3d646d580ce03d207cc05f00ce03e2356c5c704e11a1602f80668bcf2a542da86ad0bcd19763ab935087130e247f3459d81aa0d9418d83a917462772032c06700be0192286c6e10c8e16f226dc6db0cb9)) (q (ReplayFast.packedGroup 6 0x152403a816906ce028453382bd175605ac1b292af09d62d3c113877714022f3c3af873f0a361c8cb6a84e5179a17246458a470b2227c206cc16b00ea05a41b380a114ce18bc94f82bd175619c434a8b4f06ce017c4ff821106ca13944738bcd179e1a74233851f11f22224445887d10ea1ec426384cb094612840f981b307e60fbc06c41bb979e147c2e483ec82d70af45d5807502d20d9c0508a670bf25a3c5d6862f253e1dbc0b5805f13fe115c2fb85e10d961d3c72882350fed05ae15e8bab00ea05a41b3862f0142299c2fc805f2d1e27fc22b929f0bc2322c34f80ab2aaa3ea20b4c0a114c605a4277929e82d32e9c0508a6300be27e40b4968f057611920b4c0a114c6017c4fc8075174e084c15e8bab06ca17e40b4929f02d6167c2728bb50d3a5a340c7c77106560ad4a5d416b86ca0af45d585f922f105a619e93691345028615e8bab014205740b4834102d617e47d2416bad1a01d4050815d02d20d04317836706ca0af45d5805b0d22223c5db9161260e1ba45a7859909c62ed20b4d68d00ea05a41b3805b01420cd494f82dd06360af45d5836502d603542fc89f9260e0ad457a8b4e82d701d40b4836701420cd494f820f06365a342d782dd00b647fc5da968f056e2bfc26e8125169d05a6050833502ba019cb468075057a2eac1b281691aba2eb42de805b260e2d3c09282ed1c1502860ae82bd1756028494f816b0bf25a3c0c7863913fe015c2d496610b7a01a472e418f81424a7c19682bd175605ac2fc968f2d1a35740dd818e82d7028494f82dd00ea0af45d5816b0ce21a545a796450596322a16ec76f0ee205a4b4742cb81420574b30968d00ea0af45d58695169e049494f8671041e0e8c16e83670ee20ee4a26968f176a1ddc4c986b524160564aa6876711ee0b2c37b94eb1af64a1216ec0a102ba598403a82bd17561a545a781250ce24a7c10781692d1e35743b7944d179a482caa682e70b6e3d820b5c0a102d60354b468d5d02ba598406a805b0b7a019c72e41bb81424a7c03a8367056e1b1ca5482352a9a2ed20c7c0a1253e1dbc03a820f1916063c4c3882711b255ba0b5c0a102ba01d4b46966102d60d9c4fc805b056a4f2a0b5d68d06ca0af45d5873f13fe01542a4816a814313a45a782bd17561a441b2888f0376138c03a862f06ce2edc5a78bb508ce17fc5af83a5057a2eac34885f70eea46242fc851f2d1a5a5c050832924fa44320ddc0750c5e0d9c15e8bab0d220d944478bb722c21ba42718bb52d1a016c2cc4075857a2eac16e89cf00be28d403a8aef066e06ec33c96370a921a14921433785ba273c02f8a3500ea2bbc56b821701aa5a3c3b9831b066a2b14b468143130e016c9a541bb857a2eac2fb807515de1a943ba869105ba273c02f8a3500822b5c2ff8ab7074a312496f8f0480eb0b744e7805f146a2b5c196821701aa5a3c3b981bb075e209c46c80750e9a16a485e41bb95ae0b744e780d503765a3a03acacf057a2eac03a853115d61bc419b8539169d01d616e89cf15ae0354b47805f146a08ac15e8bab0ef20cb410b8553089e16a40dd8074866f146c56781930a860b744e7805f146a2b5c19686b9042e0354b478773072e24e449d82bd2d1a357415b8987077218c441588230aee19cc42688a509f61a6cb0542dd95ae0d6cb478409253e0b7415d8337089e086427c8a35065a357403a44f995ae0d6cb478409253e0b7415e8bab06ca13e44738aeb159e1bc415d8337089e0e5c2728ae90e5a5a3227ccad706b65a3c204929f05ba0aec19b844f0432178431a832b2d19102656b835b2d1e0aec3b98337019a0af45d583650d22102404684ef0a9228d421384f90cf1102619b82bd17561524b1b435b857a2eac1ad84bb15dd0d6e56b8771066e113cb4682b506560164468835a866f0af45d58365066e17e450b4337ad1a2b5c15e8bab08120c6c1958329063a2bbc51a8c8b0d221dd4922833725be16e2204cad72d1e0aec3b98acf057a2eac1b2892d10522304204929f1aba0b7422b8636881316b422b892d057652d457287750d2220a4460882b109a24fc3198ab70bc246acb1b8a010812146c9948aea8d8f016c10b87730b5a5a444c34679956e0af45d587750d222b5c1b285ff0e7e1ce48bd84b3134a5a3cb4682a90ee60ca402d8aff023a138c2748983169d17fe10b82bd17561a442f085f90bee5a3c5c086050562167c31883292d1913e61d284ef057a2eac3488365111e1dd40668a352da2015c645833509c613a493e8b4f07aa5a34034832913a9119635c86232d1a3574195892d104e1f9c02c826685bb1ae43a687730c465a346ae832b0d92343449641bb856e5a320b5c0cd02d25a3c0ae862f1aba16f403484571d2905a60ae862f253e2b5c15e8bab06ca03542fc89ff03762d3c09281690e7e1524b6a938b0b3e5a34b30860f00aa05ac3e387e904cd05a656b81bb169e0af45d583650bf2239c5e7851f174e1bc40928169191603544ff820f0ce217fc22d80570b3213e45e6846527de2b44b7382dd188917fe317929f03762d3c56b812501aa27fc15e8bab02ba5b542cf968d2cc21b1c8fc816a83770af45d585f906ca4c1a0b4c2bd175617e4317929f15ae2e9c1cc836502d24c1c5a74169864e050c06a89ff0bf2083c0928cd9046a239c5e78169016202cc5b393c51791) (ReplayFast.packedGroup 6 0x4302084c10b021251da396c57924291bf610b89868323147c0c846c98ef21b2236ac78313a1067601c87f0822b06749d44087822a021a369c3c3234114260e680b91b790686a0b81a089130f3c6924117822e1222222c50925110aa61d382a886430cac19043b1a3ce3f3a0d1d3910345082e22d86130f061114225847f0416030c33283b1094a1344a224361834a1c0c1b046c98dee1cda0e2c0a703891a6e328808d0c95106620f9169083119e637e924a8ce73ac476a8edd03663d7a337d661248a363231cc05f0da918de70583fb1bfd18c67b283fb1ed918be31787730eda303a317cbd10ed62f522dbc4571415167667184fd0ad230b424394f9022514661e98f810c6e383c1ff8faf0a320fcca398f8e8a3318dc70785191f5e0ffc31745198c4614647d88f430b6e3af431b8e0f003e03441e98f810c723cac318827d1ee216747b183f32db23e3a318cf430c6e383c129825d0c623c5a31cc579269116de1e985191f6216dc7cb8f430c6e383c3118f810af2485413f88b11e56476c41e83f328763e3ca6a84232dce3c5a2dbc3d30b6e3ebc31b8e0f07fe3e022dbc0810c6e335c1e98f8104fe16dc7d086470c72163c2188dbf0b7628e436980ce8c730f4c7c086370c72383a28ccf430a3218dc707825304c2097478b8faf0c6326c47b145198c6219bc31b8e0f1e8603441408f171e86035479592010a3119be31b8e0f05020f4c6df8f810c730fcc7c745b787fa0fec70785b71f5d18de7a185b71f5e117c7c783f10c5d18d689980648c630a2475e462f87a63e022dbc5b70c1716f42ffc6850be713bc03445b78d0a5bec342825b1f963d0c342806917ea183a2d2c43128951666031942f006a00dc87f44fb840a46e47da44a3942627044ff94a914190ed690591772a990ece33084d2848b082418a921e847f4e8c337860a83d307a483b911683d307a4886849321dd07a68d8848f21d905c698a93f881b305c413f828505da0b8c0f483b301560364142827f05da0b8c0f48245076a03741d98067207e38b4251939881b30a1413f82ed05c607a412283b501ba0ecc03382f902e20a2411f80ab01b2128c5188aa3272e0ca47158e1b068a2ec2251c28505120be406e82ed05c607a41da95ed0e464dfc25b95d681b30ed42518067011e330c09f9717124e25f42db80d88947417c82e8577205e19647f9848b0d06232c4598a20847f0a1413f82ed05c607a412283b501ba0ecc17c8171051208fc355937f2bae128c1c094fb2b9227ba251c707096e128a11fc707050a09fc17682e303d209141da80dd0766019c0b8885f098208fc5698aa3175e4e5c71d423f82e20bb417181e909820a1413f80dd0766019c17c8289011e08fc06c93d9070113062db8a951bf512b69df8aae848b479c1228bc2876b02945b18d9a87670ed41d9856303fa4a720f4c28524c205c405581e8840f428c388909e83d30a2417c828504fe05c406e82ed05c607a410395ed096e461a103c067040e297c81f8e2d20a23fc4827902d178a122c09f810b27524e62103c067011e081c1a3925306ba004c2b6912d11ca4bac06c4207894613043e784ad1c72081c73084b70645081e10387131e25128e251848b230d128e03391d31dc23de49cc905c83d30b8c17680dd05f205c413f8289050a075c9ff9235015607a46c684a283d3297c0f48bbc876b0ed46c782e30eaa56e2103d0890926123c83684c1211d037605c813902f90366717903f20b6417c13186c116ae2cdc4f291b30ee64cd406e8b1325ce2d2a062c347018a03620b8c2ed040e02e40b892d5019e45b40be4207840e0bb403383d316c6033a103c06705da09fc14480a9243601ec10392f72646597c3c1864a840f472c067420182e202e604782f909f6472c11c830105e602e410087cf04fe0e941cf8289070234746a08d1919f234f4694857b068a1c4c5cc42018172082c100854901f102e610087590aa617fc075887b0ebe081c2f9805f2bfa145492491cb0b4a0bcc17c873b0b3209fc144862f0172360a317c3a1073e2a8a05cc2390af634046c08d73017235da2ffc08f23960bcc17c827f060208e427d83a5073e0a241c08d1d1a8234646998cf91a7a12645e245f3830e075c27d82f9011e472c180823905120e941cf80a70702350468c8c571a66257469e45a584fe343c69982ed05e63584a358d788b330bb40c38b6089f71d943ac8e0709f306bc11a83a3073e061c8e58cb1019d131e0408ab48947445487390e10e224392250c027274d11960db840989360fb6014812f24da0f421bec5f323490d9e0bf92ad00c604fc01b8035044236f21add5ab0cc225b20e2d17f2a4254dc0e243378f064bd219ac21b06fa4adc4aa42dda2ca45cc24b8f7e859715ec341422384463dfa15ec5a5251506ee16686ae82d71c4c1b841698bb655244af86ff06ae4a7206cd38911d10286050807502d20d9c53380d90666322c0b582bd17560d9427588e703762d3a06cc07502d20d9c0508a6700be27fc108862f253e0364b47876f2d1a0b2c4bb8b6685970b2c03a816906ce18bc06c8d5d0142299c02f80ab278a4b9c2db904d2aaa1b2c54b42cb80ea05a41b3862f01b20284533805f2d1a4a7cb47876f13fe08449198bc881b30af45d580d902d60d9439f82cb0a924e2a165c2bd175603640b583650e7e))) (q (q (ReplayFast.packedGroup 6 0xf3c10585491cea18a4838420b8bc23e7a0cec6232a4505d617681530c560ff43f08df6819715dc3418fed24f1018617682d900c23abc17785190ed6032c1258eaa81970bb416c80611d5e054c1e7813301960bbc28c876b0e260ba42ee8ead02ea2b2c24c84fd1d7105d627985190aee178434188c91196219c4598d131d6e13f475c873f12a608c45a3415382a60bb403083d31d65054e1e982ed02a63df40ba8f7707ea3dcc60284011bfd05d617681531efa1dac3f08dff1e6603443148a410a923dea0a9c0cb05d20b6417687e10dca5b646ff8f730b7a3ccc31192bd01a23c4452c87011e3d04ce03082ef05da14643b587130aee0b642af86590cae3abc7a785ef116e20e4099927929823d1a099c2ef05da146416c8659091604cc1ea8f468267122c2af82ef05da14642bb876b0e260b6403086591d5e17bc45b88390cae3d3c32a80cb125e3d44a228c21099e004c7a494d90fd9032e03082ef05da14643b587130aee0b641e980cb0abe195432c86570bde3abc7a58f471e9e22c445b8071004e20f441c841111a613cc2458481099e1fda065c2ed00c20f4c17785190ed61c4c2bb80cb0d06233c4658839116617bc2e28eb524f23dd2065c2ed0bc201841e982ef0a321dac38982e902a6032c0ba81331f220ff43f08e02826705d41df82ed05de0ba428c85e10ed61c4c03083d302a6032c2bb85c52a1a22d445988bb0cfa1ae43f081330307402c1fe863682eb0bb417782e90a3217843b5871300c20f4c0a980cb0aee3acc7ba8f77239e47bc21288b71ee61ea466d8c051bfd054e28d849903c61cfc5978af081970bb41e980cb1eea054c7ca87e107fe380a0a9c7e12db2380c1f98f8281970bb403083d305de14643b587130aee0b641e185c50bde22c445b87a902a63acc7a38f3300e208cc06592191bfe15f422f81751ee61e8c788415385de0bb428c85770ed61c4c1e985c50bde22d445d867d0d7222cc1e182d90266054c1378549173d054e2a48f5082670b6417685bb257a15f4451822f04663c32065c01f150901861e9813305de0bb428c876b0e260b64030827f01963d2c7a38f1b1e5a543445891db0ffa53541478f0d033a55043f840cb8e2615dc119865904963c8478f83c30b8a543490c88b50afa22ec33e86b90b7501860a9813305de0bb428c876b0e2615dc16c827f04160aac510824b116232ec7a391db107a0ffc6fc8f4b0ffa50ec3428183051e108c05480cb039201820c1c68503050aae78d8f211e3e09be1df865904661c4c2bb85c52a1a486445a88bb0b4619f2125c7130aee171c51088b10017476c07d800a84173d4c7ca8f29068a2e62005c6590015054e17482ef02660bb43b582d907a6178439f85190e2615dc13f8b4702a6082c11890710e9d08c615682b705722ddc5ea81e51429082e78d8f4b1e5a171c03c8a21055a1fac13741538a321c4c2f0873f168e303c06a8a1502a63d1c78d8f4b1e5a0aac4eb41538a321c4c2ab88b5117615dc32c868309161f62099c2ef05da14643b587130bc20ba404084a707aa09fc3fc81530e7e140c83881330c56303c06a80a922624bdc06a93730c1d04ce0998f7682a7129c3fc835d09fa14d411882e904fe0bbc17685190ed61c4c2bb85e1010213f46178ce30ad2121c009944502a649242b185bf186e146432c83d50496029c39c843f04163c647998f0b1e6a0d142c4875e84170e2c10589da87174abc1c583808e7343fc1858cb68a6b492404080a9017e08ac07c435d85b20ba413f8081186e0d743fc8231094e0f5417782ed0a321dac38987390b8e2f141a292170bc214d47cc862b177a4abc5dc45358a3215dc29a94d10c562b8c3ff473987aa146438985e11e3e3c8c792849317fe0fec95791750e721fa47948e5f0ef628123fcc2ed05de0ba43b584a704fe08c42a487d987aa146438985e10e7e140c32f8e4f0ff21f6478f47f989323c9c3ecc3451779140e3898bfe8463129c1ea82ef05da14643b587130bc20ba416c8f470a061f64118873f17fd08c617682ef05b2129c1ea8f4705d214643b587130a061f64796951d04fe3c6c2e38231077e32ec0408c370ff216747a747f985b20bb465d82ef0a321dac38985770cae4e1c3e388c90c4618a444f8f530afa3ee492896a70add1f6665d851913f612642ce8f508a0709fc78d83d51e8e020428c85771e9a288445a88bb0a0627ec24c8f5108b20fbc7a4450387aa14642f0850317fe15647a984210d7229842de45039e8e0fec7a644a789161dac17782ed0a320b6413f84a70fd21fe45e287d9196a3ca4311862b1f72140c79147f985da0b642538f5305da0b641e98f472db21fde3f087f19e921fb61f98df88a0748dc1e9951d0a0649442de44a785b209fc245876b05de0bb428c84a70fd31d3c79644a785b209fc24582ef05da14643b587130c521f6478d85c70f8e195c7a787e1094e37e41ff8f468fb3122c38985770f9f19643418d8511951f1e2bb8cbf0d051ec61f88f668ed71f843b547a3878235b23b5c2ed05d21dac3cfc3d31ec91dae17482ed1bfa0ffc7b683f32db23d9a3afc233077e158465e88bb01fa235c165424d8aca1b2c126474f978a3c622aec817003110760428a4b083904fe1ed855d14790426084813e8e9b040432c94b88e6f040432c91c882170bbc16c91972602) (ReplayFast.packedGroup 6 0xfb44188837106a083c8ed80fb113e22ec45995152a321a0ca0d8143069a0d2c38682bf037e28649099509016a415c30642bf8d421f443e68809114a1614184420781aa16f405d40738fc20bbc18d82ed05d20184001833d040e0afc1e98e7f020211ec71482d900e60b1c7498579005231fca2f83ed1bea122cb2e859d19c6230c2b18e670b750b1e1a2841111ea476c458840880e70afc714834507a639fc014810108f606a40398e9308220b1c3f9870710721e5c4698cdd091613cc2a04073836637d47148345035202041d880730152049402f8a62858f15e45cc407382020f4c23d807309fa140a039ce29068a31f46408101076e3a7c163880310de01cca0f42bf87a6196438982bf093e32bc16542bf8e2619640808e21178a0d1439b849d2cba49fc2448e731cf213f46f381a90a05081e19e83d300c2000c08087e1011a0ba416c82ef05da0afc39f847b0aee1c4c2538b9d040e39e41aec1e306b9129e13f8dee88f739fc75184798af2119215fc33d07a6018400181010fc20bbc17682bf1cfe15e413f8df503660fb4b2e881d1d2601c454187a10f5620f445c840f08131cb422885491d310afe19e83d300061f8403082ef05da19642bb8713057e2324341849f2cba207413f8e73084a379a15fc33d07a6000c3f0806110ce09fc2048de7241a0afc73b44098e26196424f82cb0196232c459950d1bd6177440e84f3140637b219ec3d300061f84046806105d20bbc7548e6d1cfa1024713833d11361eec634440985de02343f08ea900c20f4c73e849f0af6000c63c82e91cda0d140e895191be6200c07d87bd1192226ca0d81a90d721cdc7488081015203542de8ea501760fec74b433d836609fc6f942bf903a1094739420b868a1222103c0030fc2018473c849d178a09fc710407382020b1c3ff87ef10061ef42e38acd0d5a04b409780ff00e6083c47d4025804a06cc4c840038fc20b6410382ef011a0ba45328e41094e000c03083d31c8610241054207840e0b641e982bf07fa0fdcb6c90a6857f0f4c10382d905de000c030847b057e127424f8549215d0afe16c82e900c2081c25383d308f20cf401096d90dca16f42dd92bd0c4615f429a850d214e3f14a50802d04a642dc15f8a59200114361e984a705b20bbc001806107e614ac7e1827f0e023ffa23cc3d3040e1f8417482d92db23faa19ec05700b2081c16c83d305de0ba404684a708f61434001871308f20cf42c78535a0620fcc819447ba1560fccb6c90b888f30b641778003094e1c4c02b805905d2023410384790a921cfa23cc2ef05d20234286833d0b1a16442c585650ac60b641768a4d16a20ce4b668b39055e2c5423d93c50e963f2c13996e10a9211e4382433d8b762aa419e8a4c8a571c4c01085771da206cc90680d11572109485689511ffe42a440e90ae8a1700bc2c482532961129e10382d90fc202341e996d92165102613f92a51c39082e24f871304163782103c4a70a920b641778003011a0184174873f08124284103909f093a14aa204c2d900c202343f082ef00061024174808d05de1cfc16c800300c214d486687130a160f545ff849f215d14d616c82ef00060ba4046873f00c2127438a852b97fe142e28584e91821142e2d78b468813432c8688e490e2a06dc2bb802129ae431ca6090b1169210241f986550a5603f485d84f32581129e16c87e1094e0f4c3fa4503a492020443d80a8894f0f3c93290c5079e0ffc9328e4488b312947e0801708b112266559518884b1714038925726f62a0a208c34500f21ab204dd209106e22ec41d87bf106203ec24f81010cb25454a8c81752836332c16591410ed2083c388809b1abe30620bac49f02e9025e38987ce801f04041198805001e545401782fd237e4472025d0631c623b241e180710b8a17ac3df87ab0252003c025809686bb12741ae871113223b44721895100b22ac21fac10324050e2e32c92f286bb009401080291bcd087e56581b3268a44f20edc21f03b50aae2bb857b225105ae8a7901302d63baa137ceef0366448211dc7130aee34b2118c1950a1630048dc420b8196157c90741d1836600940808659068a495409741838e6e45520bac57b02021964a3e4153856a27e2099c60f23ea02aa046c1330dae0232099c3d305da0bbc16c82e905120a040e8817502a649840e883c902661e0c3f086510b7604540508e6482eb0744807937325ee05d40a9c63b02a61f847384175813218e41e4817523361e0c34d41758132403c1a0821b135a1e0c7db8b9b0fc2011a0a9c9850c264d7a099c7831f6d045608a856c80c30f4c17687e100c2054c0998fac82a71b5c3f0813305da02341e981531efa3e741fe8e0a82a7402c200863682671b9403082ed0266054c2de864302e9054e17687e12db204cc0a9417587a63dfa0a9c15302ea0fdc1e98dfe82eb0f4c7b9415387a63dda099d6d90fc20184176820b2db21b943f085bd0c8638341f98f8c80c30bbc17685190aee1dac389813302a60f3c0308027169205d42ab88b5117619f435c81830b76548c2c780d526423e242a4820b84160ff47c2420b847638120c1c2ef05da14640a98061004e1dac38981750aae22dc41c813301962d241e7820b091230140c1420b8fc2152473a83ff1c1105d60ce817502a60bbc17685190ed61c4c09980610196)) (q (ReplayFast.packedGroup 6 0x6c32c823300c20bb48b780ff2a32200c400804b231a0b7403c80cb010201cca83914f0b7e16041e0856081970184036802100060404119808d22aa0f0c3ca802d005e3f8c40b914e80f30bb4177808d05ba006c030918d00da01e41fc914e80f30234039915500f2032a025c0610036000c01280ff2a3203ec46487ff0ff6200c3de808d22de08e41778a99011e1964007806d004204043f0804b025e1a0ca0d806b03520db435c80a923c2033405d82610c5a0b0207fc00f000602341a280cb84fe407a025cd9d1b32023c32c802102021edc464812f025a03fca3d8683283606c40af95190e161c3c35d827f0ffe407c3f7826b04e2182414991e0804b023401280610fc2000c036800f00360f4c1778a99019645bc0258e230802457408585492319042e030800f0366006c036802100060404119808d03a20e2c097901f05fa1eec67991bf22aa3f8c1e18071005a1e42065c04b036606aa025cf0707fe3bda012c00f00361c4c04682ef07a62a64001806105d20bb418d804b019606cc0128371084a2e749648b9f203a20748a940cb8e263bd404dc09b1739012e007801b0e26023417783d31532000c036806105d2012c06583ff1d862f141a285c70016127424488b11de65bf4313854904dd032e38981b3241a00941b88b9d093a406480d80cb084a4052065c07307f205aa039c4cf08b1012e007801b0e26023417783d3153201b400187e100c20ba41768073036600945ce8239009617740658fc880970f4c039800f00361c4c001806103662e7411c806d0042040411987e105d2012c065c62901a2098475f804f038a2ab205ac8b12df901ce007801b011a0bbc1e98a9900061964030806d04660bb418d8073093a127c5658ef3103a3bb41e185c5016a228c45996fd0c523b2205ac5810b063bac40b8ec080e71c4c32c8021020208cc4c8874d0d060ffc597815f1192232c64e8c9901f622cca8a9519069201cc778881d1dda0f0c2e296fd113e189482b857f0b065212039c8670cb208cc1e28471283e13cc2ee8eed0b8a5bf444f862520ae160c3a8401b803601b43f0808d05de0f4c03996d91fc101ce8b983ff2351006e1e9801b0fc20bbc48296d90631014e06a95228037014c37292f100a61b94b6c83d3003601b417792bd13be094c7f283f31fd1014e00d800f00c2000c08087e1011a0bbc1e98a991186014c05a804f0c5201ca05ac7e105de0f4c02988c3001e01b404682e901aa02d431483ff0472081c19d86e3038a2cd45568b2906da1f6c5ac40b585de1f841e988c3011a2a64007806100060404039d17108ca15248d3404f9d7e278a00dc06d05de03441e9801b1df2013c1ff8f08809f1f8417796d91dfd006e1e9800f00da000c3f082e905b20bbc13f801b2db21b9402b8059257a16f42dd9201022a013c1a28a3f16120ce41578b24809f40841f9902680370f4c03680d705de01cc8cf82ef22e20efc13f902b1bae003c030806d0042000c08082330fc20ba4176804f08c20afc00d810a80e709fc1e9800f00c201b40108003020208cc3f082e905de0bb41ff804f08c2230c11c9021057e455c1e1801b882201e49d2400f801e0ba4177801b22860f4c89583ff00d9006e17782e9001e0f4c3f096d91151003e036806100061f8404682e905de003c04783d3055602d4065823900e6399400c86e5257a081c829801b16ca094c4ef407385d201843f0800300da003c1e9808d055602d4065808f05b20bbc17683d700e64484b6c8143036a152473441438556023c2a4873f06ba4492065c6590042040424f92790196332c1f68831106e1c3407d88bb2a2a5464a0d83bf07fe0144ab78a1927bd02d61e9806d0fc202341749129016a4b5a007c3d305d2023400787e125ae0ba4046800f225201b405ac3f32db244d2007c2e900c2000c32c800f07a601b40a196d9035202d437285770042040411981bf257a16f42be8fd901aa09fc054806b01020c4c369926e837f526400740b59dc60fcc772400f87a6050c2bb800300c201b404682e90636003c1ff809a801f0ba43f080191dc602d489c82e90b8e08e42bb87e105de0bb400741438fc20ba4163814307a644e20a1c1430b8e06fc2bb81f8858f15dc0a185c7037e1f8417482ef05da0f4c11c8ee303f20064007c00f223e0afe11e82c71cce02ea007c2e907a61f8400c912700061964030806d0042040411983c300f20afc7eb855d262a003c89184c510e2125ca0f42c7810210c405489c508350afe1e18079276108f6218924083f30f4c001865900da08cc17490530dca16ec95e857d0b1e3f5c88e83c10f36142a0dfc577000601840d5c1010355050e2bb800300c204040a181ab893e0fb20a1c57700c201b401080030286264438881ab05d206fc13f84b31dcd06fe259901083570ba405a414385d2122c1ea80b59dc609fc806407380da0ba420083d3223a5b64893406d80c2000c3f0808d05d20bbc18d83d3067a01cc7378c6318be0aac73180b504d201b413f8de480db127c01483bf0cb20404065927919960fb43868709106220dc10781ab01f622eca8a95192836050c9b1869f10262054408880903f223cc184806d0b8208f205ac7e107a60ba40398e63067a0bbc73780610052000c32c8b49093e0efc04682ab18be318c08082330636387c2e392091996) (q (ReplayFast.packedGroup 6 0xb4025859f257e00b42cf804b146e5192025c0030096013c016859f0eca1d641d2839f0512192c1c0404b809e023c180802d0b3e08e406a8285014e0a243428c61035e09541d083a3074a0e7c1548b29163218a4025404f8006013c342830a809f06bc11a83a5073e033c9438380805b01440168061009e09fc036404f9a0201ac027828d00e60b8c03c406b87420e7c047830100e6029c0504061805a014467c83a5074250f46948d1d047206bc03080b9191a009c038806b035202743d087ab01f620f445c82e300060a0468c8d1b1a7a0bfc2e296ff24ae2bdc2798d41096234ba035cd1d07420e7c05040619a3a0e841cf80a104fe1a2a016c051074201ac03080771a3a00b469e407780ee0184035800300f251ac6b34079874200b6144802c80ef01ac0288d81051201b6027830a80c302e4035805105c601b403b8d450006013c0308d5680ef06bc028806b00da0a4417183a1074a01dc6a7834516bd01de05c83a5073e013c27c838080db0b8c05c81af07420e8c1d2839f1a72347468c8003009e0d1427c8d1b05fe2d6c4f98b83170e0a5c10c80f3162d01ae13480510bc201ac05c828c80d7000c028806b196e347468d806d1a3230f418082e51a5e48346a0406d9a3a06bc1d083a3068a0bfc5c2406b835e0a441d2830b0d0a2d845864051847206bc179805100060a14027828704fa01ac31182df00e601dc17a806d0af24c7203bc04f000632440308c9280e7000c67e806119fd01b66698d671bb62de46a9406b874a0e7c1c04061835e0e8c1d2839f04a20bfc58c8b0713b1014617982df04720bd400180e6809f1a14943404b835e345c6a9403181aa0e42016c39f06ca1a2c05040258b221b3200dc96d0c2a1abc9c2400f8ee64daa006ca4b088d002e02c805b1381000e027808d004a002c1e9800f0036000c38a854922d5000e012800b001a006c007806100da008400181010466023417683d32a460354016804b04fe00c477b9155078601c483680d1012a1e843d387890f760144094404f87a60094005800d00da02348ae83f72db2453a025c20b203d00c601283d30472003417482d90bba022c2f88afb1b12164437f949a805b06a4111827f0152407c0408182804b003400d806100da0084001857b093e548c06a80250e9a015c02d89de804b0034030800300da0084007801b2a46035424f810105d2009440187bd113604b41b6805700b649844ee4025801e006c0308003093e15ec080951906d60fb2005c00d033a006c0078003004a171c00580b4804b0184001806d003615dc0078713001a008404682e905de0f4c012849f0e9a015c02d86e50b7a03544f0821d13cd0096030800300da006c2bb800f0e26008403c800d0b3e1964080831b004a5b6401681b3241a109424483990692012c017803102ba04a43db87b90f7a1e2c07d881b1166233ca8a83730bd219f43b8855b0b821a7c9c785450a8e0f6a025d14b228a20748a4403180c2006c001800d0dca0ba401880fb2a2a0bf49308340806301b401783c100c2006c0078713000600343728021020208cc16c881906e60e9c1a082fd292e200c3ca806b2606466a016c00d05da0bbc0308003001e006c03685770e2609fcb6c8239004201e4080831b1de6327464c8eeb009600bc0d4899109162b2c0168eed0b8a013c094816302be00c445885e880630f0432c8101046603ec3c48031113e1e8ca8a80770fae161cab9404f8aee2b8c3dc404b801a09fc007801b0aee000c030806d011a0ba416c82ef05da012c2458096809715dc2a4809704721c4c24b804f0096150457888af024a028419c8a80809f087c4de91590c42034a025c4210a9a152c2988111117e4b1c37a86f90b22020c13d8b6b014100b600686e505d20b641768099201e08c4a4381db23360d02012c061000601b4010800f003601e480d800d2db2404c2a483f7202d0036001801b0cb2003c030806d0042009401685770e260f4c03c804b07fe00340278683119209fc433901b00e61f1c2df886d246e0204a8384f314064062039c6291fe9003638985770cb20d142e3951900161ffc45888c90fde17a433e86ad0b4200344a3404f80c2013c09281a900e60f4c036801b001e00b4389804b07fe08e4012808d05d20bbc7fa862904c2026c054807d00f6521c524872b1499026e06a805f1491013e039806100360f4c0368003001e00b4389804b07fe008403c808d05d20bbc04d901b009e3fd43148261155a1cac558404f80e60f4c036802d00960ffc01280a71fea18a4130804f01ae152480b409b8e26082a039c27f0049012e039804a80f31c4c2bb849d036e2642039c00f003600b43898577004a023c001808d00c20ba418d809a80970f4c007801b005a00940018061009641aca8c87ff1166206c3f787130aee09fc1b7901d0b8e17a4158826c80970f4c012800f00060d1413f901c805b0f4c012801b00da000c3f0808d00c20bbc54c804b093e00b403580732a32200c07d87bd1192226c1ff941b03520ff46e986b9015202ec8ce4073804a000c007806d011a0d1413f83ff205100b600d8061001e01b40108003020202341f98073005a01e407d95152a320bf41a2827f204a46fc7d94079893e00843db8051025901ce1df810104661e243c887b7119220040ba404b811a0bbc54c80250006) (ReplayFast.packedGroup 6 0x29c01680d3002a1a1404d80bd01aa57d402f80c50456138c1e98d750db613a4b3695a50cbe2cca069c02d002a1a1404d80bd01aa57d402f80c50456138c1e98d750db613a4b368bcb2b4a197a068cbd5181e0adc5a3404181a2010401680d1002a031404d9309189209dc2c8902281a3034c06280150136034405540d3818a005404d80d101a618742dc40d381a21f8c1c440d1805a18549c140c5968a005497880d0802b00545a280c501a3284c15a935717a5031600a8b450136035460682b703ca2f4a00ac02d002a031406880d7012a017c033809b017a0354115887b09d2440cb7395a507aa028c06995e9053a039c53e82b703ca299a073c0d501360a3c02d91b7077a27b462e84f30a82039c5768af115ce16b428e8ea081cf035404d812503ca11da06bc05f00ce24ac04d40d3813609fc98440d1818a13a4016805f00ce026c11580bd2bea2a9c5218b3d2b4a0f5409291b709c647f2062c0d3018a034404d86150262113c26489df09d25b241ea8b3b01662cb410c809b09de138c0338a4323fa2cfc02b816d07520e3400c40d3818a2d1c068809b09922cb44ef82190ad617d491f86e90bc22a9c1b684e9167a3b648f5831b2316138c27791fd228e3632062c0d1013615ac2fa86a5018a285427789c1099227fc06980d706da032c4e740d793fe085c46d88270f8a25fc2718a0c81a7025404d831b063a384c3d289f4818b13bc04d856b018a032e1c682890502268497b40c580ce026c2b584c9056a17d4352877d0c2a04c456b869b1c260a2417c82870a92287200ac015018a1ddc1a940c5802a031406580d1899202aa065c05f00ce026c98480a7050258da00ac09b0c2a0054062cc0d168a0adc15c8bd310ee284a00ac09b0c32187400a86b30eba4d72053c5492485026e04d80a700064fda053c0a7018a28449168b42818b029c06289eb05722c32062c0a705660ab44ef40bb89ba2cfa053c0a70136000c2d840a78706026a04ec2150ddd026e9398aba813300b4a8e8431012e2f047e684d50a9e250204bc4311369022e01684cf1201021e0458087012e019c02f825b1f95025e0458067010e4f1402f8463010e0254045806700be5a7c31a875711da12cc839408787a6022c033817f010e026c16f80a6811b00b402f818525f9021e043808b00ce017cb4f8096810f00b40458067011a502404d808700be02740c2817f014e096c97e82c905a2026427584ef1d1d02e6016805f030a05dc97e819925650276016808b00ce017cb4f809b010e02741448c6f04b6118c4aa8a4b044e083404f81a7111e44fa04fc5492d450276016808b00ce017cb4f808d2812027c04d8087012a31bc12d846312aa292c11380a102ae027414680d921fe1b6411f84eb16fa2f846158937143d0276a1e8d6a8137022c033809b013a02d627784eb0d2d02760458067011a0b945298b6905f2021c34a86910116019c02f825b1d1e0274272945c813b02547de409b8116019c04682e514a62da417c8087012a1984344868f1f7a3a3a043c08b00ce017c04382892d3e0234a069327012a4b74582808b00ce3a1caaa40878116019c743808d012a021c529809b030e029c17a809d146e02d496e8fa3079a1a244cd40b582de12d40f1838715850276033805f0139029e04a808b00ce017c077809dad3e2c1204dc08b00ce02340bf8095013a026c3308fbc813b0254077933c813700b4245808b00ce017cb4f825b00ca00d404d80991f4d026e16289b30bf2266c4a186a70d2d026624580951dd22b7c838408785c600b40458065006a019c0468fa7013250348f4808727810266016808b00ca00d40338fa7030a017c12d969f18de0b94743808d012a0a042fa8ed7050e31441ac80970c7a19145f186b106c221cc56481170a92555428b4097a0e60256045806700be019401a8ca1026502363f0808b811a025412f808a812b02540468e1704a2022a04ac08d04ba022a046c08d0116098c12b8fbe811b384471d82590117000c560408380060bea03cc61327c6496a03bc79f011637f403b80832df5001e8ed87dd000d01de798808b1bfa01dc7b683f100f101de0458dfd0fc23c3c7988f5704a208bc0458dfd00ee3dbc2bc83bf146e3d9c2c4808d051e26eca4e87df012a15bc32a88a10b8e171478e8d591ed102562c58634811b00b40458dfd1942019c7878f311eae09440418381012a191c04680651836540c2d98035035a459c7d3832106b22c6417f8f44812b022c6fe8a371ece0fbc7b5408d805a022c6fe80670c7e01942dd8c1b006a3e9c52b837481170f3c02483f307fe0ff47b38f6d1ed6163cb6c808b019e16e2045c02d2db2163c3f18595262a274c95e91bf2a82191c26a92f702d2194a041c3d31eca020c7b686850119020e3428dfd07a63d9406a83f328e63d9a03bc077010615247b54083810612cc03bc3d300ee020c7b5407780ee3d943218f6d0f6201dc3218f6d1eca022c046c3ff1bf9022e22f8f3081073d9479883fd07de37f403cc45f1ecd01de03c8f6b277a01dc215969528aa1dfc2da863080f33cc403c92610d0a02aa03ccdfd1eca498403b887b07fe0fcc7b68f670b1e07c4271943680ef02ac79840738b5e063a036ca7d09d62fea035c21525fe4f52030c37f0545014613980c4809f2cfc2728a4280972bf4a76402d87a6))))) (q (q (q (ReplayFast.packedGroup 6 0xac674082b11e76123c28c42b19d02124424e908a805b00b433f42af805a0eca0b4c02d02d10ab60168faa855700b41b342a9805a0df2151c02d0b3105f6016817c854300b42d3429d805a1a1a13cc02d04f10a5e01690e8852b00b426d40e3805a038a149c02d2b4900f6016803c82ab00b40aa4291805a134a145c02d06ad09ee016905884e300b48da426f805a458a136c02d157d09ae016892284c700b4620425f805a27c212cc02d0a01095e016915084ab00b42224253805a49f2128c02d268109360168b90847300b487f4233805a296a118c02d262108be01692a8844700b4282421d805a4a22109c02d0bad0836016966c83a700b40e9420b805a4372103c02d254107e601686b083e300b445541db805a3f320e8c02d0e49071601690f6837f00b47d341b1805a0fa20d7c02d247906b60168fdc835700b48d6419d805a370a0c7c02d2299060e0168a8682f700b43514175805a1a620b5c02d0fa9058e01685cc82bf00b48644153805a456a0a8c02d290d051e0169640828700b4b0c4133805a577a098c02d0cc904b601696be825300b4b5e4117805a5baa08ac02d25f9044e0169502822300b4333410b805a044a084c02d0ecd0416016820c820300b48ea40ff871a2712079c6db095236ca078c02d0eee1bdca8140ef805a07049a781cd150d039e5f9869681af00b4ae0866481a708549aa40cbacc2291caaa40c1802a0302062c9570529030606086850146000c06a80c50d5625f44cf80450fc65962062c00327e2017c6c640c18006017c9f89660817700b432940ab805a0422053c2110426299c02f89fe81371a342b74095805a086c7c9404188ae114450440158006010400a86b901360eec055805f017a019cb3095f51d9a16f404a90e3014209cc87e83d302b502560208003077602ac04d822b00be019c05e828501e1010600a86b901360104b6492bd2789010604d86150c6a026c00a86b90f061854020864b07a6014600181d480830f4c06a809b26ae005435c80512aaa01043c18615014e02ec04a91bf0d36056a053c09b0c2a18d2028c041002a1ae405385f5235e014403380c1257a291a060c09b0c2a03542fa80670f0602541219321177d01461e9809b26ae029c02080510686005435c80bb012a032cb7380a1050e006205dcbf3257a0a044b540a787a6026c30a86350136185400a86b90f06192cb7292bd235e075416c922e813b089c3f240518082035404d93570f061854053827326620a8410281ff0412027404d861501aa4d5c053805105860ddc2b340a782a62e9a028c09b26ae005435c955501aa185449e8273054208d40a385af00a20ad48f88b8880a316bc8f889f48083035404d93570c2a005435c89df167601045938273054208d4053955516361a7c1bb8051058605441828a43101613944409594814f026c30a9331041207fc102827305421e0c04ec243013a1d6c879409d84862a4c187836280832cec04d9357165a185400a86b900822d0404e80a72dca03045a38369017503063c186f7153d02ee05380d513be026c9ab8b2d043200545a386ed0d722fccb7285bb257a46bc9d7896b245e082413482c3062e0d3c18d880f2c45029e06a809b0f06185497485f5235e2a7c37f93af0486082434d8316813b03544ef84530166026c9ab8b2d0432253c3c180150d72555458d809d25d217842fc8b470dda0da433b810501762cf204ec343165a08642cf961506d20284027c157168d010606a89df167602cc2a39357165a08641cb80150326010458d839b013a013a020c1930de213cc1a180d513be2cec059854701364d5c59682190f06185400a86b927b6010497485f90bea2d1c8d78a9f06d21c14335922f0d36557c12693ab0282290cb3087c127a9010604d84f31676005435c96dd23f603544ef845301664d5c59682191486598402b816d167e05649f786792335005604d80150b3e031405380d3015618543be85b30082277c59683970432030435596f701de203437f8b3b164e2d042a380b308a6064c2778a4300ae138c59f814502f61012060c0d701a60104596876d014e277c10c8015018a02ac2d9809b0c2a2b84134827704e648fc59386ff06d22d04995880f10460eac2778d8c8083035c00a80c5014e034c05585b30136185402080c113fe1db40738ae113ea09a413b8273063a48fc4fc86ff06d2283c995880f10460eac10b89c109d6139c14540e7802a031437280a70182034c05580c5002a026c30a86ab101a27e42d9877d2dee1bfc507819313fe035c1b493db01de4a443b680ff09d200b45048a0d07b2283c3be809b0c2a282c93e851d08ce460438f85490bc22892060c0d7002a031405380d3015616cc3be809b0c2a167c15a805901821aacb7b93db101a1bfc5d38bcf01ce03bc5e4929101661b940798bcd01ff137c5aa40f3880a2124442882f132a05145e584ed14cd03be01685b30efa1854b7b86ff0d564b9c8af86e502d1039e04d877d0c2a5bdc37f844f08a628945e483c9076a49ea060c0d3056a026c060844f08a6207c5e440c181a60ad404d80a70156185400a80c50b662b8413b923f0dfe2f3c0608c2f133a19a402c84ef00ce36343728e551cb2395c2a484f51cb5035e06980a700822f5450a82b5168d034e26480c4814f031400a80a70dca5b12053c6850136) (ReplayFast.packedGroup 6 0x4a4c41f846b0a9253046e34251802a34c2123c5470a8a55920edc2470a92076a123c48b028e1264247849d048e36448e58ccc848f086c0a38711048e0f4c0ca85451b0e331426794af0d92301a123c7110a8e150c1ea8cc504a214a4448878b107a091c2078d8a848f043c123818718cd09460dc93b4848f00bc2a3854507f20f6c6cb858919ca1f8c31f864704a9086e0ca821b07a63672038c0710a8e150cb8481c88437051c2bd8195043636bc1288dcb032e36ec0cc8499048d09460ca8251028d086e0a381950436372c128c49308d620fc41b892f048d093e08985ba843706541f98c7b0436091e2a48dce843706540a38543125e126441b88950a4a06a40da810d19a9080e00a8d2283e3365c0eec3f918cd076e00a8d348397005448f41c98a865c320e3c90f121624742bd849f033106866dc84131a21067e2a1892f093256020ccc40d10a2543a0cac0150329065e2678096832b0a240a38281050e323c48f8cfb1a3e0f4c6918197093206520cbc57b00de247c0bc81958a9234d20bcc1b90941022624c849f199d021689d8431010a022415a4167819e51ca0a8c40b239a1cb20a5c0850541051e00a8d42822f5b945f9869720c20a72088c05701a64d4c0b340ff80be03a603389a6813f0d54348853f08f9025632186850ba22d74231843508661de4150829715921bdc0894047830e075201cc4eb07aa044404a805f043613ac272854f01fe051c2a480e9027213bc0ab8047013e02941998ad50072463c64a838d2456107c89888450342297201cc1570272044402f821b09d613942a780ff028e025422d8047013e0ccc6908ad5014a152427781a90b7a023412d806505c25a6c0e3803914ba30e491b8c951e7e425411f908714aa41aa04fc09f0221011e08885492d4656fc088809508b6017c10d84eb09ca153c07f81470a9203a409c84ef022e2114023818907023cdc22a8e8e808f0e3409c80a501d2025427784e50222153c07f8117108a25542a4821b03be44c44d4844d008e186c1244117a46e158c91b919304a1025602f81790222118c08b8615043613ac27784e5027203a42a780ff23ea052c9ed814d0129052e23183d50c2a4d5c0a3814b257a4ba20a5c46302ae190c0f8918f02de1a6c00a96df2085045e09c81110a922c0c27583d5022e065c0ca805f003a052c01c81890222118c0a88e8518a1054627583d5022e017c0a581890222118c9b981c70332152407f813904362acc27583d500be086c27281110a9e03fc0a38549027213bc0ab81512aaa0054685415182de2ecc4fb414b89d60f5408b8197032a00740888199040605e407f81390a9e03a40ab8047013a09b208bc1790222152407f81390436017c231854f02ae06fc0a88e7b020a033c0a58379022d05e609c81110a920e348984147828e094c21d84630c2a072207fc13901fd04460bc811110f1060e1ea8e708223086c2758183066e1e0c32881390c22067c1ea800302210726b2195870905060e0cf8e870f0653f49b080e9027213bc0ab821b00be12ccb728bf31c66183c9118183257a0a0c4b5419f9d0e03a409c84ef09d6086c02f8177031205e41ea878329fa4d840ab82dd2dca2fcc0c1864f08d20054aaa819e830709e4439870482f313ac1ea80e9029300548394111a576033a074c21b09ca03a408881570a66152c0948149018613ac0c1822304b204e400e82cf206d052610d84e501d204442a581570a66060c1118139066a4762074c11109ca14cc0ab854b09de0664111803b01d223bc13d40e98272080c10d81110a9613940ab85330332088c01d818b0966152498a812901d20b4c0e481cb040a309c1234129858a0f94094819924d10446272821b02f204441028439058904462728179012e153c09c84eb02ae086c088810503b6060c0a48437043a144c1bc8222822305e42a784e502ae06640cd811107ca49a409441118272080c10d81790a9e13940ab81990336088c01d818b063613ac1ea814709de116c0888c950cbe536c036411182f2153c27281570332066c11183e1086e116c09c8203043600ec0c5831b09d60f540a384ef0ade07c4088865f03ba078c1c2806c83bb04e40e9808282f307741e9817883bb04e4272821b049e00ec66f94ab0ac613ec21e4179a6c24ef409c84e509d6086c18d817903c607748e18205028e01b4175865e82f305e410d85530eae04e427784eb02ae0a440c1803f038e0b5422491b90ad2325416342d589d60a4401f84e50436060c0e38179027213bc0ab83e50aca4bbc163c2d501050a4627283e707d6158c27d84ef09d6055c27283eb25de15941f381790636086c2a9875326c24ef409c8105087e4c6c240865f00db13bc275805f02ba0b1c2db806c849f086c2a9875302721394275818b1d062c840a5954922fa53cc2b185651f6a0a4428a9236822f045c934824e85bb072408a42d1871a4ada163cbcb17fa2fec4cc8a0a858b060c1f342c1871a020a15fc1f301a501ce10c8072856f0eec3f08e3a83cb07945b84229856e1b1a0f2c1e5167a017c03380d5248621ec227801517f629dc4628bea835f180c228932e82d7176c0b541ab835606ba0f2c1e5057e08a45e541e5858207945b842c18d7203545ee85a900be29ac598805b01aa16f454786850006397215fcbdf03ca2dea15ac55103b5)) (q (ReplayFast.packedGroup 6 0x16f2088c107004206642ba80891b9a0724668408b839615440e38089020e00742458147199e1234666811119a20ffc62783f10116331a088c1c7039600740a196a909ca04420a3c48b038e072c083801d0a86126c24a8dc7028e373414a814302ae5aa4272964b15d5051e0e58551038e041c00e83ff18e60fc46d4808b899e52ac21c808a828719842a782950db655d437b9299028613449e1413f811200840d981b9199d04ce1f88dd4822300540a785470a8607ac0fa81f717de29ec22e8111141d044e1f8810680e301c466a410d8a8636dc664970f1b6901c66e780711b75041e00e941d040503ee32180fa81fb1244b8540fb8ba22d7463287210e52044c68193bb126210cc0d6408985f20072024c65b020e11ca010c01d00420be464240218042122c00e80491062219cb8584a919490126010848b0092327401488d3195a0084245801d09523294b8588710f7e040c0448ca700923274014828728ae325a076c5d105523022044c021096a0072024c02109720072010c90f003a0084653804919520a5436d8707055232b404480cd8a86126c01485792b6501260248c9f01720fc464e40b9a83a0072044d41d193901260108ca70a8a0f5464e849b19d620c4433970b194a133c5fb40218a92243a00ec3d301f6051c0e38021003a012464e8d93093a03646624049803a00840e380fb028e126404480d9194d00760e38049003a008c0a380cd07e6219c05c846b032a051c0768251002a34fa076c1cb032a373c6e3819f032e36da066c049003a008c0a3857b10620f4205cc195028e36a41288dae809300840e380fb032a051c2a18c9d1b3a364c38897071b16020402488910171012607d8c9d028e06546ce81c71b265c1c6c580810e2200842a180490173149c0d480a8809303ec64e8021112e233c06c814710ce11ac6c8878b039606546ce81c71b265c1c6c5801d198a01240cb8d868093151c2a2802f027d007601081c7039603ec0ca81470a86007464e8d9d1b26319c38880492e0e362c0408ab50f32361c0d4852711221e2c04cc2472df63392024c01d18ce071c6c980fb193a00840a3849d091e331404c8d90803b00840e381470092007424c8493011231cc6e38099a89e0434029c037006a142200ec0490042071c00e8c7300a603646674053832a071c6e780210396051c2a1811d0052067c6db80810f322ad40d48da907e2373402e8cef048e211c42187bf107e226c5018d4d1b8e09fc142800300ce02e41868c1b098500760248195028e014c014825118f606540a3802904a2008400e8dd500ba33d404c8daf048e1e2c41892088133008401d84d909ca018a00ec147005209440ca83f11b5e00ec031815d02ee0614099801d01fa332a029c0210092036400a8cb88093051c01081c701f606546568ca7189a1264291929304f62244014878b2df6322412385ca8043008402480fb0d0a3132024c2910395008601081c7039603ec0ca804900a632746ce8d93198a039404c80ed019a3642076c1470e2215dc23588670859033602f80cc8133071c0108053039603ec64e8cc501ca03b4024805f091657d414940538092017c0e580fb028e014c04c8499092602246538dc701ca033204cc0230396051c13d819f01da03941288db701320fcc6d442518af60962029c19519aa06540e580fb195a0394024805f00a6372c066d5f52bf9014e0a381951b9e1264011857b08d620fc41b83d0804303340e38195028e150c08e82510042014c0b282610af602241f983f5052e34fc12e8ccb001220ca130c251028e03540e381951b3a364c24e8d23053a09846cb429d84a2014c06680d50fc63394a38879d0f16091ca398d8680a7094406a81c7032a051c14e8d9d1b26356c24e8d2304c2014c6cb42618a8a18a41308b4d09ba2d4a14ec021028e0474044857b032a150c1e8883110ce0fcc50182971ad23a741ff8dd4852f051c2bd83d1106e22540e5819f2526371c6db81971b51094608e81c70396051c1288089005209ec148c0eb002a316213dc1470af603ec0ca8cad194e0966367929284a3072c07d8c9d01d6319a125c78d048d075e0eb84b702fa02aa10dc0230052313a0edc0eb054600e43cc41c78a92072a0cfd4c3081503ee0ed8147032a243410d890901f6245c388819f123a071c1488920838f1274388852d112a22d444b88cf129628f207dc1db028e0654486821b1212129412580fb07aa247207dc21b121212942bb808f0a8615141e79209093e071c418883709fa310c3c580fb1176308c48984cf09ca5454a0d890704f62a32125c1db028e0654486821b121212942bb808f0a8e150c490810f05e6238c38991cf121613f46218fc11226133c12589110be230ec9f1861308422dfc48f863918660acc513421b8436247429184b3122d086e0138dd883b7051c10d8259004e376412881470436076c12c80270aee0f4441b8895252620c43c58297032e15246d483f3048e31cc02e8cee852f009c2bb83d1106e225494981990a9236da148c4af07a909661e9825884f70c9c0f581f50e8e091c47e93f307f24f4212cc1470436076c12c8d9108d621ac449929304db15246c9425984b2362c0ed821b032a051c2a285491b261c449498895116a51a468285dd0d922ffc23a8c0684b3076c0a3821b0406151c2078857112a) (ReplayFast.packedGroup 6 0x75c3be80d5005e033401991cb0512486c0be80a9015657f403f807d09be58dc28993150446033c1bb82db068d00be35380b90092486a009c4e9051203541ea802f002e004ca3b80532d321df400980b9021226a44df81570c96552437294230dfe033c08d828b1b7d00be01d83d50efa0354b4c80b9021200bc07385b325221b94a109549019e00f40b48dbe81cf1df401d96991c0d00ee1ea828901aa010c01f803b008a486c11c81d3019e1df436e873f09c6154422d89c502510336105823c81731d6c35480e280670804019942e81331b6ca0e80990fc213ac1ef40998fc2507406a86db14ae0f7c637825b01ce18442c680f1030a488401c8095834e0452046d2a7019d022e2bd8df081131c6c03b407b886e0f92000c00123bd01c600e8e8e80c70a6c0c7401d88aa43e4b43400988720412003c4a928b90006003800112e60072000c01d000e000448383d30db6361c0388daf05ea02246b88cc7011636a425a8116800f01ec00396290012007417a83d31ade247403185491b2606dc6ad8d2304fe0a246828d9d0b8e15c431487170bd2105ca214007800e0ffc003807b0012007417a80011b5a24646bf8d65011233440b285491b9a126c0db808b025637543db85a5050620f40d0408b8e2e0332003c0010012001c6d68919011631da003c0090002001c0468c6b1236314c40b808918e230c410d8c4f092a31b40cf828918f502360038095011a0174000800919ce245467a84c7013233a2003c00905120024046827f000d02663148150811b0004004891f1a4e022c62c40078002002400389111a0e345462a84c70c5205446844007800200240038daf18f62434045c0eb005f00bc02940078aea001c314892480f70bbc00e406381120f4c662405381d64dbc01c80a88093010c00981c1039a08ca019c05300c5000600e81cb000212a40198049020e0fcc03d80f318da102c07688530496314a03dc009003a03ac017807b01510126004808b051202e4024408b8396002407e80eb006602e40468d8b0132210442a808a811b072c00480fd01d600cc1f88db90816214c3c68247011900ce00081cb006603cc2f080fb01fb03f41f883f318ed03f605c81f081f7002400e84a90db60a5407d80d503a22a54473923681f7007425482950cc2002403d838f28ee239c24340f3839602e40798d9d18ce01c41fc8d9681e7072c1f883f318ee01c463d404982663672019c0090396000400e84a901d61e6403d80b90a8e151407980051a4603ec6728033009103ee912800881e700240e5801d000212a4075879900f60fc400a8d3a8003072c05c8001001200742a18d9107e20fcc6e48c7100e254140758dcb19da091c4218841112a21542058db50f32076c0d4807b1b8e122c292409585120022045c0090826012203dc157052900be03d807d0559001602e808680030f4c0028001005e3312000c08b000a2474004970b10e221a43df878d048e339407680011b2e03ac0ee4001848e33942a3854501da365c04a858102ba00041ed40edaa0a007204ac24719ca365c1fc8a7118cd022e002891d091600bc045849104d9012613f8d04805f001448e80092e3e0124434878d048e339401780ed18cd00be00e85470a8a00bc1fc83db1b2e15f452b408b87aa3312002c005091a1254245808b009221a43c6809481170fcc04a884110aa0fc400e80fb0012022c4908cd1199e01c40ed8cd508163322045c0090d0a0aaa002c00510621e2c433970b0129001600e85430a8a022cb85804908da00141f883f301e603ee62782e718b503ce0c3892119a201c44698cd4811721a43c6808b012b0fc41238009003a025407995050d0a32cc25e82aa81e70024668891919e203b60759462812b0fcc0448c4e811721a43c6824707e600741f8808b18ee5414629408b87e221a43c68247003a022c48a95051231022e01483f110d21e34123800901d6022c046d6fb19e1022e123805d00e2234c67a407182860072013c643286e0aa4a2a4009839615240044021863e1c62004c08b00e2072c0108107003a150c0468009004e06d42928891112a219c41b80fd24f233ac04a808501f636b204ac071039636bc0cb8dca804f0224083801d198e03cc62783ff12e63342004c021020e01c404481cb003a044c0048cd10db603b466a9279021a20c2004c021020e009c2a385430a8a06d42928891113222543c587bf106e543c2aa83db001204ba046c08b00e2072c0838021011a03cc6d483f11b9a04443c58095106249e46e740f38396153c038801d086200ecb4c94ab0f8606c409684dd10ca1bdc34b408d803a0bbc6398107011a0ffc6e6408d803a041c1e786db03a9022e083808b093612546e380f31b5202340898dcc811b041c045849b092a371c0798da9003a19840e5854f091601c436d829502ae0fcc17a82e518e60d6c50d868504aa378c04692ac82230074123950519dd022e0448107003a333c2468ccd01e6331c0898cd101162244086c78b048e541465940f380e2065c0e5408b803a02240838ccf0916072c1e78543052a1c1c294813f071e2582038c1c70112072c0108107003a150c0388db7199206d424d810d0a4a225441b8ceb24f236e46dd86db0c860aa40794071838e02240e58021020e009c00e840d10ae2254045819f00e204440a1c6db0c86))) (q (q (ReplayFast.packedGroup 6 0x138c53c4133803604be1e9812e8263006c18d84e307a6035400a806902e2033a046c7170759006e09884e907aa03540348a67002a04c42d986e5003629ec37f80bb0c2618fc046401b81aa002c0348a430b3e270410c801509c613a43728a7907aa29dc067823502662a043b686eb12f6006c018819103ce4d9a099c4e30dca033c98a85b314ae0334a9f8e328263299cb3080d51382086400a8a7f1946209c3f38a430b3e002c133412f81aa01a400a9654823703549bb83d480f300541c381e300f104667db8e32822f2f4422b89fe82274a34a0c4111a44e2392086c563048637ea085c015006503f630a86110c264ee4af440d7802a38b2060c0d7090d02f6ac3810a808301045f884531421022e0dc803080fb016c4e34047802a416a01ad1cb008d00ce01994c1006600d407e907f1c66205cb6c8166806700d4019807d210612e407e907f0db6014203ed07b0cae19c401980351c6a0f4c83280fd004641fc03e8f39096e19c424582f301164152019c0bd210641ec0868f3902224194249803301823b2c93c8837106a22ec459823b05e64152060c2ed208e030406c4033a1020a2405e810d1e7200d408880fd20fe0bb44d787071c66163c2dd86d10dbe058c2fd82810066081c64d408ba10641942bd907d1dfa1e4c0454111821a472c79c410d817a04341ea807c821b41fc1ea80fc817b00d471a810d20fe0ffc05e410d806a0f544b98e32806b0f4c0c38f39006a03f483f4037896e00da083c4cf2496567c5b683e505be10540d140fd8b3e03eeb2a8a3720e502f61ea906480fb419483d80351c6a420c2bd807d258638ca03ec6b90dca2ea48234035806a41ec032908320ca040c6ca8066806b00d4032c6db013216f201acc830fc2411c342811d20ca420c24f96fb00ca019c65080bd183600d40b78bf3252a06fc25284e105ae01f46a840f3891641c495883e281e31cbc39380f1049e15242fb87350e5e1c9c39887070966563c884817b2a92338466f951b136e131426a81f90846195487d8c15088614e4447815724c6153427295a7020a01d45c6968b1c4a03cc07d90f121ea43b42b98103184a11ba07dc3fb21c6441480388f481e72e3403a910b21d6441c16588ad172903c61aa96970e4e02ea076d2db099a3f6a075c1c3039e0412005c00b0726290a073c0bb049d02f62ff807f0173000c015407f89de005403385b90b1e0f4c719407d96da04644254075802a3cba039c6e5276d01162cd8045031d018e339803080370f4c18d801b07bd00967448a4d065a2ce200dc07f00ce0c6c1e980cf0b22055c039801b004a090403a827500c501d63be96f70d56164442c824522ee01d4af540258d5601f4012401b80e60c6c03383d3019e25b4166801a80ff019c18d83d3019e055c0fe807315124e6c03ec6ab0efa1644b7b91770dfe57ac145807580120e3414640738efa01cc18d806707a6033c2c88249270a30a413b838d046215ba039c06706360f4c06792bd00ce0c6c1e980cf0b221df4941813d026e25bc0398249270a5b6c2f68c290646095c10982770ade04c400a83e280e7019c18d83d3019e1aac09b8fd305c60092029c145042a015c05c40318062014c03c80d5139e01cc51a821500ea2ba4553805518960f5c35c958d0b5e2b94a62847f0ed213c429c8af080e701e40188aa700ea2ba434e80d5139e01f40398ad680fb3a1c03cc0310d722a9c77d8aed00a601d4574869d217a2384416807915ae01f44e7932d16d228d203ec0310d722a9c77d805f146a0054055407980a600544968ebb00f2273a029c03100fa014c56b407d80620cac5534075806201f456b877100fe2b1435a8159002a139451a8217065a0ebc41388230f8a1f9c40780bd01aa1e0c4e78057128a4f5422981ed15ca184c08486e9154e16bc1328235188a3d741618acf00ea0d4205ec4e500622bb42d4807d15ae28d4196807f158a1ad40ac86b9002a2a9c2de805b0d8e08d49268f5d00ce01d473540ab8b7a016c01d407d80fa01fe03f84e5146901fe018869f002a0c9c03f8aed0b5255743e490bd046a273c46e88c101562adc05e82a5278a17f4b1791a2815700c4193807f15da1a7c2d490bd11aa201c92391c1154d01fe018807f0ee21da456b822d15e101fe06a89cf002a5b449ab8ad680f3017c51a403195de01fc2778a3501aa273c02b8215002a13a42718ae9028a02ac05c8ae501ce1b941ea8031262a01e2073c01501aa273c2778a35042a015c2718ae9028a02e4b648ae4819b269405d40b988a61b82055c0d5139e0054227845b0dc22b9203fcaef15da2a9c03f8ad70ee613bc51a86fd104e1f14194821712fe138c574407f954e005419f8a3500fe273c9f880670b5a016c3728e3a80ff188c19f8aa7002a16b402c83bb2a4600ea03ed52b1589014e5b48a35065e2a9a024c1c5052500f602c86230d7216f42d582b90077019c71d403782fe00d401b825680671b94067402f87e63cd2009c0111fa9002606a800305124b7431f83d3097626fc9fb84e900121df405d86db0aa2152427784e3078e1bfc018806704a6004c90d94771302097a009c38d16c648ac8c7827f1fbe0c0c11f8b5115222f841949650801303543be8013239600cc017803b039a07040ce875d007a033c98a96e709ae002201ec2890efa1b94325403b8026) (ReplayFast.packedGroup 6 0x4b0c2e78207022646fc015414580060514aa0802a828b184c00191fd278a0f748df812f0c8a0ed209fc75509a20872092c05b0c7102ee05d93f8817f02fc96c4115801e049401840ffac6218ca072d419098102de34280152cf102ae0018114811b0054b28405b800603949ab845d0d0a113c02f80d50156003c6c69661244e1aac27183d302c219bc09f854909d2388c036808d01fe016c1948031190e0e72046c62f002a2d0c5968b3b161a2cfc5a38217016e0f640a28403072a20bc1ff8823011a452a0b0c00300be4d5cb3083d30efe11746c684e3001e0054072868501aa167c2a4805109d249dc036848513fa016c0b08b43165a2cec5868b3f0ee62caa088c5a90b5a2d12055c00301ca4d5c22e8685089e017c06a8015001e02ac6958b2c8157005410b80ab16862dcc5f8805b016e05b46018111248e208c65184e31819044600a8299046e08d4aa68b968157085c00a8ebb105620a443088c101562cec5869347127e2cfc2718ecc81570054055898916dd0396072822b0d0a2f1a072c003002a0444072859f1f164d5c22e868500be05a4b3b40e5a6ae1174342805f002a0394826816987a62af2072c0150222039411580d51aea0f4c2a484e300a213a4106816787c601b2062c7e3018904461e9935708ba1a1400a80d50b7a017c9fc81112cf1000635e86bf0d820002037c06f274a54220a1c05d019d03b60508076819b03b403a4065838a04d40d340518db65074032805081335bdc614409597b6033404a83d30132050a04ac0cd07a603540ab86430eee000c0678c6f04b601a40c2838f14024d6c04a414385de033a066d2bd0c7e033208cc405109e487208ace9b1355030602e93f8815716b456c406d967a01b402c805b0182282a036c06d167a00540558067001e13245e581151416035443d81e517f62fac30285ad08a222f208ac01509922f2c1948e2d022a2fec08c8beb00a6138c5fb411988b60f2a08ac329126e04543c08b71046a4f145f540ab89de01b659e801517fa02ac06a8a0b00da00cc02c845b17d602cc08c8e871796050c43f4119815600540368bfd01aa282c007894526ae2f2a036c0ab01aa282c036845317d501b603680ab089e005430986d507a6017408c40ab81562fec0b3805f0b6d059e055806726ae2fec2288beb10f614da055d69b17f62ff400a80ab001e4d5c4bc8bca8157017c0558167179502ae02f8a0b007200c4108801517fa2fec3b7969b167a050c43194b50c0a2fac5b893c5046a01644bd406d8f065a6c59e80150f0e01b4055800e80db2f2c0a1806c82cf132400a8a0b167a5a6c2de8059056d058e0b1805b00b2270a0b1c9e100ae29120a8d2bd23ba1df40dd896d2ded04be001864d00ba0f4c32680cf025e266c2cd8148825f04bc06781490d9646fa0a7c3d3259d051e5198a3b145d050e59e832b17f900de01b944e827f13a43bf826f0dcd02f62a5854d021213fc05e40c180be003a05ec0bd018104ce3828108822b0ca4114407b8b2601ea053c20f014d027e254809e8203109c8c240f9802a128a078d2e123b903a61ef85bc817f082c28740b584c6040204fc209055d01c6164831080bb019c5b4806709de027c05a80bf08be02d41e9844f00ce017c12d817f031201c4143828100ba0a7c1c086430bf2021c86c854909d600e417892ca817f019c0bf818900ea0f4c0388289050e0a04762903f20a241047f8806f0af6127c0bc8a6e813f02d42a4806700be096c140805d053e31bc05a8287051201c40c483d32d46027c3218c512aa9027e02e817f00be16f41c0808709d61b6404f40b5802a0f4c033805f030a0454b4f8c6f050e05fc0c4807105f601741408289006602d42fa8da706b209e483940b580ce05fc0c4805f00e201e405a921709de00e427585bd2d362be479f8ecf0366416a05ac4a5061901c60338071016a0194a0e84eb09de13949778cdf029102d63988729085623b40344071817e05d4033805d09d601c405a40bf80ce0174275807104dd027e1c38aaa80e31a44342932100d205fc12d83d30d1a1ccc33185f9044a1ca439888ed08c613949e2929b070201c2030cb932cfd006e22b8057287e07cc035400f8036003c00a8a7d1382115c019846326ae299c521800b0b5a24dc01d8a4f007b1f8c9e2400f8456003c05f845d01f1003e9ab8a67001e2a0400d8a7d14ea180c074803106da290c2d6801508a24c1407f8030801f003c338801b14fa290c04f8a7f2b9a299c0ab8031014e0ee2007c03d2bda146c1c795cd013e598400d8a7d14ce1dcc00a81570d9201840188a7b14c602840078da5104604744079231010500f635995cd14ce006c53e809f2cc200540ab8031001e20a44608a7f1486178401e80f11c022704227842a813f1a443ba838f013e280453d91750df2298c0c996370a36108400d8a7d2b9a299c3b9801502ae0f4c01880a1014e593460f808f10561f4c27184e9037a29dc129811d043d027e1c78a43003629f42d695cd14ce00542f081570d66027c01890610fc602ec05386e90df2298c0508bbb035e58cc1348a750c0a0a9c527413188ae266200dd357003603544e08a67043200540988a7f14865984651882b0f6624d453a845b025d04c606a813308b629d4227813114ce270405980151486002c49a930b0f5a1d1442d842f07b2)) (q (ReplayFast.packedGroup 6 0x26407440098be200240b6405b8f06067202ac0af01bd0026004800300d10026001805b00121df40b480550eba18540a8802a80b70f4c06792bd00ab00541e980cf27f209fc6df4033844e00ca020c06701ad00ce0a6818b00330604006c4e5044e00e409a84ef02e600642a4854b00aa003402d85d50ac615a4105819f0d6e00cc020810a8067158c2ea8c3b082a4c540a2400d80aa00642a4813b02fe0034b6481990305003602a80190a9213bc09a8015077600340208032801b00542728a4b001a112498a87610196177a00cc01900ab13bc01a401985e601942b1805501ba05cc27792d502fe139401c942d00324c549b6955480cb0bcc06e92d502fe00e40328019803237a4045814280cb50b404a805502e613bc09a92d502fe1394113803904664c541f582050022025c03280712aa9025ea038511012e028489c409580aa13bc09a92d5027605fc2728039090604fc0fd84850aca16ec179942d115e025498a80ca812b028400c405589de04d496a813b02fe139402a8483027e07ec24287430aca1bec2dd910902b6153c03d827080ab04ec96a806d05f207a201ec03d001e13bc053851b007a003c01c805501422e9c01880b3179a2f4c34e84eb0a9201b404a8531179e47cc2e4811d17120ccc04e84f700d20f543058148814f02cc5e6803d001e13bc5e98b2d0b5e02dc02c80390062029c00a84eb012a1de4476844f016a03cc22d8119179102d601e800f09de2f4c275806d012a1de4476844f016a237c59685af0072015405080b700b202cc5e6940f0ce202e61c795ed00ba03d205ac0b3179a1a7402a80b7165a016401e800f007200c405380150fa6220441087b3080e037c0f984cb091a12540d1409580da02cc5e68bd30d3a2cb42d78055174e00f4007803900622f543c287690c2e058202ac03d001e00e40188b2d01662f3402a8bcf012a2f542778bd30b5e1a743b484eb00da1e1497d91e50d85025602a8bcf016e2cb402c803d001e00e401880ab09d60dec5e9806d0b5e147c05a854906f61de405c80950342067a05cc117021502d637c80f126f216f402e8ea080ab00f400780b300aa13ac089405580aa2f4401e800f007200c40538b2d016e18bc4bb80e116cd015601e800f0f060694381822700aa02e411781ab1ba239ea02ac18900d100f605b8b2d042a02cc0a98bd30156069c5e8862f12ee2d9c8fe80b7002a02cc5e68053179208540d38bd1165a054c5e980ab0c5e25dc5b3861f019216b43bf815d00ce0154225803d09d215242a880b500da0f54362403d834e02dc00a80b3179a014c5e4821517a22cb40a98bd3015618bc4bb803d16cd069e05b801501662f3402981a682a702dc00a80b3179a014c5e48b2d0b5e4cb4a628bd10ed25b2404a8bd48167139400780b317a2045c2718bd32cc2054a0d6c4e900d902ce27180b7165a13945e980b3034f066c5e440b38b5e003cb308059002a02cc22980d30f5e1f9c13341a38062029c5d380a12599054e05b801501c903ce5e8876f09de2f4a072c5a90ede039446388e12dad03963da87cb01a607cc9ea40cd819a01b2055c38f005d01ce07991cb056100be0558691002a14f4017873f20c21dd436881090dee181c6ba94730a9200cc20c8bd7008100be83087750da2042437b853d1aea01cc37280150d221ae4383805d0346054c4b384e909c613bc1ea8f0101e6058cb2883191c6e03d4191855901ca233c17187bd051200bca4a8dde811339a46ee808882eb05d45cd40bf841602fa0b0c36b02c104fe3b0813e81e303c49c641a381e251ca0d0c0f1132d067e0788648833b03c4325419b81e21b5204fc1fd013d01ae15d806a833301a42e9419781e2179a0aac0f102a905ae0b58bec805f37dc0178f3280b7538420e81c4806f016c01b411780b6045a05ec05b0179065602d929680fb016c03e416380b6058a020c05b0081036602d80d881f3016c07c414b80b6052a0c9c05b0f31002e02d800a8323016c90d418f80b651da054c05b0151061e02d89de830b016c4f5417d80b6271a0bcc05b13cd05de02d8a2c825f016c51440c580b6118a05bc05b13fd028e02d8a0680bf285402dc00307a60054115868500b6017c27195b7273a09ac719405f81460314931805f11ca04bc96180b6825f0054342805b1c65045608a806c800b019c0c48069002a00145a1817f09d60f5427786852d3e04bc0a48549022224a4835908d093601b2002c005025f06242ff80690b790496a398e6481eb005471740d5871a08840cd853301aa077c09e93cc81ab0e340f081df24561d043b140c58d0a016c14280f4814704bc06a85bd024a04bc06a80a3018904be00a868500b6595208dd21702dd01a606a85f302ee0f4c06a811b17e6096c034817f09ca13ac028807525364444036411b823604ba0bbc11b07761e0c07880d500d213bcaaa817708d2193a08dcd4902fe13ac08d801500da1b642a4811b1a9213ac0bf84e500da00540bc945d003905e606a825a82eb03c4911416d81e20a320a3c14725c612b20b4c0f10c9d05863768daa828b01c412641138a620dec1af40f1800617d41e981130c761904073805d0eb6033c0ea80f10b22081c122828125ed044e08983d3018300540604143873a57841ff912e8227000c08996e707a6050a089c05d0c260514001864101ce) (q (ReplayFast.packedGroup 6 0xbe4008800313de44b41e980ba8023000c274877f0012011401d80112e2e010c01f822101de095c8ca939500f652bc09483e107aa012400a8166809305ac0aa805e80771dfc17c803a808b0bdc01d9717008600fc075403ba84244b4071402f86562c7a013c8eb2bf9004e009838d004d004e18d802f00260e3418d88e509e208844e2954d05a22d544e9804480270c6c09c813d026e2394278822101aa1ad4aa6815916aa004c2cd89a9046500d6091926e805f00140ec402d815a1e3a015c215057e221a014c6b9009d009e0038dc4802f013402a400980521524001838f002e1cfc17c800909ca0e3c931801726f200d40ab80268013001c0158019071e0022015c38f005e00ea013c11501d9005e3bc803500e60e3c2fb802b083e005c3798c390052019421a8a6907aa4d5c001802f02ae15440a5804900c600b42788ad502de197c01380890a0d00b6014807300560e3c0429357000600bc01a84e516aa2392015c029071e019403a898b00e600d4001802f0ef201f4390802d089a0174104802b00d613c40cb86f3021e19b4041406b80323a0a016c6f90e421d6c014838f00ca01d44b48035005e10e41ee806b0aa213c40168019010501ae014838f00ca01d44b483dd0b36000c0178035264e13c202ec07d0e421d6c014838f00ca01d44c58073000600bc01a8779020211340ff8209018e030c0358b55062a01742788f871d0501ae3bc806b02ae220a03ec38f00ea25a401a83d5005e1de4127817b018101d61c785f70ef2159404d8f0280e700a41c780650dee223c03984332bba262a039c779071e00bc44786f7049e00d41ea85f702122a7c09681f90d6e165c060406b805201ac8de806480d7001c1c7873f0ef21cf437a809b0006498c017815705f20b94031810d2aa9017e003828c809f16bc03c403b89e200d634a81570a7213ac3bc838f0e761be426e93570156003c05080f900ae02e2014c0050139009618d83bb09ca13ac2778ad5090a046a011c157011e56fc01d804f004a05dc0118be90ee6015c22b805306522d12012c04f2b7e023c01c8157005200d40518457004a0392029c21711fd00a60ab805f0052272c027402982ae00a2027c03902ae56fc01d8a9d004a00e40ab805302fa56fc539803b02622a7201dc77f2b7e023c01c815700ce01ac027807d01ae297c355807300a629cc0be87730b5a24dc10c80d5246600ec5288a8b00ea01dc973861f04e604ca039c1572b7e00e4033806b009e01f406b8a5f011e025c2748329006a2f842d680d5007601dc02884e30a921204039406b8072019c0478097089e56fc0ab831b013e02645268b3902f21dcc02b930b03e601aa04fc039011e019c00e84e3010e4c54b2c407d80b201f2047d5bf02ae023a04ec015012f595c1e980971c6501e608880988013002403c409980122d0a04bc00928e5025600487e2811f0024068408b801218ba040c009145501fe0048ecc80ef00246ba40758012181a038c0090b7901a6004812e80cb0024062405b80122dca029c009153500d60048be6805300246074023801230d200ec0092a45001e00e8285000e1a5413f815703220af400a800317420284029401d802a0f4c00e805305120034003848b04fe036401485190e263c642e38f3300ca008c0028df68053007401a805305120034003827f050a016c034906f0052122c4698835116620c48ed85791ffa01c483c946f0a7600c2038c53b032501962bc806480d300d4144801d00a601a4142827f000e016c03880a50102002400687131fea15dc02d851b011e418c9308bd50c5e00c4b268b9880d30a1413f8007006a0a2400e805300b600343898069241d01c629d80a880d316fc2e385c51fee0204297841e80b7003402d855f0b8e3fd47fe8ff900522d2202dc23f001a122c02d906f0af200a4032d21111a5016e002800d091615dc90790691c6206dc2f788b70f7a04ac0b282d92081014e144800d04fe0a1406c807720be3fcc2e38053008e0f4c829805b047e483a02dc0090c1600242a4812480a70a142cf8005029d00d606c82850106007600382ef050a0a2406c801524c21a4c275800d12e212d425c9661207e01d482590492082040c23c4007802a01b40298285006a03641e9801d00b6138cb548007138a063a02dc035050a0a244b881570cba1de4473818f02bd014e01a84bf00a2152407d4035806a0f5400a828501b2271403692170cf20b0201ac06d002a09fc142828901b200d439f84210e460f540c780a91fbe002490b86d91b6202f201ac3d501b20a1413f8015006a03dc90b808316da0cc405040359c9e528c2a082b0806700cc00180348067002403f400d801a001471e400d8066003484983ff20d900360048033001a51cc83a4033a396000c1e980091e82413c00289032126014484b96391c8e163c8368e3d02ca1f8c6658b791d8e040c81d8107211100ae004860a801b0fcc8364009800600141e9800908b60eec2a485510056035c00584eb001a01b4066818b013e3d62015c02b09de00ccaaa402b807a005400796610652138c59d818700a62cfa004c10b001200140158c170776016c0158783000a00cc0ba402b800a00aa004c19b0011016e005803d001e035c1948b3b08a6061a004c0030be200241e98005019e03f402d82f30b2230a444e878315aa) (ReplayFast.packedGroup 5 0x540068001001201c40088047000a001c17c800305ca38ec7678f3f209a002c0d9800f16d2141ca0e8c3f02e2294a008c00d0002002403c8111005201a402c8005000e000c07a8ddf01ae003c17c8df703660202007c0091a42004a006c2f50003000c00083d3002a00340418007000a00240388441259e0c94b3c9357036600240098025028d0036002836505be09f41c68383002a00f4004807127f2025cb3c8c9b23da003422780870a0e026403c91d6801313bc00184c9007a002400580410652003a006d0fd001900269ab800f013200f410b8017002a061c00c81a909d20074004930d013201b44a6894f08ae0042004c03d030e005404c8773001e115c00d800f007a0c7c00b800916362c74b0389571265007601180188037015c029401980122d1c04c818708ae008400f8031030e007400a8099007a003c10b930d105648ec049894f129a208c40787b300360a3c3b9800900ce002c00c80f500aa07bc5118377023e01bc9b2401f802e002400f4021807a003c10b8017002a007404c800900c2007e76c81ac803b00f400e836d006100760048b468037061c004800f001a006c5a38015007a0db45518365016202643028773032a115c0108429287e2a8418d818c803702640078015030e0034058803d042e4c3441587b30033115c0694017801e00f45a2832d042e026400a963b00ce2f642278096802320ac3d988270f8a0aec10c802b00360594090812701be036c02a802c801b4d5c5868015007a061400680390046016c00783290035003602d8b0d030a002401e8219002a115c2d6896316ee2594018936706da209c07f87e700222dc42748b0d030a016401e801500e200345ba40118b5a115c02c82190ee64d9c1b685e50bc614844158825260a48ec3e987b3119a1d2430080910126005c06f871d03de19d401a81bc801b021c11a802e80030054006807f00010036002801909de138c0084001800a000c17c8019012e472c826801d211a41ac06c8ecf089e425424c892f107620dc41a87ab117622cc00f800d000201b200fce3b01b23b3c00f82f30502053ca888ffa8003007400c908d1a6e122c25584bd210e42544f486570cf6254c2e185c1000100762a48037012d006601f801d00a2472c1dd8043003200cc01d84e309d2009c0b3403b800a4b0cb30808c8067002400e83bb000a00cc045803d0032003c2a78551012a0474219843501ce1d6c2ec80bf020a050402582e3007637ec183404380ca00ca01fc549006500ee35c84c909c613a40018051006615241ea807725460f8c0b18e3f1c6238b471b832305fa1a041718e2a8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33372 : (runProg 6 (evenMask 217) (s33372,get4 s33372 0) p33372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h82 h86 h88 h90 h100 h102 h108 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,Z7414,(R u1 Z3 1)⟩,⟨(R u79 Z745 79),Z4852,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1837 36),(R (R Z5802 u38 38) u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2811 63),Z6739,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,(R Z7550 u88 88),(R u65 Z227 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z5028 u38 38) u102 102),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2130,Z6027,Z2130,Z2130⟩,⟨(R Z2989 u26 26),Z6848,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z3976,Z7658,(R u1 Z414 1)⟩,⟨Z1344,Z5190,Z1344,Z1344⟩,⟨Z2328,Z6306,Z2328,Z2328⟩,⟨(R u127 Z3165 127),Z7026,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4468,Z7783,(R u108 Z607 108)⟩,⟨Z1536,Z5507,Z1536,Z1536⟩,⟨(R u49 Z2597 49),Z6526,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),Z7136,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7452,(R u1 Z37 1)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4889,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1923,Z5837,Z1923,Z1923⟩,⟨Z2855,Z6783,Z2855,Z2855⟩⟩,⟨⟨Z275,Z3767,Z7585,Z275⟩,⟨(R Z1177 u88 88),(R Z5060 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2157 u44 44),Z6075,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3036 63),Z6878,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z463,Z4072,Z7690,Z463⟩,⟨Z1401,(R Z5245 u84 84),Z1401,Z1401⟩,⟨Z2367,(R Z6362 u88 88),Z2367,Z2367⟩,⟨Z3208,Z7074,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4616 u38 38) u102 102),Z7837,(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5638,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,Z6567,Z2652,Z2652⟩,⟨Z3372,Z7157,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,(R Z7502 u88 88),(R u65 Z128 65)⟩,⟨Z960,(R Z4926 u84 84),Z960,Z960⟩,⟨Z2019,Z5907,Z2019,Z2019⟩,⟨Z2896,Z6807,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z340 79),Z3829,Z7609,(R u79 Z340 79)⟩,⟨(R Z1208 u22 22),Z5101,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2180,Z6127,Z2180,Z2180⟩,⟨Z3086,Z6922,Z3086,Z3086⟩⟩,⟨⟨Z512,Z4164,Z7730,Z512⟩,⟨(R Z1445 u84 84),(R (R (R Z5280 u38 38) u84 84) u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2399 u102 102),(R Z6398 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3229,(R Z7093 u88 88),Z3229,Z3229⟩⟩,⟨⟨Z702,(R (R Z4742 u38 38) u102 102),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5693,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2701 49),Z6643,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3432,(R Z7319 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3686,(R Z7522 u88 88),(R (R Z188 u66 66) u84 84)⟩,⟨Z989,Z4991,Z989,Z989⟩,⟨(R u112 Z2076 112),Z5986,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2946 113),Z6828,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z379,Z3864,Z7639,Z379⟩,⟨(R u90 Z1321 90),Z5146,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2272 108),Z6250,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3115,Z6980,Z3115,Z3115⟩⟩,⟨⟨Z573,Z4328,Z7755,Z573⟩,⟨Z1497,Z5447,Z1497,Z1497⟩,⟨(R u49 Z2524 49),Z6478,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z7115,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z721,(R Z4777 u84 84),Z721,Z721⟩,⟨Z1810,Z5737,Z1810,Z1810⟩,⟨Z2753,Z6718,Z2753,Z2753⟩,⟨Z3501,Z7359,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z7427,(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R (R Z4868 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R (R Z5809 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u63 Z2821 63),Z6744,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3737,(R Z7555 u88 88),(R u65 Z238 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5034,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2135,Z6039,Z2135,Z2135⟩,⟨(R u90 Z2995 90),Z6853,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4000,Z7670,(R u65 Z434 65)⟩,⟨Z1366,(R Z5210 u84 84),Z1366,Z1366⟩,⟨Z2338,Z6319,Z2338,Z2338⟩,⟨Z3182,Z7035,Z3182,Z3182⟩⟩,⟨⟨(R u108 Z611 108),Z4504,Z7791,(R u108 Z611 108)⟩,⟨(R u86 Z1541 86),(R (R Z5599 u38 38) u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2610 49),Z6538,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3317,Z7141,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,Z7486,(R u1 Z44 1)⟩,⟨(R u79 Z792 79),Z4901,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1989,Z5845,Z1989,Z1989⟩,⟨Z2872,Z6792,Z2872,Z2872⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z3774,Z7589,(R (R Z295 u66 66) u102 102)⟩,⟨Z1187,(R Z5065 u84 84),Z1187,Z1187⟩,⟨(R u108 Z2165 108),Z6091,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3050 127),Z6883,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4092,Z7695,(R Z480 u26 26)⟩,⟨Z1411,(R Z5255 u84 84),Z1411,Z1411⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6370 u88 88),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3214,Z7079,Z3214,Z3214⟩⟩,⟨⟨Z671,Z4640,Z7852,Z671⟩,⟨Z1617,Z5655,Z1617,Z1617⟩,⟨(R u36 Z2664 36),Z6587,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3378,Z7167,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3652,(R Z7506 u88 88),Z141⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4934 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2027 u111 111),Z5943,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2906,Z6815,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z346 79),Z3842,Z7622,(R u79 Z346 79)⟩,⟨(R u90 Z1262 90),Z5122,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2211 u44 44),Z6139,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3096 u44 44),(R Z6949 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4196 u84 84),Z7735,(R u79 Z539 79)⟩,⟨Z1454,(R Z5287 u84 84),Z1454,Z1454⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6411,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨(R u63 Z3238 63),Z7098,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z706,(R Z4751 u84 84),Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5717 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2712 49),Z6663,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3437,Z7332,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3699,(R Z7527 u88 88),(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨Z1023,Z5004,Z1023,Z1023⟩,⟨Z2095,Z5994,Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z6835,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z390,Z3874,Z7643,Z390⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z5159 u38 38) u102 102),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6263,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3124,Z6989,Z3124,Z3124⟩⟩,⟨⟨(R Z588 u44 44),Z4348,Z7763,(R Z588 u44 44)⟩,⟨Z1504,Z5457,Z1504,Z1504⟩,⟨(R u113 Z2534 113),Z6487,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z7120,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4802,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1814 u100 100),Z5752,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2775 u22 22),Z6722,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3512,Z7369,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7440,(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R (R Z4873 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),(R (R Z5816 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6765 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z249,Z3742,(R Z7563 u88 88),Z249⟩,⟨Z1130,Z5041,Z1130,Z1130⟩,⟨Z2143,Z6050,Z2143,Z2143⟩,⟨(R u90 Z3004 90),Z6861,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4020,Z7677,(R u65 Z446 65)⟩,⟨Z1388,(R Z5219 u84 84),Z1388,Z1388⟩,⟨(R Z2342 u111 111),Z6339,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3194,Z7058,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4520 u38 38) u102 102),Z7796,(R u15 Z622 15)⟩,⟨(R u90 Z1545 90),Z5607,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2624 113),Z6547,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3323,Z7145,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,(R Z7491 u88 88),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4909,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2004,Z5866,Z2004,Z2004⟩,⟨Z2881,(R Z6796 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R u15 Z308 15),Z3810,Z7594,(R u15 Z308 15)⟩,⟨Z1191,(R Z5072 u84 84),Z1191,Z1191⟩,⟨Z2172,Z6106,Z2172,Z2172⟩,⟨(R u127 Z3061 127),Z6889,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4116,Z7701,(R Z485 u26 26)⟩,⟨(R u90 Z1421 90),(R Z5261 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u112 Z2377 112),(R Z6379 u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3220,(R Z7084 u88 88),Z3220,Z3220⟩⟩,⟨⟨Z683,Z4668,Z683,Z683⟩,⟨Z1644,Z5662,Z1644,Z1644⟩,⟨Z2669,Z6599,Z2669,Z2669⟩,⟨Z3395,Z7172,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3661,(R Z7511 u88 88),(R u36 Z150 36)⟩,⟨Z975,Z4965,Z975,Z975⟩,⟨(R u36 Z2036 36),Z5966,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2910 u88 88),Z6819,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z365,Z3849,Z7630,Z365⟩,⟨(R u90 Z1268 90),Z5131,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2218 108),Z6159,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3105 108),Z6961,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4220 u38 38) u84 84) u102 102),Z7740,(R u79 Z550 79)⟩,⟨Z1470,(R Z5297 u84 84),Z1470,Z1470⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6439,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨(R u63 Z3247 63),Z7103,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z710,Z4761,Z710,Z710⟩,⟨(R Z1737 u38 38),(R (R Z5722 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2732 113),Z6697,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3454,Z7339,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3706,(R Z7532 u88 88),(R u1 Z201 1)⟩,⟨(R Z1048 u22 22),Z5010,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2108,Z6007,Z2108,Z2108⟩,⟨Z2965,Z6839,Z2965,Z2965⟩⟩,⟨⟨(R Z400 u88 88),Z3879,Z7649,(R Z400 u88 88)⟩,⟨(R u90 Z1330 90),(R (R Z5164 u38 38) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6283,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u63 Z3140 63),Z6995,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z593,Z4368,Z7767,Z593⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5474 u38 38) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2542 49),Z6499,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),Z7127,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4812,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1821 36),(R (R Z5793 u38 38) u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6728,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3522,(R Z7399 u88 88),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3598,Z7447,(R u65 Z30 65)⟩,⟨(R u15 Z766 15),Z4884,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),Z5823,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2847 127),Z6778,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3749,Z7577,(R (R Z270 u22 22) u38 38)⟩,⟨Z1154,Z5054,Z1154,Z1154⟩,⟨Z2153,Z6061,Z2153,Z2153⟩,⟨Z3018,Z6868,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),Z4044,Z7686,(R u65 Z452 65)⟩,⟨Z1393,(R Z5236 u84 84),Z1393,Z1393⟩,⟨(R Z2347 u111 111),(R Z6350 u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3198,(R Z7068 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4596 u38 38) u102 102),Z7820,(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5623 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6561,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3327,Z7152,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R Z7498 u88 88),(R u65 Z117 65)⟩,⟨Z934,Z4914,Z934,Z934⟩,⟨Z2010,Z5879,Z2010,Z2010⟩,⟨Z2885,(R Z6802 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u79 Z328 79),Z3817,Z7598,(R u79 Z328 79)⟩,⟨Z1201,Z5095,Z1201,Z1201⟩,⟨(R u108 Z2176 108),(R Z6115 u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3071,Z6897,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4153 u38 38) u102 102),Z7715,(R u90 Z497 90)⟩,⟨(R u90 Z1432 90),(R Z5267 u84 84),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u112 Z2386 112),(R Z6390 u88 88),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3225,(R Z7088 u88 88),Z3225,Z3225⟩⟩,⟨⟨Z691,Z4692,Z691,Z691⟩,⟨(R Z1656 u88 88),(R (R Z5677 u38 38) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z6619,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3415,(R Z7309 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3668,(R Z7518 u88 88),(R u36 Z160 36)⟩,⟨Z979,Z4984,Z979,Z979⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z5975 u88 88),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u49 Z2921 49),Z6823,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z375,Z3860,Z7634,Z375⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5140,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2229,Z6234,Z2229,Z2229⟩,⟨(R u108 Z3109 108),Z6973,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4236 u84 84),Z7748,(R u79 Z557 79)⟩,⟨Z1492,(R Z5311 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2511 49),Z6454,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z7108,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z717,(R Z4771 u84 84),Z717,Z717⟩,⟨(R u36 Z1770 36),Z5731,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2743 113),Z6707,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3463,Z7344,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3716,(R Z7545 u88 88),(R u1 Z213 1)⟩,⟨(R u86 Z1057 86),(R (R Z5023 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2116,Z6022,Z2116,Z2116⟩,⟨Z2979,Z6844,Z2979,Z2979⟩⟩,⟨⟨(R Z404 u88 88),Z3883,Z7653,(R Z404 u88 88)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5175,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2318,(R Z6294 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z7000,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4444,Z7775,(R u108 Z601 108)⟩,⟨(R u90 Z1532 90),Z5491,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2547 49),Z6518,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7131,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4840 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1828 36),(R (R Z5797 u38 38) u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u86 Z2794 86),Z6735,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3546,(R Z7407 u88 88),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,Z7422,(R u1 Z4 1)⟩,⟨(R u79 Z747 79),Z4853,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u36 Z1840 36) u44 44),(R (R Z5804 u38 38) u102 102),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u63 Z2814 63),Z6740,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3724,(R Z7551 u88 88),(R u65 Z232 65)⟩,⟨(R u86 Z1112 86),Z5029,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2131,Z6030,Z2131,Z2131⟩,⟨(R Z2990 u26 26),Z6849,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z3980,Z7659,(R u1 Z415 1)⟩,⟨Z1345,Z5191,Z1345,Z1345⟩,⟨Z2329,Z6310,Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z7031,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z608,(R (R Z4480 u38 38) u102 102),Z7784,Z608⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5587,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2598 49),Z6530,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7137,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7458,(R u1 Z39 1)⟩,⟨(R u79 Z789 79),Z4892,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,Z5838,Z1977,Z1977⟩,⟨Z2859,Z6784,Z2859,Z2859⟩⟩,⟨⟨(R u86 Z276 86),Z3769,Z7586,(R u86 Z276 86)⟩,⟨(R Z1179 u88 88),(R Z5061 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2159 u44 44),Z6078,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3037 63),Z6880,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z466,Z4076,Z7691,Z466⟩,⟨Z1402,(R Z5246 u84 84),Z1402,Z1402⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6363 u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3209,Z7075,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4620 u38 38) u102 102),Z7839,(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5644,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2655 36),Z6575,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3373,Z7159,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,(R Z7503 u88 88),(R u65 Z129 65)⟩,⟨Z961,(R (R (R Z4928 u38 38) u84 84) u102 102),Z961,Z961⟩,⟨Z2022,Z5911,Z2022,Z2022⟩,⟨Z2897,Z6808,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7611,(R u79 Z341 79)⟩,⟨Z1235,Z5116,Z1235,Z1235⟩,⟨Z2187,Z6130,Z2187,Z2187⟩,⟨(R Z3092 u44 44),Z6936,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4168,Z7731,(R u15 Z518 15)⟩,⟨Z1447,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6399 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),(R Z7094 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z703,Z4744,Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5699,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2705 49),Z6647,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3433,Z7322,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3689,(R Z7523 u88 88),(R (R Z189 u66 66) u100 100)⟩,⟨Z990,(R (R Z4993 u38 38) u102 102),Z990,Z990⟩,⟨(R (R Z2079 u100 100) u102 102),Z5987,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2947 113),Z6829,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z380,Z3866,Z7640,Z380⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5147,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6254,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u108 Z3116 108),Z6982,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z576,(R (R Z4333 u38 38) u102 102),Z7756,Z576⟩,⟨Z1499,Z5451,Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6482,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z7117,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z722,(R Z4781 u84 84),Z722,Z722⟩,⟨Z1811,Z5738,Z1811,Z1811⟩,⟨Z2755,Z6719,Z2755,Z2755⟩,⟨Z3505,Z7360,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,Z7431,(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R (R Z4869 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1892 u38 38),(R (R Z5810 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2823 63),Z6745,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3738,(R Z7556 u88 88),(R u65 Z239 65)⟩,⟨(R u86 Z1122 86),Z5035,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2136,Z6042,Z2136,Z2136⟩,⟨Z2997,Z6854,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z437 65),Z4004,Z7672,(R u65 Z437 65)⟩,⟨Z1369,(R Z5211 u84 84),Z1369,Z1369⟩,⟨Z2339,Z6323,Z2339,Z2339⟩,⟨Z3184,(R Z7054 u88 88),Z3184,Z3184⟩⟩,⟨⟨Z612,Z4508,Z7793,Z612⟩,⟨Z1542,Z5601,Z1542,Z1542⟩,⟨(R u113 Z2621 113),Z6539,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3318,Z7142,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z7487,Z88⟩,⟨(R u112 (R u79 Z793 79) 112),Z4902,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1990,Z5851,Z1990,Z1990⟩,⟨Z2875,(R Z6793 u88 88),Z2875,Z2875⟩⟩,⟨⟨Z300,Z3793,Z7590,Z300⟩,⟨Z1188,(R Z5066 u84 84),Z1188,Z1188⟩,⟨(R u108 Z2166 108),Z6094,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3051 127),Z6886,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4100,Z7696,(R Z482 u26 26)⟩,⟨Z1412,(R Z5257 u84 84),Z1412,Z1412⟩,⟨(R Z2373 u38 38),(R Z6374 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3215,Z7081,Z3215,Z3215⟩⟩,⟨⟨Z676,Z4644,Z676,Z676⟩,⟨Z1629,Z5656,Z1629,Z1629⟩,⟨Z2665,Z6590,Z2665,Z2665⟩,⟨Z3380,Z7169,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z146,Z3654,(R Z7508 u88 88),Z146⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4935 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2028 u111 111),Z5954,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2907 u88 88),Z6816,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z349,Z3845,Z7627,Z349⟩,⟨(R u90 Z1264 90),Z5125,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2212 u44 44),Z6143,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3097 u44 44),(R Z6952 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4204 u84 84),Z7737,(R u79 Z543 79)⟩,⟨Z1464,(R Z5290 u84 84),Z1464,Z1464⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6423,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u63 Z3239 63),Z7099,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z707,Z4756,Z707,Z707⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5718 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6667,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3439,Z7333,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z194,Z3701,(R Z7528 u88 88),Z194⟩,⟨(R Z1044 u22 22),Z5005,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2104,Z5995,Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z6836,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z392,Z3875,Z7645,Z392⟩,⟨(R u90 Z1327 90),(R (R Z5160 u38 38) u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6267,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R u63 Z3127 63),Z6992,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4352,Z7764,(R Z589 u44 44)⟩,⟨Z1510,Z5461,Z1510,Z1510⟩,⟨(R u113 Z2535 113),Z6490,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),Z7121,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4804 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1815 u100 100),(R (R Z5789 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6723,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3517,Z7385,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,Z7444,(R u65 Z25 65)⟩,⟨(R u15 Z761 15),(R (R Z4874 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1897,Z5817,Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6767,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z258,Z3745,(R Z7564 u88 88),Z258⟩,⟨Z1132,Z5042,Z1132,Z1132⟩,⟨Z2144,Z6054,Z2144,Z2144⟩,⟨(R u90 Z3007 90),Z6862,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4028,Z7682,(R u65 Z447 65)⟩,⟨Z1389,(R Z5220 u84 84),Z1389,Z1389⟩,⟨(R Z2343 u111 111),Z6342,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3195,Z7062,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),Z4544,Z7802,(R u15 Z634 15)⟩,⟨(R u86 Z1546 86),(R (R Z5618 u38 38) u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2632 113),Z6555,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,Z7146,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R Z7492 u88 88),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4910,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2006,Z5867,Z2006,Z2006⟩,⟨Z2882,(R Z6797 u88 88),Z2882,Z2882⟩⟩,⟨⟨(R u15 Z309 15),Z3813,Z7595,(R u15 Z309 15)⟩,⟨Z1192,Z5090,Z1192,Z1192⟩,⟨(R u108 Z2173 108),Z6107,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3062 127),Z6891,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z486,(R Z4124 u84 84),Z7702,Z486⟩,⟨(R u90 Z1423 90),(R Z5262 u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u112 Z2378 112),(R Z6386 u88 88),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3221,(R Z7085 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z688,Z4676,Z688,Z688⟩,⟨(R Z1653 u88 88),(R (R Z5673 u38 38) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2678,Z6603,Z2678,Z2678⟩,⟨Z3397,Z7305,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3663,(R Z7512 u88 88),(R u36 Z157 36)⟩,⟨Z976,Z4980,Z976,Z976⟩,⟨(R u36 Z2037 36),Z5967,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2911 u88 88),Z6820,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z366,Z3854,Z7631,Z366⟩,⟨(R u90 Z1271 90),Z5135,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2219 108),Z6162,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3106,Z6970,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z551 79),(R Z4224 u84 84),Z7745,(R u79 Z551 79)⟩,⟨Z1471,(R Z5300 u84 84),Z1471,Z1471⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6442,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R u127 Z3248 127),Z7104,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z711,Z4763,Z711,Z711⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R Z5723 u38 38) u102 102),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨(R u113 Z2733 113),Z6702,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3456,Z7340,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3707,(R Z7536 u88 88),(R u1 Z206 1)⟩,⟨(R u86 Z1051 86),Z5011,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2109,Z6015,Z2109,Z2109⟩,⟨Z2968,Z6840,Z2968,Z2968⟩⟩,⟨⟨Z401,Z3880,Z7650,Z401⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5165,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2295,Z6286,Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6997,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4428,Z7768,(R u108 Z595 108)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5478 u38 38) u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),Z6502,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),Z7128,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4826,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1822 36),(R (R Z5794 u38 38) u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2781,Z6729,Z2781,Z2781⟩,⟨Z3524,(R Z7400 u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3601,Z7449,(R u65 Z32 65)⟩,⟨(R u79 Z785 79),Z4886,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1919 u102 102),Z5826,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2849 127),(R Z6779 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3756,Z7578,(R (R Z271 u22 22) u38 38)⟩,⟨Z1167,Z5055,Z1167,Z1167⟩,⟨Z2154,Z6062,Z2154,Z2154⟩,⟨(R u63 Z3023 63),Z6870,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z455,Z4052,Z7687,Z455⟩,⟨Z1394,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1394,Z1394⟩,⟨Z2348,(R Z6354 u88 88),Z2348,Z2348⟩,⟨Z3199,Z7069,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4600 u38 38) u102 102),Z7822,(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5624 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6562,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3328,Z7154,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R Z7499 u88 88),(R u65 Z118 65)⟩,⟨Z935,Z4919,Z935,Z935⟩,⟨Z2013,Z5883,Z2013,Z2013⟩,⟨Z2886,(R Z6803 u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z331 79),Z3823,Z7602,(R u79 Z331 79)⟩,⟨Z1202,Z5097,Z1202,Z1202⟩,⟨(R u108 Z2177 108),Z6118,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3073,Z6898,Z3073,Z3073⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4155 u38 38) u102 102),Z7716,(R u90 Z501 90)⟩,⟨(R u90 Z1433 90),(R (R (R Z5277 u38 38) u84 84) u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 Z2387 112),(R Z6391 u88 88),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3226,(R Z7089 u88 88),Z3226,Z3226⟩⟩,⟨⟨Z693,Z4700,Z693,Z693⟩,⟨(R Z1657 u88 88),(R (R Z5678 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z6623,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨Z3417,(R Z7310 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3680,(R Z7519 u88 88),(R u36 Z161 36)⟩,⟨Z980,Z4986,Z980,Z980⟩,⟨(R u112 Z2064 112),Z5979,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2932 49),Z6825,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z376,Z3861,Z7635,Z376⟩,⟨(R u90 Z1317 90),Z5141,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2241 u111 111),(R Z6238 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u108 Z3111 108),Z6975,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z562,(R Z4244 u84 84),Z7751,Z562⟩,⟨Z1494,Z5431,Z1494,Z1494⟩,⟨(R u49 Z2514 49),Z6455,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z7111,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z718,(R Z4772 u84 84),Z718,Z718⟩,⟨Z1791,Z5733,Z1791,Z1791⟩,⟨(R u113 Z2744 113),Z6710,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3465,Z7350,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3718,(R Z7546 u88 88),(R u65 Z221 65)⟩,⟨(R Z1075 u81 81),(R (R Z5024 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2119,Z6023,Z2119,Z2119⟩,⟨Z2986,Z6845,Z2986,Z2986⟩⟩,⟨⟨(R Z405 u88 88),Z3885,Z7654,(R Z405 u88 88)⟩,⟨(R u90 Z1337 90),Z5177,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2319,(R Z6295 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z7003,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z602,Z4448,Z7776,Z602⟩,⟨(R u90 Z1533 90),Z5492,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2549 49),Z6519,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),Z7133,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4843,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1830 36),(R (R Z5799 u38 38) u102 102),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2800 u102 102) u114 114),Z6736,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3547,(R Z7408 u88 88),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,Z7424,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),Z4856,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z5805 u38 38) u102 102),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u63 Z2815 63),Z6741,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R Z7553 u88 88),(R u65 Z233 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5030,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2133,Z6031,Z2133,Z2133⟩,⟨(R Z2991 u26 26),Z6850,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z423 1),(R Z3984 u84 84),Z7664,(R u1 Z423 1)⟩,⟨Z1363,Z5192,Z1363,Z1363⟩,⟨Z2330,Z6311,Z2330,Z2330⟩,⟨Z3175,Z7033,Z3175,Z3175⟩⟩,⟨⟨(R u108 Z609 108),Z4484,Z7785,(R u108 Z609 108)⟩,⟨(R u90 Z1538 90),(R (R Z5589 u38 38) u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2607 49),Z6534,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3299 127),Z7138,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7459,(R u1 Z40 1)⟩,⟨(R u79 Z790 79),Z4893,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1978,Z5840,Z1978,Z1978⟩,⟨Z2870,Z6790,Z2870,Z2870⟩⟩,⟨⟨(R u86 Z281 86),Z3771,Z7587,(R u86 Z281 86)⟩,⟨(R Z1180 u88 88),(R Z5062 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2163 108),Z6079,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3045 127),Z6881,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z472,Z4080,Z7693,Z472⟩,⟨Z1403,(R Z5247 u84 84),Z1403,Z1403⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6366 u88 88),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3210,Z7076,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z660 79),Z4628,Z7841,(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5650,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2661 36),Z6577,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3375,Z7160,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R Z7504 u88 88),(R u65 Z130 65)⟩,⟨Z963,(R Z4930 u84 84),Z963,Z963⟩,⟨(R Z2024 u111 111),Z5915,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2899,Z6811,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z343 79),Z3831,Z7615,(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),(R (R Z5118 u38 38) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2189,Z6131,Z2189,Z2189⟩,⟨(R Z3094 u44 44),(R Z6947 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4172,Z7733,(R u15 Z519 15)⟩,⟨Z1452,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6406,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),Z7096,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z704,Z4745,Z704,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5706,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6649,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3434,Z7323,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3694,(R Z7524 u88 88),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨Z995,Z4997,Z995,Z995⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z6830,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z383,Z3868,Z7641,Z383⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z5157 u38 38) u102 102),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z6255,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u108 Z3117 108),Z6983,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z579,(R (R Z4335 u38 38) u102 102),Z7757,Z579⟩,⟨Z1500,Z5453,Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6483,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),Z7118,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z723,(R Z4782 u84 84),Z723,Z723⟩,⟨(R Z1812 u100 100),Z5750,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2764,Z6720,Z2764,Z2764⟩,⟨Z3506,Z7361,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3579,Z7434,(R u1 Z14 1)⟩,⟨(R (R u79 Z757 79) u111 111),(R (R Z4870 u38 38) u102 102),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1893 u38 38),(R (R Z5814 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),Z6746,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z244,Z3739,(R Z7561 u88 88),Z244⟩,⟨(R (R u86 Z1126 86) u88 88),Z5037,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2141,(R Z6046 u88 88),Z2141,Z2141⟩,⟨(R u90 Z2998 90),Z6855,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4008,Z7674,(R u65 Z440 65)⟩,⟨Z1376,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1376,Z1376⟩,⟨Z2340,Z6326,Z2340,Z2340⟩,⟨Z3188,Z7055,Z3188,Z3188⟩⟩,⟨⟨Z618,(R (R Z4517 u38 38) u102 102),Z7794,Z618⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5603,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2622 113),Z6543,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3320,Z7143,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R Z7489 u88 88),(R u1 Z91 1)⟩,⟨(R u112 (R u79 Z794 79) 112),Z4903,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1996,Z5855,Z1996,Z1996⟩,⟨Z2878,(R Z6794 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z302 15),Z3797,Z7591,(R u15 Z302 15)⟩,⟨Z1189,(R Z5070 u84 84),Z1189,Z1189⟩,⟨Z2169,Z6095,Z2169,Z2169⟩,⟨(R u127 Z3056 127),(R Z6887 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4104,Z7698,(R Z483 u26 26)⟩,⟨Z1413,(R (R (R Z5259 u38 38) u84 84) u102 102),Z1413,Z1413⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6375 u88 88),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3216,(R Z7082 u88 88),Z3216,Z3216⟩⟩,⟨⟨Z677,Z4648,Z677,Z677⟩,⟨Z1630,Z5660,Z1630,Z1630⟩,⟨(R u36 Z2666 36),Z6591,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3392,Z7170,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z147,Z3658,(R Z7509 u88 88),Z147⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4936 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2029 u111 111),Z5955,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2908 u88 88),Z6817,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z353,Z3847,Z7628,Z353⟩,⟨(R u90 Z1265 90),Z5127,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2214 u44 44),Z6147,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3099,(R Z6955 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4217 u38 38) u84 84) u102 102),Z7738,(R u79 Z544 79)⟩,⟨Z1465,(R Z5295 u84 84),Z1465,Z1465⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6435,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨(R u63 Z3241 63),Z7100,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z708,Z4757,Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5719 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6691,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3451,Z7334,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3703,(R Z7529 u88 88),(R u1 Z195 1)⟩,⟨(R Z1045 u22 22),Z5007,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2105,Z5999,Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z6837,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z394,Z3876,Z7646,Z394⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5162 u38 38) u102 102),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u108 Z2284 108),Z6271,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3128 63),Z6993,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4360,Z7765,(R Z590 u44 44)⟩,⟨Z1516,Z5463,Z1516,Z1516⟩,⟨(R u113 Z2537 113),Z6494,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),Z7125,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4806,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R (R Z5790 u38 38) u102 102),Z1817,Z1817⟩,⟨(R (R Z2777 u22 22) u38 38),Z6725,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3519,Z7387,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,Z7445,(R u65 Z27 65)⟩,⟨(R u15 Z763 15),(R (R Z4875 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,Z5818,Z1911,Z1911⟩,⟨(R u127 Z2841 127),Z6768,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3746,(R Z7565 u88 88),(R Z268 u22 22)⟩,⟨Z1133,Z5048,Z1133,Z1133⟩,⟨Z2145,Z6058,Z2145,Z2145⟩,⟨(R u90 Z3010 90),Z6866,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z449 65),Z4032,Z7683,(R u65 Z449 65)⟩,⟨Z1390,(R Z5221 u84 84),Z1390,Z1390⟩,⟨(R Z2344 u111 111),Z6343,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3196,Z7065,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),Z4548,Z7814,(R u79 Z645 79)⟩,⟨Z1553,(R (R Z5619 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2633 113),Z6558,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,Z7149,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R Z7494 u88 88),(R u65 Z115 65)⟩,⟨Z917,(R (R Z4912 u38 38) u102 102),Z917,Z917⟩,⟨Z2007,Z5872,Z2007,Z2007⟩,⟨Z2883,(R Z6799 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z317 15),Z3814,Z7596,(R u15 Z317 15)⟩,⟨Z1199,Z5091,Z1199,Z1199⟩,⟨(R u108 Z2174 108),Z6110,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3063 127),Z6893,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4140,Z7703,(R u90 Z488 90)⟩,⟨(R u90 Z1424 90),(R Z5265 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2380,(R Z6387 u88 88),Z2380,Z2380⟩,⟨Z3223,(R Z7086 u88 88),Z3223,Z3223⟩⟩,⟨⟨Z689,Z4684,Z689,Z689⟩,⟨(R Z1654 u88 88),(R (R Z5674 u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6607,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3399,(R Z7307 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z158,Z3665,(R Z7515 u88 88),Z158⟩,⟨Z977,(R (R Z4982 u38 38) u102 102),Z977,Z977⟩,⟨Z2040,Z5971,Z2040,Z2040⟩,⟨Z2912,Z6821,Z2912,Z2912⟩⟩,⟨⟨Z369,Z3858,Z7632,Z369⟩,⟨(R Z1287 u81 81),Z5136,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2223 108),Z6163,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3107 108),Z6971,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4228 u84 84),Z7746,(R u79 Z555 79)⟩,⟨Z1490,(R Z5304 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2509 49),Z6446,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),Z7106,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,Z4767,Z712,Z712⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R Z5724 u38 38) u102 102),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u113 Z2738 113),Z6703,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,Z7341,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3710,(R Z7537 u88 88),(R u1 Z207 1)⟩,⟨(R u86 Z1052 86),(R (R Z5021 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2110,Z6018,Z2110,Z2110⟩,⟨Z2971,Z6841,Z2971,Z2971⟩⟩,⟨⟨(R Z402 u88 88),Z3881,Z7651,(R Z402 u88 88)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5166,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2300,Z6287,Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z6998,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z599,(R (R Z4436 u38 38) u102 102),Z7770,Z599⟩,⟨(R u86 Z1528 86),(R (R Z5479 u38 38) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2544 49),Z6507,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),Z7129,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4829 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1824 36),(R (R Z5795 u38 38) u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u86 Z2783 86),Z6730,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3525,(R Z7401 u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3602,Z7450,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u79 Z786 79),Z4887,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1920 u102 102),Z5827,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2850 127),Z6780,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3763,Z7579,(R (R Z272 u22 22) u38 38)⟩,⟨Z1168,Z5056,Z1168,Z1168⟩,⟨Z2155,Z6063,Z2155,Z2155⟩,⟨(R u63 Z3024 63),Z6871,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R Z4056 u84 84),Z7688,Z459⟩,⟨Z1399,(R Z5240 u84 84),Z1399,Z1399⟩,⟨Z2354,(R Z6358 u88 88),Z2354,Z2354⟩,⟨Z3200,Z7071,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4604 u38 38) u102 102),Z7830,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5626,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,Z6563,Z2645,Z2645⟩,⟨Z3351,Z7155,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R Z7500 u88 88),(R u65 Z126 65)⟩,⟨Z937,(R Z4924 u84 84),Z937,Z937⟩,⟨Z2015,Z5891,Z2015,Z2015⟩,⟨Z2888,(R Z6804 u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z334 79),Z3826,Z7603,(R u79 Z334 79)⟩,⟨(R Z1204 u22 22),Z5099,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u108 Z2178 108),Z6122,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3075,Z6900,Z3075,Z3075⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4156 u38 38) u102 102),Z7722,(R u90 Z504 90)⟩,⟨(R u90 Z1436 90),(R (R (R Z5278 u38 38) u84 84) u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u112 Z2390 112),(R Z6394 u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3227,(R Z7091 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z694,Z4704,Z694,Z694⟩,⟨Z1659,(R (R Z5679 u38 38) u102 102),Z1659,Z1659⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z6631,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨Z3418,(R Z7314 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z162,Z3683,(R Z7520 u88 88),Z162⟩,⟨Z987,Z4989,Z987,Z987⟩,⟨(R u112 Z2065 112),Z5982,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2940 113),Z6826,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z377,Z3862,Z7636,Z377⟩,⟨(R u90 Z1318 90),Z5142,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6242,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u108 Z3113 108),Z6978,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z565,(R Z4252 u84 84),Z7752,Z565⟩,⟨Z1495,Z5443,Z1495,Z1495⟩,⟨(R u49 Z2515 49),Z6466,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z7112,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,(R Z4773 u84 84),Z719,Z719⟩,⟨Z1808,Z5735,Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z6713,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3498,Z7353,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3719,(R Z7548 u88 88),(R u65 Z225 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5026 u38 38) u102 102),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2121,Z6025,Z2121,Z2121⟩,⟨(R Z2987 u26 26),Z6846,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z406,Z3886,Z7656,Z406⟩,⟨Z1341,Z5178,Z1341,Z1341⟩,⟨Z2326,Z6298,Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z7006,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4452,Z7779,(R u108 Z604 108)⟩,⟨(R u86 Z1534 86),Z5493,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2594,Z6522,Z2594,Z2594⟩,⟨(R u127 Z3295 127),Z7134,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4848,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1831 36),(R (R Z5800 u38 38) u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2806,Z6737,Z2806,Z2806⟩,⟨Z3553,(R Z7410 u88 88),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z7426,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),Z4858,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u36 Z1844 36) u44 44),(R (R Z5806 u38 38) u102 102),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u63 Z2820 63),Z6742,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R Z7554 u88 88),(R u65 Z237 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5031,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2134,Z6038,Z2134,Z2134⟩,⟨Z2992,Z6852,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z426 1),Z3992,Z7667,(R u1 Z426 1)⟩,⟨Z1364,(R Z5209 u84 84),Z1364,Z1364⟩,⟨Z2331,Z6315,Z2331,Z2331⟩,⟨Z3177,Z7034,Z3177,Z3177⟩⟩,⟨⟨(R u108 Z610 108),Z4496,Z7786,(R u108 Z610 108)⟩,⟨(R u90 Z1539 90),Z5595,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2608 49),Z6535,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7139,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7460,(R u1 Z42 1)⟩,⟨(R u112 (R u79 Z791 79) 112),Z4897,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1980,Z5844,Z1980,Z1980⟩,⟨Z2871,Z6791,Z2871,Z2871⟩⟩,⟨⟨(R u86 Z287 86),Z3773,Z7588,(R u86 Z287 86)⟩,⟨Z1181,(R (R (R Z5064 u38 38) u84 84) u102 102),Z1181,Z1181⟩,⟨(R u108 Z2164 108),Z6087,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3049 127),Z6882,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z474,(R (R Z4088 u38 38) u102 102),Z7694,Z474⟩,⟨Z1404,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1404,Z1404⟩,⟨(R Z2371 u48 48),(R Z6367 u88 88),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3211,Z7078,Z3211,Z3211⟩⟩,⟨⟨Z669,Z4632,Z7850,Z669⟩,⟨Z1606,(R (R Z5654 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u36 Z2663 36),Z6579,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3376,Z7162,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z139,Z3651,(R Z7505 u88 88),Z139⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4932 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2025 u111 111),Z5931,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2902,Z6812,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z344 79),Z3832,Z7620,(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),Z5120,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2210 u44 44),Z6135,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3095 u44 44),(R Z6948 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4184,Z7734,(R u15 Z531 15)⟩,⟨Z1453,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1453,Z1453⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6410,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),Z7097,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z705,Z4750,Z705,Z705⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5707,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),Z6659,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3436,Z7331,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z3697,(R Z7525 u88 88),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R Z996 u18 18),(R (R Z5003 u38 38) u102 102),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2084,Z5991,Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6832,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z386,Z3873,Z7642,Z386⟩,⟨(R u90 Z1324 90),(R (R Z5158 u38 38) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2278 108),Z6259,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3119,Z6988,Z3119,Z3119⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4336 u38 38) u102 102),Z7758,(R Z587 u44 44)⟩,⟨Z1503,(R (R Z5455 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2532 113),Z6486,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7119,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4783 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1813 u100 100),Z5751,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2774 u38 38),Z6721,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3510,Z7367,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,Z7436,(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R (R Z4871 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),(R (R Z5815 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),Z6747,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z247,Z3741,(R Z7562 u88 88),Z247⟩,⟨Z1129,Z5040,Z1129,Z1129⟩,⟨Z2142,(R Z6047 u88 88),Z2142,Z2142⟩,⟨(R u90 Z3001 90),Z6860,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4016 u38 38) u102 102),Z7675,(R u65 Z441 65)⟩,⟨Z1382,(R Z5215 u84 84),Z1382,Z1382⟩,⟨Z2341,Z6334,Z2341,Z2341⟩,⟨Z3190,Z7057,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4519 u38 38) u102 102),Z7795,(R u15 Z621 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5606,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2623 113),Z6546,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3321,Z7144,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R Z7490 u88 88),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4904 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2002,Z5856,Z2002,Z2002⟩,⟨Z2880,(R Z6795 u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z305 15),Z3799,Z7593,(R u15 Z305 15)⟩,⟨Z1190,(R Z5071 u84 84),Z1190,Z1190⟩,⟨Z2171,Z6098,Z2171,Z2171⟩,⟨(R u127 Z3057 127),Z6888,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4112,Z7699,(R Z484 u26 26)⟩,⟨Z1414,(R Z5260 u84 84),Z1414,Z1414⟩,⟨(R u112 Z2375 112),(R Z6378 u88 88),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3217,(R Z7083 u88 88),Z3217,Z3217⟩⟩,⟨⟨Z682,Z4652,Z682,Z682⟩,⟨Z1631,Z5661,Z1631,Z1631⟩,⟨(R u36 Z2667 36),Z6595,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3394,Z7171,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3660,(R Z7510 u88 88),(R u36 Z148 36)⟩,⟨(R Z969 u81 81),(R (R Z4957 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2030,Z5959,Z2030,Z2030⟩,⟨(R Z2909 u88 88),Z6818,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z356,Z3848,Z7629,Z356⟩,⟨(R u90 Z1267 90),(R (R Z5129 u38 38) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2217 108),Z6155,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3100 108),(R Z6956 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R Z4219 u38 38) u84 84) u102 102),Z7739,(R u79 Z545 79)⟩,⟨Z1469,(R Z5296 u84 84),Z1469,Z1469⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6438,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨(R u63 Z3242 63),Z7101,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z709,(R (R Z4759 u38 38) u102 102),Z709,Z709⟩,⟨Z1712,(R (R Z5720 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z6695,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3452,Z7335,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3704,(R Z7530 u88 88),(R u1 Z200 1)⟩,⟨(R Z1046 u22 22),Z5009,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2107,Z6003,Z2107,Z2107⟩,⟨Z2961,Z6838,Z2961,Z2961⟩⟩,⟨⟨Z397,Z3878,Z7648,Z397⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z5163 u38 38) u102 102),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6279,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u63 Z3138 63),Z6994,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4364,Z7766,(R Z591 u44 44)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5473 u38 38) u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6495,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u63 Z3269 63),Z7126,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4810,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1819 36),(R (R Z5791 u38 38) u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6727,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3521,Z7396,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,Z7446,(R u65 Z28 65)⟩,⟨(R u15 Z764 15),Z4883,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,Z5822,Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z6776,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3747,(R Z7566 u88 88),(R Z269 u38 38)⟩,⟨Z1141,Z5050,Z1141,Z1141⟩,⟨Z2146,Z6059,Z2146,Z2146⟩,⟨(R Z3012 u114 114),Z6867,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u65 Z450 65),Z4040,Z7684,(R u65 Z450 65)⟩,⟨Z1392,(R Z5235 u84 84),Z1392,Z1392⟩,⟨(R Z2345 u111 111),Z6346,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3197,Z7067,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4592 u38 38) u102 102),Z7816,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5622 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6559,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3326,Z7151,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R Z7497 u88 88),(R u65 Z116 65)⟩,⟨Z922,Z4913,Z922,Z922⟩,⟨Z2009,Z5875,Z2009,Z2009⟩,⟨Z2884,(R Z6800 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z320 15),Z3816,Z7597,(R u15 Z320 15)⟩,⟨Z1200,(R (R Z5093 u38 38) u102 102),Z1200,Z1200⟩,⟨(R u108 Z2175 108),(R Z6114 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3068,Z6895,Z3068,Z3068⟩⟩,⟨⟨(R u90 Z491 90),Z4144,Z7704,(R u90 Z491 90)⟩,⟨Z1430,(R Z5266 u84 84),Z1430,Z1430⟩,⟨Z2384,(R Z6389 u88 88),Z2384,Z2384⟩,⟨Z3224,(R Z7087 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z690,Z4688,Z690,Z690⟩,⟨Z1655,(R (R Z5675 u38 38) u102 102),Z1655,Z1655⟩,⟨(R (R Z2695 u84 84) u114 114),Z6615,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3412,(R Z7308 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3666,(R Z7516 u88 88),(R u36 Z159 36)⟩,⟨Z978,Z4983,Z978,Z978⟩,⟨(R u36 Z2049 36),(R Z5974 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2920 49),Z6822,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z372,Z3859,Z7633,Z372⟩,⟨(R u90 Z1315 90),(R (R Z5139 u38 38) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2224 108),Z6166,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3108,Z6972,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z556 79),(R Z4232 u84 84),Z7747,(R u79 Z556 79)⟩,⟨Z1491,(R Z5310 u84 84),Z1491,Z1491⟩,⟨(R u49 Z2510 49),Z6450,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),Z7107,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z715,(R Z4769 u84 84),Z715,Z715⟩,⟨Z1765,Z5726,Z1765,Z1765⟩,⟨(R u113 Z2739 113),Z6706,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,Z7343,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3715,(R Z7538 u88 88),(R u1 Z212 1)⟩,⟨(R u86 Z1053 86),(R (R Z5022 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2115,Z6019,Z2115,Z2115⟩,⟨Z2977,Z6842,Z2977,Z2977⟩⟩,⟨⟨(R Z403 u88 88),Z3882,Z7652,(R Z403 u88 88)⟩,⟨(R u90 Z1333 90),Z5170,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2303,Z6290,Z2303,Z2303⟩,⟨(R u127 Z3153 127),Z6999,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4440,Z7773,(R u108 Z600 108)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5480 u38 38) u102 102),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2546 49),Z6510,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),Z7130,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4838,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1825 36),(R (R Z5796 u38 38) u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u86 Z2788 86),(R Z6734 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3536,(R Z7403 u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3604,Z7451,(R u1 Z36 1)⟩,⟨(R u79 Z787 79),Z4888,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1922 u102 102),Z5830,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2852 127),Z6782,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3765,Z7584,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1176 u88 88),(R Z5058 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2156,Z6067,Z2156,Z2156⟩,⟨(R u63 Z3025 63),Z6873,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z460,Z4064,Z7689,Z460⟩,⟨Z1400,(R Z5242 u84 84),Z1400,Z1400⟩,⟨Z2355,(R Z6359 u88 88),Z2355,Z2355⟩,⟨Z3201,Z7072,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4612 u38 38) u102 102),Z7831,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5636,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2647,Z6566,Z2647,Z2647⟩,⟨Z3352,Z7156,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R Z7501 u88 88),(R u65 Z127 65)⟩,⟨Z940,(R Z4925 u84 84),Z940,Z940⟩,⟨Z2016,Z5903,Z2016,Z2016⟩,⟨Z2891,(R Z6805 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z335 79),Z3828,Z7604,(R u79 Z335 79)⟩,⟨(R Z1205 u22 22),Z5100,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2179,Z6126,Z2179,Z2179⟩,⟨Z3084,Z6920,Z3084,Z3084⟩⟩,⟨⟨(R Z507 u66 66),Z4160,Z7727,(R Z507 u66 66)⟩,⟨Z1439,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1439,Z1439⟩,⟨Z2393,(R Z6395 u88 88),Z2393,Z2393⟩,⟨Z3228,(R Z7092 u88 88),Z3228,Z3228⟩⟩,⟨⟨Z695,Z4724,Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5692,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z6639,Z2700,Z2700⟩,⟨Z3420,(R Z7317 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z172,Z3684,(R Z7521 u88 88),Z172⟩,⟨Z988,Z4990,Z988,Z988⟩,⟨Z2066,Z5985,Z2066,Z2066⟩,⟨(R u113 Z2943 113),Z6827,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z378,Z3863,Z7637,Z378⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5145,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u108 Z2271 108),Z6246,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3114 108),Z6979,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z567,Z4320,Z7753,Z567⟩,⟨Z1496,(R (R Z5445 u38 38) u102 102),Z1496,Z1496⟩,⟨(R u49 Z2518 49),Z6470,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),Z7114,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z720,(R (R (R Z4775 u38 38) u84 84) u102 102),Z720,Z720⟩,⟨Z1809,Z5736,Z1809,Z1809⟩,⟨Z2750,(R Z6717 u88 88),Z2750,Z2750⟩,⟨Z3500,Z7356,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3721,(R Z7549 u88 88),(R u65 Z226 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5027 u38 38) u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2128,Z6026,Z2128,Z2128⟩,⟨(R Z2988 u26 26),Z6847,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),Z3962,Z7657,(R u1 Z411 1)⟩,⟨Z1343,Z5184,Z1343,Z1343⟩,⟨Z2327,Z6302,Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z7008,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4464,Z7781,(R u108 Z606 108)⟩,⟨(R u86 Z1535 86),Z5502,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2596 49),Z6523,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7135,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4850 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1834 36),(R (R Z5801 u38 38) u102 102),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u63 Z2808 63),Z6738,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3557,Z7413,Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33372 ok33372)
