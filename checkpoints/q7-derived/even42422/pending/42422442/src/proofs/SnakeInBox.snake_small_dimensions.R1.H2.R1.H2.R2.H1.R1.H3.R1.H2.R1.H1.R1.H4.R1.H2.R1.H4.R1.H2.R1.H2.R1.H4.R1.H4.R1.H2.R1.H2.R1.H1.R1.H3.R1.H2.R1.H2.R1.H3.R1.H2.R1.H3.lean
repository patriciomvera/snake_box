import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s19989 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138549069316126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 4362477613) (lf 1130537656418992142) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653250196) (lf 9076861011850404134926) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3547567)) (node (node (lf 1220629) (lf 900815590502498350) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1130512369261789222) (lf 1515577) (lf 1515577)) (node (lf 6376054815) (lf 8707800041680603316260) (lf 6376054815) (lf 6376054815)) (lf 3408241)) (node (node (lf 85837127663780156267462668) (lf 8265060184905422045248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 1130533262801600592) (lf 8523358271) (lf 8523358271)) (node (lf 128108541542600) (lf 8560181070686570725444) (lf 128108541542600) (lf 128108541542600)) (lf 9371756720948718764056)) (node (node (lf 11745468587) (lf 1130484879457419272) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 9076590792574226530312) (lf 128107132035271) (lf 128107132035271)) (lf 16443416757) (lf 7822338307344378200092))) (node (node (node (lf 1543626759) (lf 8264925065921484406828) (lf 1543626759) (lf 1543626759)) (node (lf 1482805) (lf 1130533258775068692) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 7305793440084505690132) (lf 6510272597) (lf 6510272597)) (lf 3457325)) (node (node (lf 117110136348821) (lf 7379562419573154644020) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288703129) (lf 1130512369932877872) (lf 106115288703129) (lf 106115288703129)) (node (lf 1990885) (lf 7305739406784581795878) (lf 1990885) (lf 1990885)) (lf 3441021)) (node (node (lf 794655) (lf 1135012667536048192) (lf 794655) (lf 794655)) (node (lf 4362543153) (lf 1130537662861443182) (lf 4362543153) (lf 4362543153)) (node (lf 130307900154029) (lf 9076861042636729712710) (lf 130307900154029) (lf 130307900154029)) (lf 7896125281440327368728)) (node (node (lf 130304007577771) (lf 1130517864806744072) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 7674737322161552801800) (lf 59928551710789) (lf 59928551710789)) (lf 2023657) (lf 9371954881531346681884))) (node (node (node (lf 11611119757) (lf 7822320301741961707564) (lf 11611119757) (lf 11611119757)) (node (lf 103916265447573) (lf 1130533258909286422) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056413) (lf 9076861016248450646038) (lf 2056413) (lf 2056413)) (lf 3178821)) (node (node (lf 117659959279767) (lf 139650057355316) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564851) (lf 1044936279022436408) (lf 1564851) (lf 1564851)) (node (lf 15638241477) (lf 7231952435987167510576) (lf 15638241477) (lf 15638241477)) (lf 963886874261880867)) (node (node (lf 15369347237) (lf 116561923440716) (lf 15369347237) (lf 15369347237)) (node (lf 117111747322053) (lf 8559955857719852957704) (lf 117111747322053) (lf 117111747322053)) (lf 1144045712696983726) (lf 7895918118056491204636)) (node (node (lf 61026184060943) (lf 792718755963994124) (lf 61026184060943) (lf 61026184060943)) (node (lf 8117504253868195217548) (lf 6789068428839538032652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329366109) (lf 9297942726354516951070))) (node (node (node (lf 3288457225) (lf 98967723868206) (lf 3288457225) (lf 3288457225)) (node (lf 93696104703966975552176150) (lf 1130531060825522212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241820749) (lf 9002803831672416895012) (lf 6241820749) (lf 6241820749)) (lf 3277145)) (node (node (lf 84122774184073) (lf 8265060179407863906358) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107765) (lf 1062957274601717828) (lf 8389107765) (lf 8389107765)) (node (lf 7986798631) (lf 9076843016143592292400) (lf 7986798631) (lf 7986798631)) (lf 7526983234382605828120)) (node (node (lf 7046832167) (lf 15033303136) (lf 7046832167) (lf 7046832167)) (node (lf 57729259987013) (lf 6789149491433807593480) (lf 57729259987013) (lf 57729259987013)) (lf 16443662515) (lf 98966515908636)) (node (node (lf 8781442908838841073806) (lf 1107970729880502284) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 7674674273965792755724) (lf 5839167571) (lf 5839167571)) (lf 2089213) (lf 864777997390446622)))) (node (node (node (node (lf 1613961) (lf 954849989938020382) (lf 1613961) (lf 1613961)) (node (lf 925745) (lf 747682760227078164) (lf 925745) (lf 925745)) (node (lf 7986667543) (lf 7674584206371291693076) (lf 7986667543) (lf 7986667543)) (lf 3277077)) (node (node (lf 46732801187861) (lf 123156980039726) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543159) (lf 1130531060959739942) (lf 4362543159) (lf 4362543159)) (node (lf 17114587351) (lf 8707908128071660404772) (lf 17114587351) (lf 17114587351)) (lf 3309941)) (node (node (lf 990895282651873420) (lf 117660629778496) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228243487) (lf 1062977065811017832) (lf 4228243487) (lf 4228243487)) (node (lf 15906726091) (lf 9076689904751377694788) (lf 15906726091) (lf 15906726091)) (lf 8264961083723387158552)) (node (node (lf 24741897609229) (lf 1130493675550572552) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 8560117987306438590472) (lf 114912455598217) (lf 114912455598217)) (lf 69826975031351) (lf 116558702215196))) (node (node (node (lf 4765048839) (lf 7822230229749414133804) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 1130537656821645332) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510272537) (lf 9003056024455457079316) (lf 6510272537) (lf 6510272537)) (lf 3359031)) (node (node (lf 47832447000599) (lf 7896071253637961613364) (lf 47832447000599) (lf 47832447000599)) (node (lf 864792845495992472) (lf 1130531061630828592) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 133056612319460) (lf 9002839861568947552294) (lf 133056612319460) (lf 133056612319460)) (lf 3359103)) (node (node (lf 532505) (lf 7822338331533634011208) (lf 532505) (lf 532505)) (node (lf 12953559225) (lf 6124949611188743929864) (lf 12953559225) (lf 12953559225)) (node (lf 1067481769849749676) (lf 9076861048134287851600) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 10201464856)) (node (node (lf 103915728511117) (lf 1130533257969762312) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 9002902895471056437256) (lf 59928820162573) (lf 59928820162573)) (lf 2007225) (lf 7527046288075924013086))) (node (node (node (lf 112161730035853) (lf 8265060173910305767468) (lf 112161730035853) (lf 112161730035853)) (node (lf 9002857885867424759972) (lf 1130494776941264932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 7305658340891777351716) (lf 2056415) (lf 2056415)) (lf 3293509)) (node (node (lf 1677910037) (lf 9298113875234985246772) (lf 1677910037) (lf 1677910037)) (node (lf 1466539) (lf 1071957876786708536) (lf 1466539) (lf 1466539)) (node (lf 15906676901) (lf 7305793455477668479024) (lf 15906676901) (lf 15906676901)) (lf 6641530511643681980440)) (node (node (lf 88859811120685952352403462) (lf 8265096220299510841420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295867589) (lf 6493929528659879837704) (lf 14295867589) (lf 14295867589)) (lf 62129856913489) (lf 94568469331996)) (node (node (lf 91277957943850287122169870) (lf 1130511268005314572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 7231862344203410636812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 14020088513050675216444) (lf 7896017198347805163550))) (node (node (node (lf 106505) (lf 100067235512366) (lf 106505) (lf 106505)) (node (lf 105015777091751) (lf 1130534359360454692) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 7674674287159932289060) (lf 15101305045) (lf 15101305045)) (lf 3318163)) (node (node (lf 828746454143238280) (lf 12214730806) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 1107993270875504708) (lf 12953559221) (lf 12953559221)) (node (lf 15638257863) (lf 7674728341350577111096) (lf 15638257863) (lf 15638257863)) (lf 711652311524687896)) (node (node (lf 3825606693) (lf 1008922872280514644) (lf 3825606693) (lf 3825606693)) (node (lf 4899528713) (lf 8560036922513145774088) (lf 4899528713) (lf 4899528713)) (lf 2007157) (lf 7527091322972686172188)) (node (node (lf 1450033) (lf 828747553117241358) (lf 1450033) (lf 1450033)) (node (lf 5704818709) (lf 9076680866765797359628) (lf 5704818709) (lf 5704818709)) (lf 17114603713) (lf 7896107270340352737310)))) (node (node (node (node (lf 1351829) (lf 1008893185466564638) (lf 1351829) (lf 1351829)) (node (lf 105564995961004) (lf 1130504671472320532) (lf 105564995961004) (lf 105564995961004)) (node (lf 135804653068487) (lf 7305658332095684329492) (lf 135804653068487) (lf 135804653068487)) (lf 3359007)) (node (node (lf 10537345173) (lf 954858786031042606) (lf 10537345173) (lf 10537345173)) (node (lf 35737953542169) (lf 1130534359494672422) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101321425) (lf 9003074047650059616292) (lf 15101321425) (lf 15101321425)) (lf 3277175)) (node (node (lf 86441664369572064459407374) (lf 139650862661696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 1130537662458789992) (lf 12953575599) (lf 12953575599)) (node (lf 1941613) (lf 8707908145663846449220) (lf 1941613) (lf 1941613)) (lf 8265006119719660945432)) (node (node (lf 59926403915789) (lf 1130500272620437512) (lf 59926403915789) (lf 59926403915789)) (node (lf 936859236700815496) (lf 9076626821371245559816) (lf 936859236700815496) (lf 936859236700815496)) (lf 17114783959) (lf 138548935098396))) (node (node (node (lf 13490135177) (lf 9297969755648862617644) (lf 13490135177) (lf 13490135177)) (node (lf 93091568025198314593337364) (lf 792718756635082774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549291054011318296) (lf 7674584207470803320854) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3506491)) (node (node (lf 84023517546404981246148614) (lf 8265060178308352278580) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516139) (lf 1130537658700693552) (lf 516139) (lf 516139)) (node (lf 7047258149) (lf 7674737338654227218470) (lf 7047258149) (lf 7047258149)) (lf 3473791)) (node (node (lf 319523) (lf 139651399532616) (lf 319523) (lf 319523)) (node (lf 565315) (lf 8559919828922833928200) (lf 565315) (lf 565315)) (lf 1957999) (lf 954846691403137048)) (node (node (lf 8707709976289488486564) (lf 1130537656016338952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 9076734907762302648328) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2056315) (lf 774706004842872862))) (node (node (node (lf 1425551) (lf 7896161321232462676012) (lf 1425551) (lf 1425551)) (node (lf 9002857885867424645268) (lf 1130504672546062372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728667) (lf 9002758795676143108132) (lf 1728667) (lf 1728667)) (lf 3260743)) (node (node (lf 3825410069) (lf 9371954894725486215220) (lf 3825410069) (lf 3825410069)) (node (lf 2056363) (lf 1107986673805738040) (lf 2056363) (lf 2056363)) (node (lf 7449944167) (lf 8560181059691454447664) (lf 7449944167) (lf 7449944167)) (lf 85772107743256)) (node (node (lf 15436464295) (lf 9298167931624653324364) (lf 15436464295) (lf 15436464295)) (node (lf 98531217821732469624815622) (lf 7231862342004387381256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129722695729) (lf 774704905331245084)) (node (node (lf 105015240155303) (lf 1130517865075179532) (lf 105015240155303) (lf 105015240155303)) (node (lf 7583965261) (lf 8707601870102859120652) (lf 7583965261) (lf 7583965261)) (lf 9335178535360133824700) (lf 7822239229252087496734))) (node (node (node (lf 663565) (lf 105564793733166) (lf 663565) (lf 663565)) (node (lf 135802102669463) (lf 1130538757407031332) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804045) (lf 7305793448880598712356) (lf 14832804045) (lf 14832804045)) (lf 3178857)) (node (node (lf 101165338640520) (lf 1008906379606097974) (lf 101165338640520) (lf 101165338640520)) (node (lf 12685058205) (lf 1130531063107223622) (lf 12685058205) (lf 12685058205)) (node (lf 16577781959) (lf 8560181064089500958776) (lf 16577781959) (lf 16577781959)) (lf 6641611576436974796824)) (node (node (lf 7046897701) (lf 1135030259722092640) (lf 7046897701) (lf 7046897701)) (node (lf 7047028805) (lf 9076545756577952743432) (lf 7047028805) (lf 7047028805)) (lf 16980549875) (lf 7379562406379015110684)) (node (node (lf 4362477615) (lf 1130512367651176462) (lf 4362477615) (lf 4362477615)) (node (lf 134704470319301) (lf 9076842996352382992396) (lf 134704470319301) (lf 134704470319301)) (lf 139654889996480) (lf 8265060166213724373022)))) (node (node (node (node (lf 1006706695) (lf 9372080983420424912926) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 1130517865612050452) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 7305739396888977145876) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3309863)) (node (node (lf 14295441557) (lf 9371954891426951331886) (lf 14295441557) (lf 14295441557)) (node (lf 12416639157) (lf 1130504673351368752) (lf 12416639157) (lf 12416639157)) (node (lf 942183) (lf 7305703377987562766374) (lf 942183) (lf 942183)) (lf 3219847)) (node (node (lf 999903581552459918) (lf 9371900858127027437632) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 1130537662727225452) (lf 12819292319) (lf 12819292319)) (node (lf 62129722466349) (lf 9002947965552190685254) (lf 62129722466349) (lf 62129722466349)) (lf 7822320290746845429784)) (node (node (lf 90673421238059478307651596) (lf 1130511267736879112) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044949476249731208) (lf 8707745983091911983112) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 9372058511608756486326) (lf 954848890426392604))) (node (node (node (lf 3020136461) (lf 8265006130714777223212) (lf 3020136461) (lf 3020136461)) (node (lf 101716973740181) (lf 1130517865746268182) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608356753915930) (lf 7305739397988488773654) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408193)) (node (node (lf 118209782210711) (lf 117659824472116) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 1130511270958104632) (lf 1548467) (lf 1548467)) (node (lf 7852564517) (lf 8707908129171172032550) (lf 7852564517) (lf 7852564517)) (lf 963857187447529502)) (node (node (lf 3557138469) (lf 8265105225299742343240) (lf 3557138469) (lf 3557138469)) (node (lf 97926681115943860034904130) (lf 6124985639985762959368) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 139654017663206) (lf 9371954879332323426328)) (node (node (lf 8707709976289488437388) (lf 698139315498287116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 9076861008551869251592) (lf 114912724033677) (lf 114912724033677)) (lf 2089211) (lf 7527055295275178770462))) (node (node (node (lf 1006739465) (lf 963864885774172204) (lf 1006739465) (lf 1006739465)) (node (lf 65424767508503) (lf 1130512369127571492) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810525) (lf 7674638258362913259556) (lf 1810525) (lf 1810525)) (lf 3490125)) (node (node (lf 3825410057) (lf 7822284278442500816950) (lf 3825410057) (lf 3825410057)) (node (lf 4362575917) (lf 936856485035114564) (lf 4362575917) (lf 4362575917)) (node (lf 7986864231) (lf 8707800048277673082928) (lf 7986864231) (lf 7986864231)) (lf 9371648634557661675544)) (node (node (lf 2617548809) (lf 139652204838996) (lf 2617548809) (lf 2617548809)) (node (lf 15436792007) (lf 8707601867903835865096) (lf 15436792007) (lf 15436792007)) (lf 13577312605488242360368) (lf 7822203199355556839452)) (node (node (lf 96218744414351) (lf 1130533258238197772) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085556937) (lf 9076545758776975998988) (lf 123709085556937) (lf 123709085556937)) (lf 14093884496544902398014) (lf 7527136360068471586846))) (node (node (node (lf 5436219401) (lf 9298023799943902789678) (lf 5436219401) (lf 5436219401)) (node (lf 9076653869361651925142) (lf 1130504672680280102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 7674737337554715590692) (lf 16980353181) (lf 16980353181)) (lf 3195245)) (node (node (lf 253979) (lf 9298059838636526469184) (lf 253979) (lf 253979)) (node (lf 16980091037) (lf 1130537660177088582) (lf 16980091037) (lf 16980091037)) (node (lf 7584161865) (lf 9003056044246666379320) (lf 7584161865) (lf 7584161865)) (lf 98966247473176)) (node (node (lf 7046832137) (lf 698134917183275016) (lf 7046832137) (lf 7046832137)) (node (lf 7047028745) (lf 7674638242969750470664) (lf 7047028745) (lf 7047028745)) (lf 16980549845) (lf 864776897878818844)) (node (node (lf 7583703087) (lf 1062934733740933134) (lf 7583703087) (lf 7583703087)) (node (lf 990909030104334484) (lf 8781442890692871716878) (lf 990909030104334484) (lf 990909030104334484)) (lf 3318163) (lf 116558836432926))))) (node (node (node (node (node (lf 1155209) (lf 139648580960286) (lf 1155209) (lf 1155209)) (node (lf 7583703085) (lf 1107970730014720014) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 6493992585651732906004) (lf 1761367) (lf 1761367)) (lf 3457297)) (node (node (lf 29139004497941) (lf 112161863598126) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558581) (lf 936839992360697894) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523603999) (lf 8781587017975575740452) (lf 8523603999) (lf 8523603999)) (lf 3457393)) (node (node (lf 846763051944411276) (lf 9298077853035035983936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 1130534362313244752) (lf 4228309039) (lf 4228309039)) (node (lf 1925227) (lf 8707755023276515573828) (lf 1925227) (lf 1925227)) (lf 100065759117336)) (node (node (lf 15772016811) (lf 698140414741495816) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 7231952413996934955016) (lf 114912455614601) (lf 114912455614601)) (lf 139104664461493) (lf 8265060165114212745244))) (node (node (node (lf 2617368583) (lf 783720900679024684) (lf 2617368583) (lf 2617368583)) (node (lf 31339638579237) (lf 1071941933398343700) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167561) (lf 8560172037099036901396) (lf 5839167561) (lf 5839167561)) (lf 3359023)) (node (node (lf 14295670933) (lf 7527136372163099492404) (lf 14295670933) (lf 14295670933)) (node (lf 12953526453) (lf 936845489918836784) (lf 12953526453) (lf 12953526453)) (node (lf 1925351) (lf 8560118003799113007142) (lf 1925351) (lf 1925351)) (lf 3473789)) (node (node (lf 237593) (lf 1144019866925006912) (lf 237593) (lf 237593)) (node (lf 11806208975238779568176) (lf 1108016360619688046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 130307497500845) (lf 8707908152260916215888) (lf 130307497500845) (lf 130307497500845)) (lf 116558433779736)) (node (node (lf 103915728511141) (lf 1044920334828765192) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551710733) (lf 8560181037701221892104) (lf 59928551710733) (lf 59928551710733)) (lf 2023609) (lf 1134992876326748188))) (node (node (node (lf 13758603405) (lf 112161729380396) (lf 13758603405) (lf 13758603405)) (node (lf 134702591025317) (lf 1098963531296833558) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810587) (lf 6494001601647080685604) (lf 1810587) (lf 1810587)) (lf 3195205)) (node (node (lf 1253401) (lf 7896161325630509187124) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 1130531062167699512) (lf 1564843) (lf 1564843)) (node (lf 15638241445) (lf 7305739412282139934768) (lf 15638241445) (lf 15638241445)) (lf 1144031961552699427)) (node (node (lf 125356406571173) (lf 117661435084876) (lf 125356406571173) (lf 125356406571173)) (node (lf 125907840344261) (lf 8707529810309797806088) (lf 125907840344261) (lf 125907840344261)) (lf 62129856946281) (lf 8264852999531353325596)) (node (node (lf 61026049777679) (lf 828747552983023628) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 8559955859918876213260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727329366077) (lf 9371729702649489375262))) (node (node (node (lf 5435940873) (lf 7822230230848925761582) (lf 5435940873) (lf 5435940873)) (node (lf 93696104730989123407757334) (lf 1062939682415673380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 9076590807967389319204) (lf 8389369941) (lf 8389369941)) (lf 3293529)) (node (node (lf 101715094462613) (lf 116560447045686) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094009373) (lf 1130533261996294212) (lf 4094009373) (lf 4094009373)) (node (lf 6912794663) (lf 9076861030542101807152) (lf 6912794663) (lf 6912794663)) (lf 86871619387416)) (node (node (lf 3825524745) (lf 138553498501216) (lf 3825524745) (lf 3825524745)) (node (lf 40136939708425) (lf 7231871349203642138632) (lf 40136939708425) (lf 40136939708425)) (lf 16577880275) (lf 7822230220953321111580)) (node (node (lf 8781505959783715651726) (lf 698139315632504846) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 8560117989505461846028) (lf 14430150867) (lf 14430150867)) (lf 17114833121) (lf 9371810767442782191646)))) (node (node (node (node (lf 1220749) (lf 9371900839435329765406) (lf 1220749) (lf 1220749)) (node (lf 7583834161) (lf 792714901499109396) (lf 7583834161) (lf 7583834161)) (node (lf 65426780905495) (lf 8560027921910960783380) (lf 65426780905495) (lf 65426780905495)) (lf 3162391)) (node (node (lf 10182981046451145187346) (lf 138550143057966) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953558553) (lf 1062940781927301158) (lf 35737953558553) (lf 35737953558553)) (node (lf 14967038111) (lf 8781695104366632828964) (lf 14967038111) (lf 14967038111)) (lf 3342709)) (node (node (lf 8117414155484147122316) (lf 123158187999296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341871) (lf 1130533264412213352) (lf 8523341871) (lf 8523341871)) (node (lf 15906726059) (lf 8560226106682844512324) (lf 15906726059) (lf 15906726059)) (lf 7379562404179991855128)) (node (node (lf 26941055082509) (lf 747682759421771784) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595131529) (lf 8707691939896383438856) (lf 128106595131529) (lf 128106595131529)) (lf 13798732086116386390070) (lf 117658213859356))) (node (node (node (lf 1122313) (lf 7896017206044386557996) (lf 1122313) (lf 1122313)) (node (lf 64325255864341) (lf 1107970730417373204) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549291054145634328) (lf 9003074038853966594068) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3424567)) (node (node (lf 30238650327059) (lf 7822320306140008218676) (lf 30238650327059) (lf 30238650327059)) (node (lf 516157) (lf 1062946279485440048) (lf 516157) (lf 516157)) (node (lf 7315726437) (lf 7305793449980110340134) (lf 7315726437) (lf 7315726437)) (lf 3383707)) (node (node (lf 794649) (lf 117661166649416) (lf 794649) (lf 794649)) (node (lf 12953559217) (lf 6493884492663606050824) (lf 12953559217) (lf 12953559217)) (node (lf 1135037413930401964) (lf 9076870055333542608976) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 138548666662936)) (node (node (lf 130304812916909) (lf 1071941932593037320) (lf 130304812916909) (lf 130304812916909)) (node (lf 59929625468997) (lf 9076689871766028861448) (lf 59929625468997) (lf 59929625468997)) (lf 16443580601) (lf 94568603549726))) (node (node (node (lf 1171471) (lf 117659287601196) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 792723704772952100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 7674593222366639472676) (lf 1826971) (lf 1826971)) (lf 3342661)) (node (node (lf 204823) (lf 9371900851529957670964) (lf 204823) (lf 204823)) (node (lf 1466523) (lf 1130534360702631992) (lf 1466523) (lf 1466523)) (node (lf 16443547845) (lf 7674728336952530599984) (lf 16443547845) (lf 16443547845)) (lf 6715317487938654404632)) (node (node (lf 127005875364007) (lf 954875278705459276) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964864197) (lf 6125057697579801018376) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 62129856913457) (lf 7822194192156302082076)) (node (node (lf 91277957943850287122137102) (lf 891797947766325260) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 7305649320498383061004) (lf 1712209) (lf 1712209)) (lf 14020088513050138345532) (lf 8264952079822667284510))) (node (node (node (lf 3288440841) (lf 7822239238048180518958) (lf 3288440841) (lf 3288440841)) (node (lf 105015777091735) (lf 1098968479434702884) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 8560118002699601379364) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 84122707067016) (lf 138550679928886) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559213) (lf 1130538759554515012) (lf 12953559213) (lf 12953559213)) (node (lf 15638257831) (lf 8560172056890246201400) (lf 15638257831) (lf 15638257831)) (lf 9371657641756916432920)) (node (node (lf 3288637449) (lf 9298167936022699835476) (lf 3288637449) (lf 3288637449)) (node (lf 57729259986953) (lf 8707610875103090622472) (lf 57729259986953) (lf 57729259986953)) (lf 68727329169461) (lf 100066027552796)) (node (node (lf 35737416622125) (lf 882790748645785614) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852433429) (lf 8560181039900245147660) (lf 7852433429) (lf 7852433429)) (lf 2072801) (lf 112160789856286)))) (node (node (node (node (lf 1613973) (lf 9298167906335885885470) (lf 1613973) (lf 1613973)) (node (lf 12886352046) (lf 882790749048438804) (lf 12886352046) (lf 12886352046)) (node (lf 135804116066455) (lf 8560036929110215540756) (lf 135804116066455) (lf 135804116066455)) (lf 3195173)) (node (node (lf 99516339658901) (lf 9371900848231422787630) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 1098969578946330662) (lf 3825639449) (lf 3825639449)) (node (lf 15101305041) (lf 9076861023945032040484) (lf 15101305041) (lf 15101305041)) (lf 3309943)) (node (node (lf 855771350710796430) (lf 8265096213702441074752) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 1108013062084804712) (lf 12953575583) (lf 12953575583)) (node (lf 68727060930667) (lf 9076843027138708570180) (lf 68727060930667) (lf 68727060930667)) (lf 864774698855563288)) (node (node (lf 90671650296583557193433100) (lf 828747552714588168) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560226109437932765320) (lf 7305793433487435923464) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577781975) (lf 139648446742556))) (node (node (node (lf 13423018121) (lf 8264961094718503436332) (lf 13423018121) (lf 13423018121)) (node (lf 93091568025196665124454420) (lf 1130504671606538262) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 761931) (lf 6789194535126662774806) (lf 761931) (lf 761931)) (lf 3522875)) (node (node (lf 100615985504407) (lf 918833287546896436) (lf 100615985504407) (lf 100615985504407)) (node (lf 417835) (lf 1107982275759226928) (lf 417835) (lf 417835)) (node (lf 7852630117) (lf 8560181054193896308774) (lf 7852630117) (lf 7852630117)) (lf 3506559)) (node (node (lf 352291) (lf 7896161336625625464904) (lf 352291) (lf 352291)) (node (lf 581699) (lf 8707493781512778776584) (lf 581699) (lf 581699)) (lf 69826572574767) (lf 9371900836136794882072)) (node (node (lf 8707655931444491223180) (lf 1107970729612066824) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114897932) (lf 8707908112678497615880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1024123) (lf 9297933719155262193694))) (node (node (node (lf 11678236815) (lf 8265096202707324796972) (lf 11678236815) (lf 11678236815)) (node (lf 1499191) (lf 882795697320525860) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 6789194542823244169252) (lf 2056395) (lf 2056395)) (lf 3293511)) (node (node (lf 204821) (lf 1135006070466281524) (lf 204821) (lf 204821)) (node (lf 2056347) (lf 1130538758749208632) (lf 2056347) (lf 2056347)) (node (lf 7986815079) (lf 8781541988576371720240) (lf 7986815079) (lf 7986815079)) (lf 7895909108658213191704)) (node (node (lf 15436529831) (lf 9371954907919625748556) (lf 15436529831) (lf 15436529831)) (node (lf 14362935495) (lf 7305649318299359805448) (lf 14362935495) (lf 14362935495)) (lf 62129722499121) (lf 9297933718055750565916)) (node (node (lf 97318524477583) (lf 1044920335097200652) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192777) (lf 6789149493632830849036) (lf 62128917192777) (lf 62128917192777)) (lf 2089087) (lf 8264961087021922041886))) (node (node (node (lf 5436219405) (lf 7822284274044454305838) (lf 5436219405) (lf 5436219405)) (node (lf 135801968320663) (lf 792724804284579878) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353237) (lf 7674728330355460833316) (lf 16980353237) (lf 16980353237)) (lf 3211625)) (node (node (lf 101165338624136) (lf 9298167919530025418806) (lf 101165338624136) (lf 101165338624136)) (node (lf 16980091061) (lf 1062958374113345606) (lf 16980091061) (lf 16980091061)) (node (lf 16577781927) (lf 9002902921859335503928) (lf 16577781927) (lf 16577781927)) (lf 95667712540696)) (node (node (lf 7046733833) (lf 1144037459111051360) (lf 7046733833) (lf 7046733833)) (node (lf 4899512329) (lf 6789194527430081380360) (lf 4899512329) (lf 4899512329)) (lf 16443662549) (lf 105563585773596)) (node (node (lf 401455) (lf 936833944174329870) (lf 401455) (lf 401455)) (node (lf 134704470319253) (lf 9076861010750892507148) (lf 134704470319253) (lf 134704470319253)) (lf 3162371) (lf 918821192918990878)))) (node (node (node (node (lf 1543577607) (lf 7084333445201925619756) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 1044920335634071572) (lf 12282405043) (lf 12282405043)) (node (lf 1108003719927611542) (lf 7674674278363839266836) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3375405)) (node (node (lf 117110136316053) (lf 9372080992216517935150) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288719513) (lf 882802294390292528) (lf 106115288719513) (lf 106115288719513)) (node (lf 106994141370981130044981282) (lf 8560081975002093977638) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375485)) (node (node (lf 253981) (lf 1008911877164236864) (lf 253981) (lf 253981)) (node (lf 12819226783) (lf 1108015261108060268) (lf 12819226783) (lf 12819226783)) (node (lf 68726792233005) (lf 9076734941847163109446) (lf 68726792233005) (lf 68726792233005)) (lf 7896107267041817853976)) (node (node (lf 90673421238059478307602444) (lf 891797947497889800) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772262603) (lf 8781532959386884407304) (lf 15772262603) (lf 15772262603)) (lf 2023669) (lf 9371900838335818137628))) (node (node (node (lf 5167620109) (lf 9298023798844391161900) (lf 5167620109) (lf 5167620109)) (node (lf 99517816152213) (lf 1044920335768289302) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827037) (lf 8781478923887937257494) (lf 1827037) (lf 1827037)) (lf 3473729)) (node (node (lf 100066162573463) (lf 123157382692916) (lf 100066162573463) (lf 100066162573463)) (node (lf 1548459) (lf 1130512370469748792) (lf 1548459) (lf 1548459)) (node (lf 6778560549) (lf 9003056034351061729318) (lf 6778560549) (lf 6778560549)) (lf 963864884028997667)) (node (node (lf 10773348927599370608674) (lf 963880278936961096) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11953940561512800755778) (lf 6493920521460625080328) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1144045712696983726) (lf 7084261378811794538524)) (node (node (lf 1433647) (lf 738675560435449868) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 9076897037348888281096) (lf 130306155323533) (lf 130306155323533)) (lf 2056435) (lf 95668115193886))) (node (node (node (lf 122893) (lf 1008900882047959084) (lf 122893) (lf 122893)) (node (lf 65424633159703) (lf 936838892849070116) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 8560081973902582349860) (lf 6510321749) (lf 6510321749)) (lf 3391829)) (node (node (lf 204809) (lf 8265006136212335362102) (lf 204809) (lf 204809)) (node (lf 8389140541) (lf 1130517868833275972) (lf 8389140541) (lf 8389140541)) (node (lf 7449927751) (lf 8781587024572645507120) (lf 7449927751) (lf 7449927751)) (lf 6346391613663047041048)) (node (node (lf 7046750245) (lf 123159664394326) (lf 7046750245) (lf 7046750245)) (node (lf 1646665) (lf 9002749773083725561864) (lf 1646665) (lf 1646665)) (lf 13577312604388730732592) (lf 8264925057125391384604)) (node (node (lf 131403384938639) (lf 1071941932861472780) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027423944) (lf 7674638245168773726220) (lf 14027423944) (lf 14027423944)) (lf 14093884496544365527102) (lf 105563719991326))) (node (node (node (lf 663601) (lf 9371810776238875213870) (lf 663601) (lf 663601)) (node (lf 9076626847213796245654) (lf 882796796832153638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338135) (lf 8560181053094384680996) (lf 6510338135) (lf 6510338135)) (lf 3244397)) (node (node (lf 1286299) (lf 9371846814931498893376) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 1044949473161969744) (lf 4362592311) (lf 4362592311)) (node (lf 13282160193960349040712) (lf 9003074058645175894072) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 8264952076524132401176)) (node (node (lf 7046897673) (lf 1130480481410842632) (lf 7046897673) (lf 7046897673)) (node (lf 114912455614661) (lf 8560081958509419560968) (lf 114912455614661) (lf 114912455614661)) (lf 16980549813) (lf 109961632350236)) (node (node (lf 4362477613) (lf 1071941932995690510) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653364884) (lf 7305793436785970806798) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326211) (lf 117658348077086))))) (node (node (node (node (node (lf 1220745) (lf 7896161313535881281566) (lf 1220745) (lf 1220745)) (node (lf 532529) (lf 698140415546802196) (lf 532529) (lf 532529)) (node (lf 7986667591) (lf 7231862348601457147924) (lf 7986667591) (lf 7986667591)) (lf 3178773)) (node (node (lf 46731190542357) (lf 7822338317239982850094) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 1130517866820010022) (lf 3825655861) (lf 3825655861)) (node (lf 15101321431) (lf 9002947946860493013028) (lf 15101321431) (lf 15101321431)) (lf 3482023)) (node (node (lf 990878240020267148) (lf 9371864829330008408128) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 1130537660848177232) (lf 4228309023) (lf 4228309023)) (node (lf 7449976939) (lf 8781541999571487998020) (lf 7449976939) (lf 7449976939)) (lf 7822239225953552613400)) (node (node (lf 128654538801323) (lf 1130485978969063432) (lf 128654538801323) (lf 128654538801323)) (node (lf 128106595147913) (lf 7305739390291907379208) (lf 128106595147913) (lf 128106595147913)) (lf 9298262528114529304756) (lf 918820093407363100))) (node (node (node (lf 4764852231) (lf 7379508371979579588652) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864371) (lf 1130534358286712852) (lf 64325255864371) (lf 64325255864371)) (node (lf 5839167513) (lf 8560181044298291658772) (lf 5839167513) (lf 5839167513)) (lf 3457327)) (node (node (lf 954862087519273109) (lf 105565196386356) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416622745) (lf 1130517867491098672) (lf 12416622745) (lf 12416622745)) (node (lf 1990887) (lf 8707691956389057855526) (lf 1990887) (lf 1990887)) (lf 3506557)) (node (node (lf 532509) (lf 9372081002112122585152) (lf 532509) (lf 532509)) (node (lf 12953575601) (lf 1130538762373087342) (lf 12953575601) (lf 12953575601)) (node (lf 1135037413930598604) (lf 8781695128555888640080) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 117657945423896)) (node (node (lf 97318390243469) (lf 1130531058946473992) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 8707754990291166740488) (lf 59928820162629) (lf 59928820162629)) (lf 16577798329) (lf 6420241643651337650206))) (node (node (node (lf 13758734477) (lf 7822338316140471222316) (lf 13758734477) (lf 13758734477)) (node (lf 103915996881045) (lf 1107970730551590934) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827027) (lf 6789149506826970382372) (lf 1827027) (lf 1827027)) (lf 3227973)) (node (node (lf 13745439023113) (lf 8265096207105371308084) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 1062950677531951160) (lf 1564827) (lf 1564827)) (node (lf 16443613413) (lf 7674674293757002055728) (lf 16443613413) (lf 16443613413)) (lf 5829873772398985314328)) (node (node (lf 1368103) (lf 123158993305676) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 9002677715489687502856) (lf 13758963909) (lf 13758963909)) (lf 62129856946257) (lf 711654510547943452)) (node (node (lf 91276186993368266130636814) (lf 1130504670935449612) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 6493992581253686394892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 14020088513050675347548) (lf 7527082316872943042590))) (node (node (node (lf 663567) (lf 8264952088618760306734) (lf 663567) (lf 663567)) (node (lf 101717107957927) (lf 1130533259848810532) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369933) (lf 7231952429390097743908) (lf 8389369933) (lf 8389369933)) (lf 3391835)) (node (node (lf 101715094462601) (lf 117659958689846) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 1071964473856475204) (lf 8389107757) (lf 8389107757)) (node (lf 16040927463) (lf 9076870037741356564528) (lf 16040927463) (lf 16040927463)) (lf 7822131139562495524888)) (node (node (lf 7046897703) (lf 139653010145376) (lf 7046897703) (lf 7046897703)) (node (lf 5436416071) (lf 7305658325498614562824) (lf 5436416071) (lf 5436416071)) (lf 16577880243) (lf 9297969746852769595420)) (node (node (lf 8781505959783715618958) (lf 738675560569667598) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 133055269994707) (lf 7305793435686459179020) (lf 133055269994707) (lf 133055269994707)) (lf 2089185) (lf 7527172388865490616350)))) (node (node (node (node (lf 1351821) (lf 963857189192777758) (lf 1351821) (lf 1351821)) (node (lf 106114751783085) (lf 792718756500865044) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804116164807) (lf 8707601874500905631764) (lf 135804116164807) (lf 135804116164807)) (lf 3277079)) (node (node (lf 10182981059645284720658) (lf 7896161322331974303790) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 3825655833) (lf 1130533259983028262) (lf 3825655833) (lf 3825655833)) (node (lf 17114587295) (lf 9003056033251550101540) (lf 17114587295) (lf 17114587295)) (lf 3162487)) (node (node (lf 2080563215) (lf 12885819456) (lf 2080563215) (lf 2080563215)) (node (lf 8523341855) (lf 1130534363923857512) (lf 8523341855) (lf 8523341855)) (node (lf 16040943819) (lf 9002947964452679057476) (lf 16040943819) (lf 16040943819)) (lf 105563317338136)) (node (node (lf 59926672416805) (lf 1130494775062216712) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 8781478916191355863048) (lf 128107132035209) (lf 128107132035209)) (lf 13798700558169410289718) (lf 123155772080156))) (node (node (node (lf 204809) (lf 8264952087519248678956) (lf 204809) (lf 204809)) (node (lf 64324987297813) (lf 1130538756333289492) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549285556453179416) (lf 9076861015148939018260) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3359035)) (node (node (lf 47832447049751) (lf 900818889037381684) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 1130533260654116912) (lf 499755) (lf 499755)) (node (lf 7852597349) (lf 8560172046994641551398) (lf 7852597349) (lf 7852597349)) (lf 3408255)) (node (node (lf 794689) (lf 123158724870216) (lf 794689) (lf 794689)) (node (lf 12953526449) (lf 6789032397843495747592) (lf 12953526449) (lf 12953526449)) (node (lf 9298226494919463764140) (lf 8781713156148537688168) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 139648178307096)) (node (node (lf 130304007577741) (lf 1130534357481406472) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 8560226073697495678984) (lf 59928551661581) (lf 59928551661581)) (lf 1908921) (lf 7895981169550786134046))) (node (node (node (lf 3154370575) (lf 123156845821996) (lf 3154370575) (lf 3154370575)) (node (lf 9002839869819446395028) (lf 1130500274499485732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 8560036937906308562980) (lf 1728715) (lf 1728715)) (lf 3162439)) (node (node (lf 1677910025) (lf 1008905280094470196) (lf 1677910025) (lf 1677910025)) (node (lf 2056371) (lf 1098979474550980664) (lf 2056371) (lf 2056371)) (node (lf 16443547813) (lf 8560172052492199690288) (lf 16443547813) (lf 16443547813)) (lf 7084252369413516525592)) (node (node (lf 12215238823) (lf 9298113888429124780108) (lf 12215238823) (lf 12215238823)) (node (lf 1630279) (lf 6493992579054663139336) (lf 1630279) (lf 1630279)) (lf 62129856716849) (lf 7895981168451274506268)) (node (node (lf 97318524510375) (lf 1130512367516958732) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436448841) (lf 7674584201973245181964) (lf 5436448841) (lf 5436448841)) (lf 114852565098911132447113276) (lf 9371756724247253647390))) (node (node (node (lf 5435924489) (lf 8264961095818015064110) (lf 5435924489) (lf 5435924489)) (node (lf 101717107859607) (lf 1130537657895387172) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 8707691955289546227748) (lf 16980386013) (lf 16980386013)) (lf 3162467)) (node (node (lf 101165338640532) (lf 139650191573046) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953559197) (lf 1130517868967493702) (lf 12953559197) (lf 12953559197)) (node (lf 16040911047) (lf 9002893914660080746552) (lf 16040911047) (lf 16040911047)) (lf 94568200896536)) (node (node (lf 7046832165) (lf 9371954912317672259668) (lf 7046832165) (lf 7046832165)) (node (lf 5436416069) (lf 8781397851398063046664) (lf 5436416069) (lf 5436416069)) (lf 13724936101522781798484) (lf 7822239228152575868956)) (node (node (lf 3288719405) (lf 1130511268139532302) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 9002902897670079692812) (lf 64327135043605) (lf 64327135043605)) (lf 2072769) (lf 7822338308443889827870)))) (node (node (node (node (lf 1613989) (lf 9371954882630858309662) (lf 1613989) (lf 1613989)) (node (lf 12886352044) (lf 891797948303196180) (lf 12886352044) (lf 12886352044)) (node (lf 1108007568553951430) (lf 7674638249566820237332) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3309861)) (node (node (lf 117108525703317) (lf 1008901981559586862) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288719541) (lf 1130537658029604902) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709958095056) (lf 6789194543922755797030) (lf 123709958095056) (lf 123709958095056)) (lf 3449251)) (node (node (lf 999886538786652302) (lf 954868681635692608) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 1130538761970434152) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930637) (lf 9076861041537218084932) (lf 68727060930637) (lf 68727060930637)) (lf 9371810764144247308312)) (node (node (lf 90673421238059478307651620) (lf 1130504670667014152) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044945627757707400) (lf 7674728314962298044424) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577781943) (lf 7896161312436369653788))) (node (node (node (lf 1006739467) (lf 105564659515436) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593222676) (lf 882790749182656534) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 761883) (lf 7305703369191469744150) (lf 761883) (lf 761883)) (lf 3350935)) (node (node (lf 118208171548823) (lf 9298077846437966217268) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558540946620442) (lf 1130538758212337712) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7315693637) (lf 9076689888258703278118) (lf 7315693637) (lf 7315693637)) (lf 3539327)) (node (node (lf 417827) (lf 954873079682203720) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 9076428662987640897544) (lf 1613893) (lf 1613893)) (lf 140203773485231) (lf 1008889886931681304)) (node (node (lf 8707709976289488486540) (lf 1130538755527983112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 9003056017858387312648) (lf 114912724082885) (lf 114912724082885)) (lf 1040507) (lf 9371720695450234617886))) (node (node (node (lf 11678236815) (lf 954857686519414828) (lf 11678236815) (lf 11678236815)) (node (lf 31339772698647) (lf 1130511269615927332) (lf 31339772698647) (lf 31339772698647)) (node (lf 1663131) (lf 7231916400593078714404) (lf 1663131) (lf 1663131)) (lf 3391821)) (node (node (lf 1677893641) (lf 7379562420672666271798) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150015983770) (lf 891820488761327684) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047274567) (lf 9076689893756261417008) (lf 7047274567) (lf 7047274567)) (lf 8264843990133075312664)) (node (node (lf 3288653861) (lf 123159530176596) (lf 3288653861) (lf 3288653861)) (node (lf 15436677319) (lf 7674584199774221926408) (lf 15436677319) (lf 15436677319)) (lf 62129454063665) (lf 6715398554930970476572)) (node (node (lf 131403519221927) (lf 1130531059214909452) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965257) (lf 7305658327697637818380) (lf 7583965257) (lf 7583965257)) (lf 69826975227999) (lf 9297978755151535980574))) (node (node (node (lf 401417) (lf 8265006131814288850990) (lf 401417) (lf 401417)) (node (lf 7010591510958326464662) (lf 1130500274633703462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 8560172045895129923620) (lf 14832803997) (lf 14832803997)) (lf 3260777)) (node (node (lf 1269787) (lf 9371954895824997842998) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1130533262130511942) (lf 12684992669) (lf 12684992669)) (node (lf 15503777959) (lf 9076689898154307928120) (lf 15503777959) (lf 15503777959)) (lf 7084360455804573614104)) (node (node (lf 3825606665) (lf 9372081019704308629600) (lf 3825606665) (lf 3825606665)) (node (lf 7047094345) (lf 7231916385199915925512) (lf 7047094345) (lf 7047094345)) (lf 16443662517) (lf 7822284264148849655836)) (node (node (lf 7583703087) (lf 1044920335231418382) (lf 7583703087) (lf 7583703087)) (node (lf 134705007206597) (lf 9076897039547911536652) (lf 134705007206597) (lf 134705007206597)) (lf 3187075) (lf 9298077834343338311710)))) (node (node (node (node (lf 2617319431) (lf 95669054717996) (lf 2617319431) (lf 2617319431)) (node (lf 16308936883) (lf 1130531059751780372) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553853078) (lf 8560117993903508357140) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3391789)) (node (node (lf 12147990677) (lf 7822239241346715402292) (lf 12147990677) (lf 12147990677)) (node (lf 12953526455) (lf 1130511270421233712) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 9002803832771928522790) (lf 1892581) (lf 1892581)) (lf 3391869)) (node (node (lf 253977) (lf 9298167925027583557696) (lf 253977) (lf 253977)) (node (lf 17114325151) (lf 1130538762238869612) (lf 17114325151) (lf 17114325151)) (node (lf 110016824881924623630630956) (lf 8707908146763358076998) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 112160387203096)) (node (node (lf 97318390292645) (lf 1130512367248523272) (lf 97318390292645) (lf 97318390292645)) (node (lf 15705145547) (lf 9002893888271801679880) (lf 15705145547) (lf 15705145547)) (lf 16577896681) (lf 1008892085954936860))) (node (node (node (lf 5167751181) (lf 9371810775139363586092) (lf 5167751181) (lf 5167751181)) (node (lf 134702322573477) (lf 1130531059885998102) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 9076626829067826954262) (lf 1810643) (lf 1810643)) (lf 3522881)) (node (node (lf 117658348617879) (lf 12080513076) (lf 117658348617879) (lf 117658348617879)) (node (lf 1548443) (lf 936849887965347896) (lf 1548443) (lf 1548443)) (node (lf 15906709733) (lf 9076861025044543668262) (lf 15906709733) (lf 15906709733)) (lf 954873077803057187)) (node (node (lf 12148121765) (lf 9371954905720602493000) (lf 12148121765) (lf 12148121765)) (node (lf 11953940565910847266882) (lf 6789068426640514777096) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 139654017663150) (lf 86871887822876)) (node (node (lf 26941189316623) (lf 747682759690207244) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629901) (lf 6051171644292049518604) (lf 130306960629901) (lf 130306960629901)) (lf 2056427) (lf 7895990176750040891422))) (node (node (node (lf 3288457229) (lf 9298167914032467279916) (lf 3288457229) (lf 3288457229)) (node (lf 93696104730989123407855654) (lf 1130517866685792292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321741) (lf 8707655926492527198244) (lf 6510321741) (lf 6510321741)) (lf 3178841)) (node (node (lf 466969) (lf 8265042165009354391606) (lf 466969) (lf 466969)) (node (lf 4094074925) (lf 1044942876092203076) (lf 4094074925) (lf 4094074925)) (node (lf 7449927719) (lf 9076734929752535203888) (lf 7449927719) (lf 7449927719)) (lf 6641539518842936737816)) (node (node (lf 3825606695) (lf 14362214486) (lf 3825606695) (lf 3825606695)) (node (lf 44535120453701) (lf 9076536749378697986056) (lf 44535120453701) (lf 44535120453701)) (lf 7986913395) (lf 7084360458003596869660)) (node (node (lf 7010555477762724118670) (lf 1130534357749841932) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15034097868) (lf 8560081960708442816524) (lf 15034097868) (lf 15034097868)) (lf 115457101795695841518534718) (lf 7822284265248361283614))) (node (node (node (lf 10035389090457404407816) (lf 109962840309806) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 9076653869361651826838) (lf 1130511269750145062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523620447) (lf 9076689887159191650340) (lf 8523620447) (lf 8523620447)) (lf 3285391)) (node (node (lf 1302683) (lf 112163071557696) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 1130531063778312272) (lf 4362592303) (lf 4362592303)) (node (lf 15638257865) (lf 9076861034940148318264) (lf 15638257865) (lf 15638257865)) (lf 810731503327019032)) (node (node (lf 1400875) (lf 698136016694919176) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 8707655911099364409352) (lf 128106595147973) (lf 128106595147973)) (lf 16443547861) (lf 8265042150715703230492)) (node (node (lf 401453) (lf 1130534357884059662) (lf 401453) (lf 401453)) (node (lf 1098995421161226388) (lf 8560172033800502018062) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3350935) (lf 123155906297886))))) (node (node (node (node (node (lf 1351817) (lf 8265096195010743402526) (lf 1351817) (lf 1351817)) (node (lf 7583834161) (lf 1130493676355878932) (lf 7583834161) (lf 7583834161)) (node (lf 5839052823) (lf 7305649324896429572116) (lf 5839052823) (lf 5839052823)) (lf 3195157)) (node (node (lf 46732801155093) (lf 8265060175009817395246) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 1044926383417786406) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101321375) (lf 9076734923155465437220) (lf 15101321375) (lf 15101321375)) (lf 3277173)) (node (node (lf 990895282651873428) (lf 116561118134336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341879) (lf 1130538760359821392) (lf 8523341879) (lf 8523341879)) (node (lf 16040960235) (lf 9002902928456405270596) (lf 16040960235) (lf 16040960235)) (lf 7896026202248525037592)) (node (node (lf 1417261) (lf 738675560167014408) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 7674674271766769500168) (lf 128107132035269) (lf 128107132035269)) (lf 2023543) (lf 9298077833243826683932))) (node (node (node (lf 4764917767) (lf 7527082324569524437036) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 1098963531162615828) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510272585) (lf 8707800032884510294036) (lf 6510272585) (lf 6510272585)) (lf 3424565)) (node (node (lf 1237015) (lf 7822284277342989189172) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 1044931880975925296) (lf 12953526425) (lf 12953526425)) (node (lf 1990891) (lf 8781478932684030279718) (lf 1990891) (lf 1990891)) (lf 3539325)) (node (node (lf 794653) (lf 112163608428616) (lf 794653) (lf 794653)) (node (lf 106115557171377) (lf 5460866824533992112136) (lf 106115557171377) (lf 106115557171377)) (node (lf 1135037413930598572) (lf 8781713142954398154832) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 123155503644696)) (node (node (lf 130304007577765) (lf 1062934733338279944) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 8781541966586139164680) (lf 44535388872717) (lf 44535388872717)) (lf 2007273) (lf 6715389548831227346974))) (node (node (node (lf 112711552966797) (lf 7896125292435443646508) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 747687708499165220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 7231871364596804927524) (lf 1827019) (lf 1827019)) (lf 3260741)) (node (node (lf 31337759301653) (lf 954862084565925940) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 1130533261190987832) (lf 2056383) (lf 2056383)) (node (lf 15906676933) (lf 8560118009296671146032) (lf 15906676933) (lf 15906676933)) (lf 6420169582758764707864)) (node (node (lf 3691372583) (lf 13691125836) (lf 3691372583) (lf 3691372583)) (node (lf 14295834821) (lf 9076464691784659927048) (lf 14295834821) (lf 14295834821)) (lf 62129856946225) (lf 7527046286976412385308)) (node (node (lf 91277957880799342247591950) (lf 882790748511567884) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854107422429315212) (lf 6789140486433576091660) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 14020088513050675347516) (lf 98966650126366))) (node (node (node (lf 5436219407) (lf 7084369475098456277038) (lf 5436219407) (lf 5436219407)) (node (lf 101717107957911) (lf 1071946881670430756) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369885) (lf 7305739405685070168100) (lf 8389369885) (lf 8389369885)) (lf 3490139)) (node (node (lf 101715094446217) (lf 123157516910646) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107741) (lf 1130534361507938372) (lf 8389107741) (lf 8389107741)) (node (lf 16577798375) (lf 7305793459875714990136) (lf 16577798375) (lf 16577798375)) (lf 8264852997332330070040)) (node (node (lf 7046750217) (lf 139654889193596) (lf 7046750217) (lf 7046750217)) (node (lf 7047028807) (lf 7674593206973476683784) (lf 7047028807) (lf 7047028807)) (lf 9224480056519836713138) (lf 7379517370382741323804)) (node (node (lf 8781505959233624260750) (lf 747682759824424974) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433477) (lf 8560172032700990390284) (lf 7852433477) (lf 7852433477)) (lf 2089153) (lf 109961766567966)))) (node (node (node (node (lf 1613965) (lf 9371909846634584522782) (lf 1613965) (lf 1613965)) (node (lf 11879694508) (lf 1130500273425743892) (lf 11879694508) (lf 11879694508)) (node (lf 118211661586583) (lf 6494001592850987663380) (lf 118211661586583) (lf 118211661586583)) (lf 3391773)) (node (node (lf 10182981059645553180693) (lf 8265096203806836424750) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 4362543157) (lf 1071947981182058534) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 9076843009546522525732) (lf 1843297) (lf 1843297)) (lf 3252619)) (node (node (lf 34636696838159) (lf 138551351017536) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575607) (lf 1099005862830047336) (lf 12953575607) (lf 12953575607)) (node (lf 9224444023324234301610) (lf 9076734940747651481668) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 7822284261949826400280)) (node (node (lf 59926672416781) (lf 792718755695558664) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249747652) (lf 9002839845076273135624) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16577880247) (lf 10469900316))) (node (node (node (lf 598025) (lf 810742498443296812) (lf 598025) (lf 598025)) (node (lf 93089501971846011145191444) (lf 1130493676490096662) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1549291054145536024) (lf 6493992586751244533782) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 3391803)) (node (node (lf 84023517438318590189256710) (lf 7822338320538517733428) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516147) (lf 1130534360165761072) (lf 516147) (lf 516147)) (node (lf 7047258181) (lf 8707745999584586399782) (lf 7047258181) (lf 7047258181)) (lf 3441023)) (node (node (lf 303139) (lf 13422690376) (lf 303139) (lf 303139)) (node (lf 869299194305118384) (lf 7674476113383164837896) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1135037413527748780) (lf 9076861061328427384936) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 8265096191712208519192)) (node (node (lf 6936768500368374268044) (lf 1098963530357309448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 8707800026287440527368) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 135256306679992) (lf 8264916051025648255006))) (node (node (node (lf 1294479) (lf 11543642156) (lf 1294479) (lf 1294479)) (node (lf 9002857884217955877012) (lf 828752501791981604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 8707610890496253411364) (lf 2056403) (lf 2056403)) (lf 3211591)) (node (node (lf 1677893641) (lf 9298167918430513791028) (lf 1677893641) (lf 1677893641)) (node (lf 1400987) (lf 1130537659237564472) (lf 1400987) (lf 1400987)) (node (lf 9003074085041038983332) (lf 7674737344151785357360) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 7379400274593406222360)) (node (node (lf 126456052433063) (lf 1008918474234003532) (lf 126456052433063) (lf 126456052433063)) (node (lf 12027736542807803314182) (lf 6789140484234552836104) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 62129722695761) (lf 8264916049926136627228)) (node (node (lf 97318524510351) (lf 936833944040112140) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223437) (lf 8560027917512914272268) (lf 6510223437) (lf 6510223437)) (lf 16980549869) (lf 100066161770526))) (node (node (node (lf 401421) (lf 9297978763947629002798) (lf 401421) (lf 401421)) (node (lf 135802102669479) (lf 1107975678689460260) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 9002839860469435924516) (lf 15101304989) (lf 15101304989)) (lf 3195235)) (node (node (lf 828746454143238280) (lf 8265096208204882935862) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 1044943975603830854) (lf 12685058221) (lf 12685058221)) (node (lf 16040911015) (lf 7674737348549831868472) (lf 16040911015) (lf 16040911015)) (lf 7895981166252251250712)) (node (node (lf 3825508361) (lf 1008923971792142422) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874309) (lf 9002758780282980319240) (lf 57729796874309) (lf 57729796874309)) (lf 13724904574675183108148) (lf 8264961085922410414108)) (node (node (lf 62125695688749) (lf 891797947900542990) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726246480931749908) (lf 8707800028486463782924) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1843393) (lf 7896125284738862252062)))) (node (node (node (node (lf 882795696851353736) (lf 1134993975838375966) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 1466419) (lf 1130512368053829652) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 7231952420594004721684) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326245)) (node (node (lf 12147957909) (lf 9298167915131978907694) (lf 12147957909) (lf 12147957909)) (node (lf 101717107974297) (lf 828759098861748272) (lf 101717107974297) (lf 101717107974297)) (node (lf 942181) (lf 7231916401692590342182) (lf 942181) (lf 942181)) (lf 3187075)) (node (node (lf 999903581552459926) (lf 9298113881832055013440) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 1130534364192292972) (lf 12819292335) (lf 12819292335)) (node (lf 68727060930605) (lf 8560226107782356140102) (lf 68727060930605) (lf 68727060930605)) (lf 109961363914776)) (node (node (lf 90673421184014633310388236) (lf 882790748243132424) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044949476249747592) (lf 8560172030501967134728) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16577650871) (lf 8265096193911231774748))) (node (node (node (lf 1155085) (lf 7822284272944942678060) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 1130511268676403222) (lf 101716973740197) (lf 101716973740197)) (node (lf 778315) (lf 9076590800270807924758) (lf 778315) (lf 778315)) (lf 3375425)) (node (node (lf 118209782161559) (lf 116560312827956) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 882806692436803640) (lf 1564861) (lf 1564861)) (node (lf 7852564549) (lf 8560226090190170095654) (lf 7852564549) (lf 7852564549)) (lf 963856087935901724)) (node (node (lf 1351717) (lf 9298113886230101524552) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 8707502788712033533960) (lf 46734412161093) (lf 46734412161093)) (lf 140203773452463) (lf 9298167903037351002136)) (node (node (lf 8707709974640019669132) (lf 698136016963354636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 9076842994153359736840) (lf 130306155323589) (lf 130306155323589)) (lf 2072827) (lf 6715398556030482104350))) (node (node (node (lf 11678236815) (lf 8265105209906579554348) (lf 11678236815) (lf 11678236815)) (node (lf 65424767508519) (lf 891802896575283236) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956932425629850) (lf 7305703376888051138596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457357)) (node (node (lf 3825410069) (lf 105565330604086) (lf 3825410069) (lf 3825410069)) (node (lf 4362575925) (lf 1130512371275055172) (lf 4362575925) (lf 4362575925)) (node (lf 7047274535) (lf 8560226095687728234544) (lf 7047274535) (lf 7047274535)) (lf 702645112269930520)) (node (node (lf 3825524773) (lf 138552693194836) (lf 3825524773) (lf 3825524773)) (node (lf 126458200129735) (lf 8560027915313891016712) (lf 126458200129735) (lf 126458200129735)) (lf 13577312605488510795824) (lf 95667980976156)) (node (node (lf 131403519221903) (lf 1062934733606715404) (lf 131403519221903) (lf 131403519221903)) (node (lf 7584096337) (lf 8560036924712169029644) (lf 7584096337) (lf 7584096337)) (lf 69826975227967) (lf 9371765731446508404766))) (node (node (node (lf 663561) (lf 864786793483468846) (lf 663561) (lf 663561)) (node (lf 9076653869361651925158) (lf 828753601303609382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 8707745998485074772004) (lf 14832738461) (lf 14832738461)) (lf 3309929)) (node (node (lf 237595) (lf 109964048269376) (lf 237595) (lf 237595)) (node (lf 16980091053) (lf 1130534361642156102) (lf 16980091053) (lf 16980091053)) (node (lf 1908841) (lf 8707908139066776682552) (lf 1908841) (lf 1908841)) (lf 7527082313574408159256)) (node (node (lf 7046897713) (lf 138002668584987) (lf 7046897713) (lf 7046897713)) (node (lf 5436416009) (lf 7305703361494888349704) (lf 5436416009) (lf 5436416009)) (lf 139104664576181) (lf 8265006121918684200988)) (node (node (lf 4362477615) (lf 1130531059349127182) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653364932) (lf 7674584203072756809742) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3285391) (lf 9371864810638310735902)))) (node (node (node (node (lf 4764803079) (lf 7822203208151649861676) (lf 4764803079) (lf 4764803079)) (node (lf 133053122248883) (lf 1062934734143586324) (lf 133053122248883) (lf 133053122248883)) (node (lf 9076798001593970114710) (lf 8707691946493453205524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440941)) (node (node (lf 14295474325) (lf 8264961099116549947444) (lf 14295474325) (lf 14295474325)) (node (lf 12416639129) (lf 891809493645049904) (lf 12416639129) (lf 12416639129)) (node (lf 1925349) (lf 7231952430489609371686) (lf 1925349) (lf 1925349)) (lf 3416479)) (node (node (lf 532511) (lf 9371954901322555981888) (lf 532511) (lf 532511)) (node (lf 1581121) (lf 1099009161364930670) (lf 1581121) (lf 1581121)) (node (lf 110016382146554406048989228) (lf 9076843028238220197958) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 7822338305145354944536)) (node (node (lf 97318390292621) (lf 936833943771676680) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 9076680864566774104072) (lf 1679437) (lf 1679437)) (lf 16577896633) (lf 9298167905236374257692))) (node (node (node (lf 42334217805837) (lf 7527172396562072010796) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447589) (lf 1062934734277804054) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810635) (lf 8560172038198548529174) (lf 1810635) (lf 1810635)) (lf 3547567)) (node (node (lf 117659959230615) (lf 138550545711156) (lf 117659959230615) (lf 117659959230615)) (node (lf 2056381) (lf 1130517868027969592) (lf 2056381) (lf 2056381)) (node (lf 16443580645) (lf 9076870032243798425638) (lf 16443580645) (lf 16443580645)) (lf 109958679560227)) (node (node (lf 125906229502117) (lf 1144024264971518024) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565911115702338) (lf 7305577260705321746440) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 139654017630382) (lf 7822131141761518780444)) (node (node (lf 61026184060967) (lf 1130494775330652172) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132676) (lf 8707502790911056789516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2072701) (lf 8264925058224903012382))) (node (node (node (lf 122889) (lf 9371954890327439704108) (lf 122889) (lf 122889)) (node (lf 93696104730989123407855638) (lf 1044925283906158628) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 8781442902787499622436) (lf 8389402717) (lf 8389402717)) (lf 3211609)) (node (node (lf 3825410057) (lf 900819988549009462) (lf 3825410057) (lf 3825410057)) (node (lf 4094074909) (lf 1130531062973005892) (lf 4094074909) (lf 4094074909)) (node (lf 7986798663) (lf 9003056039848619868208) (lf 7986798663) (lf 7986798663)) (lf 7084261376612771282968)) (node (node (lf 3288653833) (lf 138552827412566) (lf 3288653833) (lf 3288653833)) (node (lf 4899528773) (lf 6494001586253917896712) (lf 4899528773) (lf 4899528773)) (lf 16443662547) (lf 7527082315773431414812)) (node (node (lf 8781505959783715651750) (lf 1098963530625744908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15034097864) (lf 7231952416195958210572) (lf 15034097864) (lf 15034097864)) (lf 9408965512754617893054) (lf 8265006123018195828766))) (node (node (node (lf 1543675923) (lf 7822320302841473335342) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 891803996086911014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 8560226089090658467876) (lf 8523604055) (lf 8523604055)) (lf 3375473)) (node (node (lf 1946329101) (lf 7822338327135587500096) (lf 1946329101) (lf 1946329101)) (node (lf 4362592287) (lf 1062963871671484496) (lf 4362592287) (lf 4362592287)) (node (lf 15638241481) (lf 7674737355146901635140) (lf 15638241481) (lf 15638241481)) (lf 9297969744653746339864)) (node (node (lf 3154485291) (lf 698139315229851656) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 8781442887394336833544) (lf 110514274869385) (lf 110514274869385)) (lf 16443547829) (lf 112160655638556)) (node (node (lf 7583703085) (lf 1098963530759962638) (lf 7583703085) (lf 7583703085)) (node (lf 9003002017000365523092) (lf 8560181040999756775438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3482023) (lf 10604118046))))))
set_option maxRecDepth 524288 in
private def p19989 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30c41208b5518f20dac0b38c4b02f631a470a8c5909ee37b4643840b072e09f414f814d03a2074c3f441cd82a6054413281cc8cb71a7c32d471b866212bc38d4e138666384a70cc55f07ca115a285c1d300a1061628581849c2f13541a74e15848205e45aa4e13880e0d42708cd7d1895383e1378d7c803b007400d8c4b186238361368d7c9bdb13cc6f645098a12115a208c07f019202c2206c411081931fe2748e0e848331fc70684e90482383e1ad83548cf31a6433c4e0d98f209041b4835f16aa00246394663896e0fb42b7462d8d5618b415a408d80fe03241f4808c8a5312f4294424198fe09045aa84970cc537c6347808a8d270cc406b833c8cc709045aa8c7f0b5a31e46348003179a01bc02d8c5917ee37fc6f8449789d20e141aa44018b2e09421fec3fd087a100219ec3e9085a197c33186990cd2190c349833d092e16326f8cc4b1be216846434df189c600a4202825709be194c33486930b1a15746f84e0b800a3022704c5a104f11fa66188a5b17ee044c08687e89c0f165c20d4e0581a63022045c07f07d203fc0454dfb88ea0412305c6970c1509066fd8c7e8473090411c82d49bf716b4634816302ea312c6fd8c589c07190c1f486990cbe10c269bc5051a6d380603f80b09bff074c6cf4dfd84ce0b526fdcd9f1bf3074c02f8bf6881b103422b41a189b60d3a0c2c1cf034206126fbc0b701e137d600f84de9be70df4280466f88060d6224dc6990cde126a2fcc5f90c911a3634b868c9be3169c6424def8b2e0d62294c5070a5137b613781529bd70cc419e4de981c602fa6f3c25302a5060e0c182d49bcb13ac1fa4de389d6054a26fc33309be10141a84de183aa367a6efc31d091a045a6eec5a3190d067e0d4819f05a937663298dd909f5376e22383be9bb319a433b441d866212dc1f3833c8837106c222841c9baf0f8c20c471b87d20cf213ec0cd080e1c6a13dc4df08160d42128c27b058209f2057c021021a02ba126c251057209322c5c485092914be05a848b083112b626984ad0aba13ec33886970d1a162a295c4690929127e297849f0a5537562d98465007a0ecc28d81991ba71a8c310c6850c4107260bf81c899b704ac66d4dd19b96047409487e09b9f04746e6c1290fb5372e386811f0dc5372618b82749b8f04ac09086e29b8b0f5c1e889449a8f07242da8d469b87370466d87269b8304b46d5c12b0e19336e094890a99b3336466d854319ad1ba66d5873502421ba26d5c11d02562042373c1250da118fe6d586e68c670ad431f863284bf097c388c6af0c571a5431546e78e221b5408d86e68e23047409187428dbf3704388812d02421b7a388cdc10dce047c3884dc1823a04ac09487de821303ec0844da99b5204b409581270d9936fe24384948d8b36fc094811f024a1b126dfcdbf0d9a046c36f4dbf823a048c39d4dbd86220cba6ddc4e3069f0ccc1a746878cfa1a1a6dcc4ef095128a656782271451158e25485bb0ac6115a6dbc79d023620426bac12f1aea04ea6dac2fd06450cee198833a9b671a5c3264db1888611541e04bdb81fe1b422e3c5b30b8d01d6034807700ea2f6a2e2c5b30b8936be2d982e10b8d157e2dd855e9b5b0cc4257836f06751cbe06983e90e5d157e2af84568a7f045c18e831b0a7910ce18c853e87670b9428d85ca822f03f408b43af875e10cc1d94d3f88ca145469f4dab8256049c09086c49b5336a436a81250e2136a609181290eed1436286839c9abf08346af4da7882613c41ac4da589820d2a6d1c4c30a01368627a815087eb09b40a943f187e20fd422b4d9f89d60542330c21b04ed17de2fb86610859042e07d810a8bbf16e42ef49fd83a60532344c37d1b2d181e34c86068bf317e434449fb93fa27ec22b4d9d8cd21922309c65f0d32184a6cdc403085936661c08d9789d20d5230bc3e90e3117f62fe8616839b07440e682d49b2b19f4330410b88ae0afc0854d9389da13d40ef4561847a13342b085849b23076416a4d8f89ea0d526c6c4f302a5362e1ec84949a6711bc6994d8985ea041e23a81069b0f11c41fc4d8589ea0d626bcc0fb1af1360e23583d9078135de07d8d768d1f191c304c67d0c1119ee347867a9b0311ac1e04d7f8d32190a6bec4f502a535ee33d868f0c89187634f861c9ad703ec6b54d7988ee35de17681089aeb192433486149ae710b46b8c6430d32197a69ac4771a6934de24d8d370c8135ae23c8d6a9adf190c34c86729adb03f40274d6b85f204226b4c02d1699359e33f85569acb189c34a86a09ac706040ef46a9894a129c29c4683893a127c29c467f8d521aac33f40a381460d2420045ff8bfe1a0a6a9c2e31aa5358669d869a9abf0bac1974d5d854234e26adc043021119b62d9866c9a930bec6a4460f8d3e183a6accd510645355e022813d036d34f669e855a9aab145c0cc4d5388ce145c2e54d518d3a18e26a7c1290e2d353617880931a61352e09481250d9d352610c825e8cdb119c2e4453f81fa02cc08b453d8a7a128c29f463d8d6a0c8c300c6010c7917d62fa866d0935351e2ed8d458d62189634286249a87072433f86238d56188a08cc0fd023135060bd855a9a7f155c2e58d3d8d021a7634f869c8c231aac3084d3b8d561aa269cc2e9065d34de34b866c9a6b03ec0238d3385ea0422083c0fb012a041a698c0fb020d) (ReplayFast.packedGroup 6 0xcba6a9c093049509760a3825c9a9314cc69f4cfd894233f269fcd670bb50ec62e883b09a73121c2194d339aca08c2697c3e307ed02860508d308f47146c3d146a58b12176230cc6190d4933f62538524852b0c3c14a8d3899c7130c0a14cbd88de0422649c0d707d235cc6f54c01870a190a1f9c43d07e63862208c3e108211c661f6871897e718b430d819897730dcc2fb4b1d899a050a58dc4c11be50c9e2458118839b074c1074115873604520d4c5ab07f9022e0458bb9163a2c6c6008d2f1a662fcc0068c9302b205ac0b78cbd19c633f427581cd064e06a410a4d33811601a45dc4c0181162ee40b3817902e632f46718c93001a2fcc0458bb900b2142c6004d2989d21402690c3810a01345622284948bef0fa46f5408b8bee022c0378ce298830bac19782c3036930b6275838d0a0117de0018bf2848317dc328408b81163004001805b17e5022e04580091a29022e2858cbd01160d6c0038005192630b425d815b1a5e0e1469083e9048237aa324c6490c8d022e00380050006324c6168bf3097634a40458cfd02e2055c6978dff1979022e0a48c4107d2022c3478dea9a530dc4697836d06be34a46cc8d2099170e7c1ed46498c1203fc04743c981260bc423b8d3087870f0c21f83c883b7076c3244c87804e384a642c55d083a1634287864699070a6c1974c818aaa152462f4c7988121632639c67309f531a6251852498b335bc27d4c4b88ee1a7a618c3a51b5930261f480c908592fde0dd820e979b0cb410a469789be101434b4bbd8956153c27d4a5d9c062d5252dc4ed06b1295e23483f8848319046d982408e370c742468118877f11ac1df4719896e37aa367c40918c51aae15b827e8d3f0bb469846998626043234bc6511b2a10ba32ac65518d631140b08c528d2b11dc082469188e20fe422683c08d0b111c24a467d890e044a337ca5714b2115a32bc01d0006195a336c5550a9a322a335c3a71b5919a627285010bca1a0a333c5ef11ed199624381188cb311bc082465780ca01c45de46558caa316c0ae8c4c8cab05940bb8c428ca70754324c4ef02a10d5e27a83568c8713a41ab46358b6634fa045c0d3011509f61b4827c8c630b946ea462f85ca35522e6c4e50a0109ee199827a876716cc1d940a388e2028a09dc4771ab504be2d985cc820304bc09d40f781ee040219cc33106710cfe198833e8c530a0c6a4411181f204421a8c33306a117762da85dc8bb316d42ec46278b66354a2e4c5b30b91172e2d985ca8bb716d42ed44398cd610e230cc66b0cb109ae31a826a8c1b19a432946038d0a195a2fdc6850c0517ce34a8626867b1a7c19e42b58d3e0ad22e8c69f0ca9159e35586288a1f19f434840018d2e000221cc66708710cf63328438856b18bc15a40018be60002135c5fb000109a607d8dfa834300940d0426788de36fa132c3691be909060148dba83a30c446af41b989d6368a0d5c0fb1a6506162dd8566820703ec081410581f6041208ac5bd0a1d044e07e8114821b03f408940558b6e1742011c2e70cd90076011801d00aa090427b803300120e3a02ac02318f204340148c4b004a2fdc00e8c3104820394634817718b2074c02a80b30299008e31880231b1e008c0d5818518d106ae0e88240830b007461880e514b609040028009000630246398bcd07d20dc407f87191bf61b3a0a4c0e50065008e00e8005003a008c62584f504820dfc639835b18120fa438d86430d32197c33740238c1a30c46d38c870482135c09881b9003a0dfc63984af06620d6c52d8a5d18121c6c19e864902ca0584201866918d231641ac86190cee13b427d8c830a863204132814900462fdc134818504d6099c0d582d484cb06ec1ad8241003a0dfc6398c0902c231640b28c6904d20a7410941b984a638440dc860d181106e61298c3106b600741bf8c73048206e4132426983720904618826587d21c6c32186990cbe09a421641b9848230c400e80e504c906ce0d982bb037130c661880cb190a30c26eec41d1ae210c2642c01d190a382a6c6c54309f5104621c82b50822199a642c01d0012000c6428c731be22f32642c01d048200246398b5586e21c6a3f4c4f106a906ae1208543190206ac19582148cdf19bc216471789da0d52326c5070a49043608686319c0a1836002801c882319ac318436b8a9613ea134c403017d043600e800518f204346048ddd04820d9c20284df0c9a1a5c32e842d07d616a4642426582ca31a2086cc79048231a408681d182ca312a086c24106ce302426a8333021a321c27981d11862101c1a886510cfa18346f3841083a3302408680af190d04361208367080a137c32686970cba10b41f48c7300120072057c2731b1900761208b5502f631a4057801f003a31e2057c24116aa059c625817b18d2385462c8a5b015e383427a8d7d1862054413481d317ee03340e88113021a1b8a0e8cb55048205ec6348167189602bc14f8d7c815f2d5406d80af1812074412084f7072e2d5463c836b02ce312c0bd8c691bda106c0718716815f2d541208167189605ec6348e1518b202bc618826d029a074c5fb805f16a902be5aa807f018a090463c84d506662d541b581d108060d44328867d0c1a02c412981671896385462c814d03a602bc5fb41d183a2385462c824116aa059c625817b18d209b46fc814c83a3)) (q (ReplayFast.packedGroup 6 0x6fc2e78e25002226bc4bf83ff07da207c0ff88908b9f173c50ac2bd0596338c506c0110495279e15e82cb09d6338c0a9857b00220a6412549c1930e220e0b485ad13251c860c785070e42220c25e852709ca178429c4883831e1c84377803b1346141c0af816b02ea2a1c52f8ac109de132471884a890a30e543f3479589ca14e2390c72100c300ec07e804f00c11c8601d86ef031e141c15e82cf035e13243908015088611444cb89a309ca36644cd84a9002204f44bf83f907d2220c4c5802910a2266c07d844b08a226cc20a87949107266c07d844b08a2054c0ed858f12fa26cc20a80250f2b101412088c301061e52428c5a502ba264a390c01506b61c5c39085cd13451c861ad872106c61734577472186b6173456e46ef807605e4377882b00751bbe377801506f20dc44cb407980f201ac4e7406180c201ac4db46ef80761bbc3908997002a20ae0b689868e4305e401d46ef807605e40bb84af132605b40b0898713161bbc5aa801112fd1bbe6f689b309a6112c22886411afe36cc33984fb0a9626ac27783f5130610646438359133512c62838db880771bbc553803b152e12c40bd898e89631bbc553803b152e001c0b88a4a807700ec3778aa7089611443908a731bda2acc4158a31083212c41ad836706ae2a7a258c40901fa12c44c7883f80621f9a258c4b102e6292c00a8011153628345dc8d71181120ae225845101fa1e0613680c11c1a105201dc6ef154e03f401d80bb04da1e0201dc6ef154e270401d878194e61c860ad81671496001c4c7403b80762a7c27a86d38896114413ecded08320d6201dca31154e03ec2258451069a13541b38407190e105c3278d7f0f02263c066827d0da60e541a2803b0e411e06004800515362d5450644b1895e12c454d801514951bbe4e086ef13cd1d3625e85008387070c44146ef8dde063c54d8007000a283415e82cf035e270407d844308a20fa41fc874d154636c41d38781107d1d3625e844b08a20e3428084e909ce2a7c559841506be101449946ef831e270416782bd002a06bc3778009131e0e1c0368aa28ddf00244c780130886114437783b71b4a15e624f857907f51bbe55183770381063e16782bd036a063c55589c1142a2a6c004898f0026283406a80151496064407d844b08a205cc0b781591c4e2a9c54b8a731bda37942758ab3083228c40a984090e9a1bbc4288089052e20aa713c009131e00545258013088611441fd817302de2a9c2d58a96942b063c4e08aab08aa03ec2218451066a0eb41e38a150322292c0088a0d07f20fa43c0c0390f012b662668e24942b110c22a8335078e063c4e08aab075a0af416781b5107e279e034898e907f03ec3a3800501fe28320c7c18f13ae01746b689f8838303f43f3418f857a0b3c0da84550886279c71b81c11c72002400283c7107e063c7008ad9071a05b456e418f831e0eb4713805d1ada278a41fc4430012001422a83c70382063c71d83ad1c4e20fc38b8a149c7700241ed8ad980e62b6241fc45508860cd41af83c7107d38e671b82bd059e06d40e08d6d1c5b01744be4e2781f638b20e0c9790012001c00281c1137605b44e985a7137226ec4e382bd08860b2c22889df049e0ffc7134e3780d6279c0bc89d309ca274c15e82cf036a057c0b58175137a26ec4e1815309860a640a14e3582be2a1a719c16b14bd38c616584511bda38940c249e781fa0b3c16289e71c5f013c0f14e2787da08b44144e019c02005400489869c03265c0038a529b3f09b405d49e793ce367c70089871c5605e40a884eb14bd38066cf89e71c5605ac0b6815109d6268a062c01b018a38026cfc9e71c4e26ec0b6815513a6367c4de4e278886115400483c7057a0b3c0da89e7038200247178e2714a538be004816d02aa210c1d68add1b3e29ea716c0ff0e8d279e2218455002a0f1c00382bd059e06d44f3897902be26f40a884eb02f2274a4f3c18f13ce389e1d6884293cf265c0af8a7b02a213ac0bc8adc8383070471389d68383062c0c78a62837b279c0e081bd151d279e22a844b088611444f381bf13f5015e07e80569c5738ac0aa816b131538ae523815f130d38a60b689d29c4f06344dd4241880a090426f473b825a1cea712c243028535ae26384c507ed160e6b5800b1c2115de2bb85830951388e18c848b0172045a710c399072213a41ac410d863202cc0864e1f891602d4089419b891602d408b419783360ab40cb473b824e048439d4e1188f2384270ac093049935965ac8c8902ce313a11acd650469079623c8e1483c3079416181e09c3b02541344e0385e2380a70dc09507f138662378d4c9c2b024c708c2f91a611f9e70887e7023e23da0a7c4f3029d384e0bf81ed0c6138463f385ef024224b2705c5331c0b0c3424185da9c07024c0814dfb88ca172a5f9c17f17e518b66e985ca8c3f07bc6a445658aca087a30dc62d0c360652117c2dd04320a1409c822f0c3e066a6fcc4c9028537d60bf81ef033104be28d8465025d0ece23283b29be70be4083461f8be6187a20dc5a3083537c61478db499070c3c641443785c215ac2e443b19a7e155c21b83b10d0137561478207064536ee29985da9b5b111c1e24da39ab217226b7c2190ad634ca6b3c3231aa2172a0d5c46f0356357e0058d309a670b8469985c89ab7056464d4d55854e) (q (ReplayFast.packedGroup 6 0x1740e681ad1799073602d897880c7017420f81cd01f6015c377805900c6274c57d81ad0776012213ec44b08a203f40578780839b05cc02e841f00c2073400789bb00b2015c4f241cd86f2107c225845100ce03f4428406180ba073413e80610cdd09f64c9827d1345073602e840b026e13240d38011001a050c11081cd103a38044c9897f12f2268c06b8b5510870fa4324481d903a210c02c89d2908705ec41fc0591385102e20589a3131605944c9481d93ea05ec4f44719834e279c24f46d38da6261c4c58157132518ee547815914cd107e31d841f134517e62fc86628ddf27d40b989e48af3069c293440b881615e2369c6d302de058c52346d394ee0564527466f958205cc527406182f6018231dc63b150e056452f463b82ce05cc52345799582059c53b441f9316056c4c3440b82f6058c543427d82e205ec4c34061934605bc52f405d81fa107c3f38061031e00246c7805c831f13ac3a6406181fa107c3f3840b000e01840c7827d06ba15e453f835f001229ea2bcc44b000e102c030818f04fa107c1ae80fd0fce1154221845102ae19bc1af800914a5107e20f80fb01fa00c42f7863e883f03ec07e80310d89102e03080fd0816013c4f4440b80c2016c00189c284fb297c0ab8a86831f063c0b88165148d063e527815b14ed0186225845101fa063c072827d1bda002420c840b00620d5c030440b89d60e1e14f815284fb063c072844b08a20e1c13e8885180109f61c38007031e03f4004827d08160e0c0018d6d0fce0dc44e9805b13e9102e07e883f06da0dc457d427d84fa29ea1c3c5ad031e00c407e87e7001201721aec4bd1a51063e001803b065a063a13eca5302b62b720e0c0fd08162bfc0e0835b04fa2b841c38a6309760d744d3838d07062c2457984d502b605c45458ac5083e28fc643864f1afe17dc0028a1e883f03946cf435d86ba00ac13e838714c607041ca815902d62a2c5558dff00be27e21aec35d070f001c4d3800d00d2275a13ec27d002a298a13ec40b15fe07041c489a7070e09f20e0c41f161215e45708371038115e600a8a63083e2c240048173134d0d3e1b1834e883f102c57f841f134e366457980fd06d21f9a294c1e7041d107e22a8443000600241e383da881735b403289f886bb298c0ac817302de2a2c58481e3158909f60b98b0880af074c02b41e39bca13ac36941bd84da05320c7c0fb01fa1b120c5c46705ce172a03cc6210c75019e27a827c80c31f9c02ec06106e20172030cad506ce2b7202ec35f15dd00ee030800700ba00ec0b689bb00de00ea02ec06713a600ec6b6805d13e9019e03380610076063c16782bd058a12f41c685010946139427581df000e015c0d781bd0a4e0b3c16281df103a07fc0fd85ed10ed019e030818f08aa110c03c80090782062c03381e306ba2bea0f1c061000e019c0f1803a80cf00ec039806686bb13bc28384bd0815019e01d80790316076c03389b683c705b400e418b8316273c01d80fd00ba013c4f9418b80c2001c01d806103c6062c00482cf057a06bc22a84430782210c20f83a706b9107e56e816d14a5062e003841f031509f6706827c883f01cc1aece291375062e4e7818b0039078e16782c500f213ac0f14185800a03b203cc18500760d7403c807300750d764de815513750616003806080f32a0c030803b02aa001c00e406180c20d744cf803b0dde061403c815f02d62a0c38c801c86bb15e41ae440b8a721784292435d86ba0e7c01d86ef00c201e40c782cf057a25e41d38997002a06bc4c38529031626ac2a6884e86bb01840c28455088615e42058987002a0f044cd8015132e0d741c88926881700ec2bc8979030a266c377806100f20b3c15e844b08a204dc0c581af02d238ac4c98de51bda260c20f89b30816212a38cc015072206e22b8cae509b62b2438c8e25163d136e53380111445061601d80610dde061403cc0791345061626d8061031e223425e85071b7213d422a8443059611446be8b1b0b1e0f040c285710a49223626d806108961144344888d1c1a37b420c8e210c85223663f888d007622440ba89c291232234030803b112205d455e489180760184446845508861a241e0889102ea2ada448c3a7007622442a681751591224601d844308a2169c1fb817512960f9c566488d8d12136c4d589970b42169c6be8d85136626bc129840309b23212442c5a50831136e2bc898b00c2267c4bc84db09d2063c01d8455059e0b14221845102ba38ac4c9801500220f044cb897f07f20e9c1f4872103be26ac0df88848e4312f416584510a0e12a42d585a5030915e603080790075136e377803b1c6a268a030c6ef00c200ec4e9806b13450186390803b031e0b3c15e84bd0af206bc0308979111a34844cd89ab09b600544cb82cf058a01744be805703be054c12988910b4226ca448c50106b6101464289af0b5600444c9869312fd22364d58015059e0b1427584e909ce262c0ef8011037e25fc4d9899b132e112c2218451082a0fe41f484051119173e4e389cb13c226e400f83e9048115e60c7857900c2173a40fc16b02ea293a2bcc4bd088611441db8387002615e41a545cf8e4225e40c784bd0076173c29384a3059e0b1440f81e39ada078c0a8481f859e0b140ef80571c59173e4cb89ab097a0b3c162844308a227044f3898b03be) (ReplayFast.packedGroup 6 0x4be172812f1ba609f235bc3131ab91a960b88c9a82a3054413c469396c22d2c0b88b688d1f113c22083f887630f440fc830b0a660ec2343c68718b6356c5bd46878d0e059c0b98c428d0f2d340ad8b5e8a7713bc29d466f82ba2d8a331c2ef013a0104081464b8006001408146498d3618ee69d80aa8c3f185c4ca81771349185e4c88a9902f62aa2304ca9914ea058c4c8415189e6054211dc23b05a90176315805c8c0b11fc12d45f9858210da2efc0b501d9173e2c0809b04990b0e16181b68b2b0c7424684368b1f10f422683c68af301047014577887636b22b8c51702fe065209fc13f0afe093209ec13d012e09322b6c48d086514e66bd851e8a6f00541fe452985fa0bfc3df450f828e0a2464a45078bf21072281ca0d0491139628b884889c31194233878289b70bc408744d9801e0e62267c00b021111560fb82011041110e17e84428897357c084444385f621b210ec21d05a910de028811888170d641c74237846e0b521f9c48d063a177a1a7c537095102f623a80bc84fb146c13e434386320b52050c2f101410b8e28a83d11a7a0b3e28a8dfa85970d0c267414b89520af40a58276858b06cc0db818104250af62c78595095109f601e819884f70bc4698426b8616187a131c44d07e5015e1bc805680330dcc00c426186e2297212dc30b1b7500ee268803a84ab007c1a741e387c6386a0e6c2f11aa502ee24180ba81570c1c05541c188c610da0d5c373083904be172812e814311d40504143804e09ea09dc3130cc9043e07d813a81eb0bb408340c98626066a05ec09f1a6102ee18685d8815711fc352408d85ea06aa031c0b3063209d2030c1190fcd017613182af04c1015e2578c59083900ee2558d8c806b13b429c4021891e17c200cc0d50c2d00060e08001003200d4010803b154e05cc525403b82f238ca01ac01900ba00ec4c789a3001a20aa00cc0190043003401d401980ba00644c7898700ba220a00cc019149616b440f401982de05ac2d68a96800307040008057003201740314019804200642988057034e0b3c1628d6d0a51008602b805d0b4a1b4c2ce80110069006602b805d0032018c2728507097a0af416581a70022050c29387210aee092a00cc057003212f4547863b164605640b181a7002a2b2426d814315ca38941108373163e00842b8405780321154221818f00c2194c02b837d0702078c564816f14ce00341e0871880af0184329805d031e02ec22a80570886112c22889fb003201644ed4061815612f4275818f06b6015c00c844b058a0b2c22880fd00c2069c008800d002a050c0a98719053236c450a83810b3a105413c80bd0186173c02c89e9140627bc4f589e309b21014349406189d6063c02b8019019216940308def1af9018602e80bb00c205bc04689e4819302ac0c780570032017406489e501ea02ec04640f594de13641ad84eb06fa0d645298403190a169c53540c9889602ac275818f06b6006422880fd02de03246be837d06b2100c20c80b71b3e2b4455b84d9190a169c56640c980ba063c05d801902de015c2d68060817703ec0d68049001e0eec1c840ab89d6379a046c0591375018641f89e8803316b400c84eb031e0d6c02e8057089611440308983015e37840a989b31356094c26c808d080610541be8997190a169c4d7408d92fa13ac1ac899b080a37844d584d91336009426f86510a1e16342d3855d135d018600c84eb1bce029c00c805d089611440308d7d1336105c20388e480c3029c16282cb1c11006602e82c508860b2c228898b0032260c030897f019202344c986d304ea03bc0ab8255002a38041fc83e90e0902364c1897f0192262c22582c5059611442d2841904fe26cc12d840901d61c1a030c05d0032260c4c5844b058a0b2c22880110da6169420c827f1366096c20488e4803301744c5806100320044369401980ba03f42d280e31366138404682530026265c00c80bd080616ac64289ae811b03f405d406180ba018400a80638b5a1b4a030c05d12fe265c00c80610b5616744c9898b058a0b2c07e82771366030412b84e108061a4a030c01900ba25fc1f48331131604c425e89af096e107432086470d0e00d42d289b309c21574331856d0bea08b42df85030af2261a01ac05d057a0b2c369824b034e338a00cc05d06b60d7c1ae899a8003070402e80fd00c2018c09b84c9034e00440068e25002a050c1108001003238044d1897f135e12bc1b885f707d2191c3048d950d0e023433189830aba26cc13880bb0182030c6cd40198032286c4e98b0f15ba03541f484b70c922ee200cc16706f226f45048a9314f6107406a88428003070403184c9034e050c11080611c4a005400883fd001a04dc0f4805d08960b14228827d00ae37b432985df08320004055801913ea278c4ff89eb06f200d420e40ab947628d45028a45039a290a00cc01908122c4c5748a2b095e2ee401ac68f0119006607a80fb01fa006409981350d761adc35c86c305c6043c2da861a8033006402c89e0803300641fe80fd0816286c5138a1313720de4269841d07ce321419880350c962014055826a881701644e989df138e07361bc841d004315742fc40018896114420c8e0112fe25e44c1897d13660cc404683e900fe00d401084090c0a1b04000406380c2017420f806300ba073402b897c839b)))) (q (q (ReplayFast.packedGroup 6 0x26c45068161083a26346bf84b10ce60dac4d640218b6e16e40bc8a0f00320354153802104c10686227844107ee1674003834d072a135451289c5066627fc0d08513136205e4558451384aa16dc1f386bd126e144c4c885511435144e257817900ae06ac28986410b4617d42ae8ab484ab26a40bc8aac8343135400381a1163226a40d582550c810686227844107ee1674003834d072a28944e281a10bee193c4d845f793fe114c22085b707ce24dc28585170a2a210450a89288343113c22083f70b3a0d341ca89ff0a7606844d689b113de142e1f38934834327fc2fb8b21007619c46d981a10a1628022fbc4d500ae150c29d85a30bed271630b85dd110227fc2298441002200343478a11078e288c4e24a258b3a0d34003839513fe114c220828102f605dc30b8999141a1774008800d0d1e26041e3897b14470fa41d68928943f27fc27d4a1b895e13ec3398d7f1bd5050e6ec814284ab36cc12a4a15834a0f1a29dc5bd0b7207560ea853a941b26a42ee899091032b1c0bd89a88c9f059c54a45f793fe2b9c58b8b25096a09943278d7f0bee0044512459d942a167450684c30b9a00ac4ff82d1058e06e40ef8a1f1102082450d4a1f805607cc50dc5ad0c11283650683da926724c4299892e8b3b001c2ce85dd1266285626185bd0b762852499c991037226340ae85ad1329167600389a9133212d42ce89330b4226d2499c9b11332130c1a689ff0b7a16ec2248441089e161c1fb841507ce10144998a1589fa12a22cec99913fe00444c085ab0b3a26544da84051925284e2de85b70a4927fe00a800713fe27aa506c4530882177400683c68783114c220800d078128165528161150927fe4ff800714092826544815f155127fe1bc89f913fe005456f451f8a0a150c28f4a0593fe00544cc49ff86e227fa501c98d02c226424ffc9f906e627ee00389a493f3130c2e349b38b7a16e401a459987320d52279c5bd0b7626ca139c5bb0b7213cc1398598896716f42dc84b28b8f16f42dd85c693eb12bc25585dd15c527ce1d6833a8bbb16f42db85dc93df16f42db8543135217760d385dc93d727ac4cc836915ad27ae1af8373133927a61b38aba8eef1cec3bb49e786ce0dc456b4541950a00a457644b389da150219cc4b307ce0e9419c4025804a385a4f2c1611651278e17681028adf0f9c25b856e93c3045c3f349df890e0c4c08b49c38976270a4edc4b9020110b606684070859275e1168c1a93a731bc1f38c64939f1ab434e818a85bb0b7446649cb97060f9c5c7498b85da262a42ac8550a36252a4e3c1270e89269e4d388cc938735d419f49c187ce37724dec4691a5d26ee01889aa8a1335ac29285bd0a1115ee10c872080ab15ec02a49b985060c8a182c30d022102b618280ac89c3117c27045cf860e219a29bc0b71c0d026e04d85810a6e0a942e7466f8cde327c0af8b828cdf05d433749b796ea325c0b18cc0936713d425449af815e105240dc17302b232da02ac2f300a91e9623c80548c3f059c53a46178c3e185a349c2e91b790d0e07e83428c3f187c0ba8179158501ee264852c80eb12fc261824880df01bc03a807100f62caa127c5a9049d08fe09681270ee108de11f82368ae715cc40d87a502b605cc349481b8ae605ec0b286928f4b2d3c0b38c448ae715cc3d2815702de1a4a3d2cca302b22e222b9cc6b189a058c5ab445d840a07cc0fe881a860708040fb87a484bb0c0c12e445b88be117422d894c815b120405681108a6b15cc29a49ab813203ca4d3c2930e69266e12d8d61059d264e6b085ca931f0034008810283c711d40f1498b88ea04224c3c0410122040a037c075165e01bc5bc4983930601c403b8b2c93072f840348b8692ff15ac0448b4492fb039408b4711899a12a22bac3070b1215d4388825c898b13142c249799216224608f87fc8ae311dc04885708eef1ddc092811f0e851dde3bb811b0fbd18f631e80aa911b0b6c14181c11aa236d2442cd45038d220e6e981968eb71efc08d875a81d3000c07448779a6a22c2428c1c112a920fe0ad8bac85bb04e442d41cb963a37e4006801500221c620c4c2dd031208a411181ca8ddf0f7400e406380c6074c086423185ae08c22b8c0430209158e2788562886b111c21b42b58a2e0b9434e82b5086a172a15ac17f05ca16cc30e82b5044615c2272c3c512a2217428c8970878b0f1428a84e4878b1bbc42d42b388e20f1c41f83c484eb132429241c58566085c13a81c4908716446eb483f86820f7a41cc28311cd20ae2b58463010e34ca2bac47f0ae9207e17082ce903b0c4c6aa478192ca222429989608e4302a412f45c789d212a213cc2b904f115f60eb821084bf0c1c2c4825f0155072e31986a70b8d0546059815100c5071e0e582b1038d0d3e2be8573069d14d62be84a8869f14d41a7419985b20662239c47300a91c6623883c7089a0ffa383c2f10d751c1600180f28d77024c35d8e028c330ebc30c83b28ddf146c4a744f989f20f542ad46d387c60d046c3462f85ca080c28b862f0d87374c2e345dd8992149a2bac5890bb9052e10d857f0aea052a0c1c5bd030507660ec8dc8843b16ec10e46c189de054a13ac14504e91aee006824688ab0ecc6e986b88687086c1a141ed88aa07b443a46b9807a146c0cb412f82fe04ba0f6c1f703da20e213ec3130231) (q (ReplayFast.packedGroup 6 0x27fc00389a513321344006897b00ce19aa035c1e70385019e6bf8673177900d6220844f07ee0f9c4a540258032009401a89fb00b327e406a4035804a006401a8af100af16b400c8abb003205d40b18aa1150237fc00689f100b2273201ac02513f200d402b8ac302c62a244fc8da103a6017c4fb4057806a27e40128adf13fe050c58881ab07ce191c6ca85b70b720cb42f8848f01b610c201ac02513f22aa4015861702be019c5444025803201ac0128ad713662b9a012c06b004a00d400389b3135900d600c80d4804b01ac27b8025003227fc015805715ee00d4099814315f21104227839507ee142a099c019026900d601a80190aa22a8429d81671501015e0358025006a27fc2db85b90266050c4d98b2100ae1544557832d0be2036c24789c080af068454884d700ad06866be826f164a134c02b414182f2187a099c06b136605ec565406b804a01ac00384d1006a150c09981411afe05ec55c8b55002228420a0c4d10a8612ac4ff8c72826700d425589ff18e6266401a84ab13fe35fc099406b80d6001c26880350a8612ac4ff81410ce635fc03381a1133204ce4f98132834335fc01a84ab13fe059c53e89f3001a26fa0a1c5bb0b6e0daa0a0c0350956287a035c4d1006a150c255801913fe2b5c62c89ff00d504d60bd8aba80d727cc03540678892113c0334133801a25ea035c00d139900d600c803515ea01ac06ac007133901ae0358af10bba01ee0bc8aa080d71774550800d139a132403d806b133901ee5508c2d150205742d68aba806b27e401a8b0b099217742798aa91512057c4fd40358b7a16e401a807b0bba2b8c58b84d10bba001c4d489ff0b7a16ec4408167151a13d46be83f50e22094c1378a411632022c2048c8480f701ec27984c91b1e0e0c12a407b80f629d40b38007141901ee0b08179000e2632012c01907822bb44fc8afd004a2c0426480ef09e62812012c02515b6006457689f915fa12bc4ff807b157e0354581803b0ce635fc4f989d1034a05dc55240d580f62afc00c8aed13f2035457e407b80322bb44fc8afd00f62c14012818715b612bc4bb89ff0b6205045428d7d1c1a094c1378a39160e157426981331606194c552855109f619c43468c788267134c2ae84af066214142a1803b095a19cc33885d70baa19e46bf849b0d1a147c28e8133026a16341d083ab0b8610446f5414180322bb403d8b05004a2b6c0a089f915fa135c09884af066227fc2de84530b760b4c22484410ac612a458384ed0aba107469b8b0280f7006457689f915fa16ec2db84cd002213cc0d08a8502ca2afa012c01915da27e457e83c113fe00344e8807b160200941c98b04804b2b6c25789f31afe19cc0128abf00762c0c06ac17702ca2a943298a8480f716f42db807a804b2b6c1d680250ad22b6c22085b7089e0fdc1f3894c804b2b6c25789f31afe19cc1d685690882113c2d18b0707ee134c1f384fb0a2e2112010c4af083a141c6bf849918e5006600c802504ca00641e08021004a035457e83a7036a050c58084d513fe004425789f31afe19cc1d68b05088216dc2278a1907fe0fb4422894d0a2e13ea0dac0ef04ea2a920a1c1870042006401280d515fa12bc4ff8b0102862c0c2828543036a27441d6853913e506d601280191602035457e81431606150c282834d078200841d38b05095e135419989ff034a2a940bb8161157e2a146f68b070aba00ec339849b071e1afa0a1c02500322c0401080d515fa12bc26a89ff036a27440d28aa502ee05842a88abf150a37b42778b0707ea050c51c41b5804a006406a8afd0b7a0b4415f85b9006e09040da43a7895e27fc2de85b904ea2a94077800d160227441d689f30c8a19ec1c981870a3e2c0c120c1d5150a059c120439395b2001c55f817b134109d60bc824081ab00641e084c31426130c012802100320d344ff85bd0b762c0425484e709d62c1c2a080d504cb00344e84241800e268206ac4b513e619046d984de804b16f42dc80250f2a008412083a5074e00641e08243001a2762012c025001a2774003806d1359009600c83c100420d3406a89ff004a090c5858549071e24ba121c5bd0b6e09d2120c01907820d344ff838f124d03562de85bb098612a426189ff0b7a16dc2928025001a27641d384fd124d00961d28545128d008600c83c10b7a16dc0108adf098600942928ae2804b008456f801915b616f42dc80d50a8a009206ac01915b60f044a383a9001a2722012c79515cd008600c8adb078227fc26a802113da0094306867701aa2a740778bbd15c503be2de85b70992069c296402180422a7406ac179000e2662010c4d509ee00641a689ff0b72001c4cc8393003e059c70b8a7d0c1a076c0e9867715ce21f4498853313ea13ea00cc59d069a27fc2dd85b7000e0e540108adf134a007c13284cd00221a3c50e8585003203541f4824301de09045618b1502c602bc54442658b3a008456f8007134a27fc58883e7035619043238db31b2a09942168b15147a02bc54481630b462b0a010c4d5000e27fc010899902ce05e453e8a9d0a7617745738ae3007619c46d98265190e2bac0578a36804328942ce834d000e0e542dd85b7138a00841b5c4cd00220686121868f0b0900862ce8007069a0e5426a8a25138a12bc4ff85bb0882113c1fb81a10a2213242ee80110042) (ReplayFast.packedGroup 6 0xf1a085c019158e29940ab8a8c807f006416682bf04920b442298449088216dc22784eb0006063c28081b7098200141fb83c707f6042c0d88ae313b200fc1f38b18807f20a43b1803f115d06c60d881df104e145441741df8a36145c45941b1916a20c428c88d2831b06f40a48019057e11042db82cd089e06344ca89890b42169c4da8249136208a40d884eb031e14044d484c107ee26641f383ad119106c600c8989132a055c4c6418d837a00940a48019031a29440d8837306d229543448a588363006422482c700c237fc0b18a48831b0634260850109d605bc0ac8a78831b1124163816f02b212cc53c8dff00c100960de832102920cbc2d38441089e009426083f7031a2ac42568991153a0f9c1b988aa831b00640d8899502d22622012c5bb0b7a17342d085b70b8e12a4275802509560d5c30484ab05a20b1c27581df031a06c600c816b02ea2942012c2d1058e17340ef85b7065e169c00c85bd057e16e44f581b10a4a149c0d783bb004a0ffc565816914d106c616882c703be006415f81b1099212b4216849907811326456882503fe1042259cab906e62652197c019057e0b341974321837a052400c82bf059a0c84197c5a704910c860a481bd00120b1c15f832f0b4216dc2d384b30b7217c4227844107ee132426684df09b20c8456744df86422ae226cc3e711560d7c6cb8321157513362478019153229345588a9d01ba27040ab835f09b229d2264c44f08820fdc16382bf065e229c16382bf065e2284224844f1b2e105421188a88967169c258c00507f512b600c8a99149a08a45584025804a2a821fdc01907f62944536822b140d0fee5148229045a28421abc4bd0a4d06f600c8a6102922b0c0de816f134906fe0ab8a88837b00cc0a48019057e0b340df81bd012e091a0dfc01914c22b0c1138005143906f6220844f030a038450e800915be0fe41f488b6829300642248441089e16b40de8a61037e26941ab8af1006605240738a3d082e16a41528a1d080e2c441fd822d07d6230a1abc1bd0b5a06fc4d28449089e0d542788353029210620dfc01914c216dc2dc81bf15520cb42f885a3091e2c5406d849b15e212cc224844f06ad126e00f83690d2d06fe00c816b14c106f60de81bf037a12b424d41bd837a133453a84b1132212b60a48009006612b426444b182e612c226ccd8f154113360ad84b08993112416380e513c106f6258815b0b4606f4224844f06ce0dc41bc84c9099a0d5c4ce44cd8066039400484ad895a279a264ca7d001226320dec449058e27840de814909722632258c019149a13240de84b0899300641b8837914aa00244c444b188920b1c4f08149096226220dec449058e01844f081d3037912e600c816702e6292225ac01914c212ce0ac8a88896300640b38a4886af38341ab44ad8892113c6f6835788320d5a255c01905a20afc00781ae893705e400c816d131106fe00c816102da29220c6c019131a26244d689a9037e151c0c6882289331074227844107ee00645248339037e21fa216c44f08820fdc4208339083b05540b5898c8823006453a8a4d02b226421ffc93310f900962278449082a0094552836512550f0600c8a69031a2c5a1d6c55d097215bc34585fd118e145c08043ab8272065a1d4c2d71ba901ee257807a874f07e41858d48874b11f412d43278caa0c9c0b4816d02aa328a193c32702ae1a9213cc1d304f10e4e1508e1484d7145c135436f83fe1a1a13cc27919050dae1768c828673006452a83e714d90cce0b5815502da2da2198cc4518a6057c5a74327992a056c663427585360742137c2eb103909964c98e0484ab0bb419741fb827207ec6294243863a066a120c2cf0a2a1a8c30183ae83eb0b6c6d141d585c235640e0405f80b6017c59941c3966e01a45df41b5890a10520d2c485082d0686189832682870a8434941418636066a09ac36906f20dcc680413386be0d9c5cb413186e22e8a077c31b022d035633789b6817b000c26c408f81fe0344047407b8cd60dbc62c406b81ca02fa033c2e50a2e117c2e5405985da02f202bc1f51a9100ee4da8405133900d64e780aa804b2a842028ab48033005401283cb00b200ac00c89f9006a0e646c7403580b200644fc80350282282201ac03b003227e402c802b004a0f2c1e089ff006a2b7c54484b5074a04c419d864102c62b0c0a18b1113662c3403384dd00ad019e4fb8a8905a20b1c0358b0c80af2b7c25a83310796015c58685050bea157458a84f10b31015e0eb84b2806b016401a816714f900d6012803b0a9e01641e583c1074a059c0bd8a79028600d201dc059005600644fc802507960e6400c89f900b200941e583c1007603bc58581671b1e2a3201dc03b003227e402c8aa9155a059c26484f314e900ee00c89f900b200941e583c102f2090c585401980b200941e583c10032015c578803b15ea03bc03d403b80322b5c02b8af1004a01644ff85bd0b7230c46bf817902ce19cc5508a8103aa00ec57b405780ae0166033801900b1019e00c80d5004a0f2c1e080670266001c4d484c901de13cc501413380ce00941e583c11616003407789d500e62aa2033c00700cd00d601a8a9480cf019c01289ff0b7a16ec4d289ad133213b425484cd136204cc5de86731afe0ce2099c9a509ae134c4c689b50ca637b430b4067804a))) (q (ReplayFast.packedGroup 6 0x18d61dc81b28c3f03cc00983948c33186430f863502ae2d8c1f38b6e8c6b2d6c1f38b508c3f05bc0b18c5107ce311a30cc9d30c3205644e5461999520f9c64f45218a42175a30bc43b088e0f1a306c49d18d1182625084a50a01180e2c784148a9733642a88d230a96349a2a8c5470aa234922fec9e5166105865bc8b6702c22eb22fbc5a1072917d61bc83711729173e2e787da8bbb0e3c00483968baf0bbc6ab45d586020bec3eb435787ae0d5a2e7c04d10e1137e05a848b09bd17361a383948a47087c2528152816f14dc6c780b68a43148c29084a88b8f166c2d1824a8477006411d44ff86020c2c2e744f189fa13fc254416d82da115a191c90311fe070445141a38646068c258c127074b048439e41a38646371c0d1857b0749068e331812102560c8c37183a50bda0e9407a85e7024234d419184b10fea1ee43f987f70f8a068c3f644b186460e942f38121100204843dd87ff0b1a200a1d2c121025a1f6c191c0fd1c4613c417a8d3506460c6c0c085830082198c08184b1002211040db82d519fa087a191c12b0b8e0c8c06485e70e590c8e09585c709e203242c1872b0cc6032469a83230dee1bf42c686f0864703243798059019234d4191871f0b1a1cc2191c0c903821a6c69d83a50e510a1e14383228b8f37042ce84f08b870a1446b44f189e20c6c0cd85b9824e16c609586d089e313c42d5c1270b2304b43b944f19c4603240d085e70096049c09586cb0d8e1b640a381f308fa1b5c12d85331109120e24183d1074d0fbe0c985ed04df16ac2f5819281630fbc058419392be064c2f785b08327064c137820903fa2162137c19304de08244b7426f8b2216c40c984f104de048409387408b23256c27885b10af616c42dc81210b2116e627885b1032609be0f4826e8b63064c102890880bb01743574563841a20720c9c19312bd1506235849107b213ba0c9c1930bde13c40c98909024a15042b8878a8a8304944ae878b0a8234e416d8e19011a02442b18659006e250c45c88e510960b3c14181988a770adc21b43ef8ad20fba0c9c95b024e064c3c5452d813203b20c9c4f10b560c7c0c9857105da15ec1ee85990a76263c296801c8b57256c09689088b3b0bd44c34599854e380c04987048af70a9c0e841939212256c093878b024215ec0c9456f808635e20c9c4f101ea16643de87ad100a0b940bf856f1af20f2401b87c903821a8c310813903251666278859385da083c40e45918f7a34d43f785e7101e20342c6c3cf0a2a0d5a2bdc55f09e1068e1d28d610381050e1068142833b06740d182d48adf1ef43f78e130f59158e28a8517108d157e048804113c513c627887248a83047c3fd44f182521c942a084f08abb0c4417581811bfa0742278c1230f150ab629982ab8a2a0f440fc86350aae0ab41558d42881713c420545418a72077c484425d8432097229cc53912b514ee1e789428a7304ac392452d909604e445c40638436018a0a8c21b02a1149e29e8ce4827f0a9409f45258ad216ba28fc20d05461a4a183c0b5060d041e08382b70335147614181d48a27066c70f850b863601421ffc17f07fd141e05a80930379027e04f82688a0b0c4c24c869e89df009422b44ed87b6099a26fc52f082e164c1aa44d983ee36d2266c46b1b1513262ac867f1c0912f62048405187112ce1f987e689630bd408444ad88c60a146b741e78302079a0aecb8502ba2d92255cc39080a30f2193c5a1064d126621d8116891305740b48b4a885b16ac63044018b220fca1ffc30b1a8d0fc6237858a87a735941e98cb902b22eca1e9c17302b62daa17ccd7d135d096611689c2818f146c30c40b185f21e9203fc07f04b2031c0584299810203da0a5c299029504ce1b4813287830a1c2bd4237888a08da05bc29f016d040625d8100877708b44ed430589060c121d6c01914910d7600c8a58866300644c442b580322982157c019149906260c88188838b0abc0e2426383de0ad20a5c317029508de228826282d7006411b4155866205540b58b6084630a0c10c823086af11f41d3433996ca056c5d1432f82b62632191c21910550c861988b7302b23252158cc1f185608a460641c381a6036c06e8b3c83331a8c35386210c020664158832280bf017c0e140b7816e1002183c489108509de0998b9284e70c6c33241eb83d636d20efc2ed08de357c65e41bd854a03b20c7c119056e04220c6c55f07e216120b6c35509460e720a4c2990cc1042e6a5870b02461dc2030c01902162aea02bc019080610142038a7104e628ba012c18d00ae00940a4818f08920b1c0b8816d02e62a644ca80330fce018421989fc831f00645288449058e063c52687e700c205ec0e98989006610cc0a6418f803205dc528418d8292009402b818d1b1e27a20c6c3670032363c085c17114b1015e0128149007f006402b803f14a1015e00c817102ca292201fc17102b629e2012c149037a06342d384b1031a002416681bd004a06342d082c70292169c01f827700320afc12485bd089211042db85b9089e0fdc0ef88ab118e232c44e83070216144425e835d0a4e105402b88c3114e16241448ad280af17bc46283d308fa015c10688628217113c22083f700320b3415f824908a616dc0c7810a83bf0ce40ef83e7159e055c54a41df9572055c53e418f918e232428a88af0006) (q (ReplayFast.packedGroup 6 0x263c2b8867e874f048403383a68a5f020462544ff8242271a23ac011000e03ca134cd7d0d0d054e04a83e302a609a2222c2fd0f810fe617d89b8869f0ee41fc4307824204b418343498f9a1b8c405430780ce1f6a11fc0670f5507ee14781fa8147019c04d87c680cf019c2f38067063a123421b8067014608fc04a8e1d001e0d3a11fc0a300ce0c1c1a4848f07ba028c1f7823f00620d1c710434f87fa166c1a783f2847f109c11f43ff8b1e361a10fc0b3043d019e033844501920ffa222c0a300ce09bc08385aa82a7025423a800f07f1019e051848f00ce37cc07a85f080cf049c3c783490b5617b405182a700ce1dac0598433088a10ec27f40678f26163405586ad0d3a019c3a3881f02a5019e34e80670f2113fe32280f0869315c409383488567080c15943498b220a9c051848f069111f66d385f6869302641a489bb13560f7c001869088b702641a483fc879f0a142ba427985ae1602051c0a304f2179c22d42798aee028e05183cf04f2164c22dc12d120d0f3e13c80a30ae2116c1e7894088b709e4051857102820fbc04d858308b6256423e88b705c203a4247812d09fe238c05586ad0d3a172c40f885489ff15c442288ff05da263c33f447d84f2028c2c1895684f309e42dc853908420fbc051819b056e112c21e8e23019213fc02a847d0a5e161c2ec86ad0d3a0704096890e8a73160c05144b19a7602ac47540e9886602cc14f843b012203a40824279814609e409684b101920504482883d10f6160c709892484f3028c23b84b103360adc0218108846308c44344251853609e412840a38146049c09685390ee516e60a084b08b1b026c3b04581850618f22bbc24309631084258826e8a730324258c42107ff17b40c9427782560484372409b84ee370404d80979c060a9404b40c1818203b204dc09b04ee088439d80550636066c13784210145060e0c1811680bb0174055427784ee0ba425884cf07de028409583fe896316e413bc221054209dc258831300aa066c6ae80630bce026c29c809313c6025e00180968a7316fc0c985390aee049c3c745778b7e064c033869b1a761084093879b01561db229cc421024e1d2a258c599096109de2cc85ed024e1e420a9c1270ea504d62ea87f2826735f40a984eb072d04c613b8135026604c220ccd9306b1060e2bb800f0c8d052e0c1814a87ff108439143a7824e1cf203ac0750b5d07ae28b82e503d50ace29983fe846b015409087ba812f025c0794055825a015411a886110e2049c2cc8756846b19cc02ac59500aa230429c81a3025a015445285ed032611ec11a848f083222f41d385110b020acc09387650b1a1d7a159c313086a011415945818842049c3b14235846a14e409680550abe229229cc2350a7201542c981270ec114e602a812d114908d611a8055025a179c452441987ae22f211ac12d00aa22942f68055046a015420c812d0ade229223cc0510d31106609586f708321c042c686fc88530c4c12a4235825619ba051c1270f1101562ca8055025a049c21485990f2616642f680a30f1e1dfc2c687908147032411a8581014510a63b9809304f610ec17882a5086e0b0435d4055824e04b402a85ed08510156214812b0d9a1c5423c80550a220d5c38944299b5604ac21486d10a721c74395858d0e5114e669a872b0dda1ca428b835688530ba424786d9014210a429c84cf818e11dc267869e885310a42108732883304ac37f42358f1610843c4422387ae1e3a0f7c5fd02be05e45eb4195838215ac0448234831305fc28b85b3032a088c0c481ee844b0be420c41958b66186c11286c303291bd638386f516b51c3e1968c6c8d570ae4355470b9716033c60f47078e0e056c0b98b6e8e0f32ec0ac8bb48deb31440b38c8c8de31bc437a817102ae32e237acc8902ca313a378ccf718da056c65246cb8de21b2c0b2817b16d51b2e65c8163176517d637a85f50d951bd61b6837506ee2e5a378ccf71716059c65246ef975a0d9c5d046eb853e37da0f7c1ef17e50c6618c89648dd3051c44443198a66222216cc0f11b4e16ba03cc2d900f1054614b831902a1156e14b855a8c7b0c0431e46e3851e0752370c4651acd1b6e1448d668ab7086c38344c98a6607e426442cf9ac2096a132c2650bde1c9a132c70d0e4e099404686e684cb1c9c394870d0e3a099437682db059e1a8c2ff86210a2a082c1e8855b007a1ae40b8819884cb17ac395407980f237d20f5c53304c901e603c81ea8763119428a82ad00b60ec236bc2bb08951b2e6858373175909de09a82768d932dec1b98ccc8d8f1b3438780890de91afe01b86bd8a2e019c352cdd30d2d07fe0ff8d408d2f07fc1d5468d8bda127a33cc0ab11ad031e33c83cf02561a3424783dd03461ca4096803d024e146438686d100b2160c391849f0e562fbc063800b07d2309a346c1a30dd91a2e0ff813918b919fe09c86ee8cf707f41d5467982561c7233bc12102561b82339c12b0de519c624786e88cdf049c364466b82421b6a332c1210dd5198e28c87a28bab205c1d987b08aa3145428c87b2848b154c2a8423b848a08ea265c2ff0ba908de2278236831b132c0c641898b6606220ccc2d90331198617e830105fe1f0a042c085114d07ae16c81ea8cab0bc404e81028ca714cc486464f8452275a323c43b1bb51916004800507f1) (ReplayFast.packedGroup 6 0x7c403c812b0176049c0ef8d3908ba0704446869b11d234ec30288ec80cf07c403c812b0176049c0ef8267079608cc0fa8095123211fc0334233817601e40f8812b03be121c41a84230466133447b42339c2623f2115c11704470adc22541f588de121c29d8d3083e3023405dc05501762222097c05512a604bc42f41c980aa25520e2c0551099062602a88e11c2620ca05dc12b0b7e01e405d831f0be2015417e85710ada377c38d80a7009607dc096888d060e18dc31185670c52161c1f985310392062415589691b12216a0c4c0551292362442440bb80aa04ac2df807902fe17c407a84790176048405586ad0d3a214205dc05511ea23a405d88ee82ff01542f3890a825b0154473412b80f204ac0968d3903be17ac2f2808d10de21e444d845d04f104b602a8889025701e40888d3903be17ac2f2890f03ee259c13c88ea824f0c742438436822301542c18962815b1fb421187e480fb01543fe4079822202b403e812b012a01e42f286591b12198418181270f8609e43db829f0e09049e6c4812d0f62384c09387f2825b17946c482e11006181435a860109b2049c0e2407980aa025418f82e10a521efc40881f71b1238743d78211006e05fc28b862f00f208ac5058188825704443dd80ad00fa044409585e5025a07c20e2c1c503ea1fcc70987b083eb18141d886ad04c61ea20e2c7b51c261fda096c6370c7234ec34e81c110161814404412b80aa14a440387bf0ad6118c0fb828f03e9049e04a80430cb1044608f80ac8163015405840f980aa013444440ad815a17bc43880ad0bde03e4056807d05c21f842f287e308fe04ac4cd87d881f302b42f780ad00fa179407c821108ba013409340f9921a34d46c48481044224442df83b104b6358419140ad80aa01f405687df0f7e204407a85e7100e205405dc1c108fe0b3a056c05500fa02b443a80f50bce223c44c81c10d3634ec055886d06d6157c10740ad80aa02b407a890a815b0154026848100fa0b8405d81050bce0a9c08881c10d36184469d80ad01f223d412d88f081f30c3c1b581e901f1044602a812d12d903e602a830901f216cc34d86a70c2234ec3118111014e0714319817f10b6096c42f40bb80aa01f4026848105c204142f38d350446070434d8611015a02ec47a88f11336238205dcd350175088e02a896912da266c4a440bb80aa0dac0f4830f054e179c184804d09020b842b5846303821a6c35086111a76188c2f98111014e071411180811a6608cc20480bb12e6254c0b882e284470a9c07640c780aa258a04dc055112101f6063888b00fa031c173822308fe047c40b85330136176a111c07d018e088c2f289668447015408f8812818f031c2f581a380aa2222063c5eb00aa01f4063847f023e204404d825a818f015403e811f0bc22052058c139106501f605885ef00aa02c403e8d35018e11fc2f689711026225c42e804d056501f605885ef00aa02c407a80c708fe16d42f6895112e2204c44b896b08c214cc0fc83d101f20c3402683e11c0a132469f86ad0d620cf42fd8625074601f40b381c6825b01544b482b310a502c606380b1025734d422e82110ba6014c29e848f0b9e2fe2058c0c7016217ac48740b180aa11fc2da87df123a240443a891b01f20c346f98e11025607e41e8891301021ab43598d4907c2118432d84390a220e84058412b80aa382c48d412780a614f40d48bf8824301544b2410580aa242a063c055018e17b44b185e912cd031e02a890b121e178c4884055825a015204dc6b50c0207c202ac12700aa16c402a857703461114095809b0b7e08fc0c9842100b21c8a04dc12b0ce2026c0638d351af21afc12e409b8136147c09040c78ce219dc2df80c70326041440f84210d3609dc69d898b015600dc35e825d03a20a7438141a3888a15dc02a812b0ade14e4379872907621c72082c4cf0cc9019e41b891504d621ca02ac0670aea15ec2ba857705fe088c1d280550a3a160403385bf0346064c2c781050eb21d541538219050a097e12f80a70a59041628e858f074a01542c080670b7e068c0c983cf05be23a405585890d5e18ac08242df80ce0e940a6845f0b7e068c0c9805508f61474170822106260bac1d8853303f2096c1ab84270d5a1ac4288869d0bfe17242ac856909ee0a9c40e85af05be03f43b48767086a11c41a0803f078e15940cf43cf8f320f3c3b6458f874a1636028810c88f302cc23c45818b7e019c0d18421032515d62bb877300ce36242df81a30aea064a2bbc5770f221604095872a8b03019c6c481a307de10844ab45778bda111622287728aeb1084483423f819208fa29cc4cf0e5914763c984cf825a049c2f384cf0ee513fe100820b0f61133e09685e7088b36ac17fc59d00cd031e06381a300cd0b9e17f84448137019c04d812182421b7212ec0670cd50416142825c810f00340088104810b1b1c04280838106021c3ba40f78d3a183c173818b01ee144401b8c408353194c4884099813226ac1a381a90b99123e329887081d702d407541f185ae07c46f843f98f9e14743fc43cf8a660b7e10c83ce80bb162402e4063852e018a0cac2df03290f5e2318d6e874f13fc6db430785ae0fe211fc2ed099d067600c819c846b08d443240678242019c11f40a38a3200f434b40678242019c3ff83a7060e028c1eb82ed091e))))) (q (q (q (ReplayFast.packedGroup 6 0x1543b7434f80aa227a1a4c05511c10d1e02a88dc867b0154479433780aa23d2191c05512910c5e02a896a861b01544b6430b80aa24e2184c0550e850c1e02a87f0860701543e9430180aa20b217fc05511610bf602a86fa85cf015446742e380aa2342170c0550e110b7e02a873885af015439a42cf80aa1b52159c0550e6d0ac602a88328557015442e427980aa1eba13bc05510b509ae02a885284c701543a7425d80aa1df212dc0550f05090602a8796847f01544a7423380aa1e72118c05512d108b602a88f084470154393420180aa204a0ffc055102907ee02a897283ef01544a941f580aa25d20f6c05510bd07ae02a893c83c705c40b28c5083bb32ec646815719f1075602b840702e228ca0e6ca3d080e2bc20e0c46f1a9a026a0d8c0550ede049446d419980aa1e84092891e82a7015440a811b0f4104d602a875a825f11bc13d412b80aa215c410860510bd044602a8960820f169463140e980aa1e3205dc06707de066c15b80431979026e2b8806707de054c2ce809b012a229448781c10d46188447e8835007a146c33d409b812a17ac082409780ce026c1f7409580ce0fbc04b846f012a026e111819a812b167403383ef012e121423785eb0b16179404d84cd016e025408f84ff023e132c09583f90f8d02561f180948137167403383ef012e11bc2f5858b0bca0f6c04d811f0f8e13fc400880306021b8c3fc409b80ce0fbc1a381e2812f167403383ef0136050405d81071c46160c04b40c187c6191205dc05503d902b602a892c8147015444b881312e225d42418950812f031c02a88891176255444688e680cf025c05185ef0ae202b405d812f014611bc36b811f0f8e13b4048803101e608542d6806681772294056c0a30bde02b204ac46f012a0d3c70e40ad8ae202b42d480bb012a387400783fc8177028c05685ad08de04bc36b821500ce021c14085eb01d2179405d8135018207ec08841358146179407485eb03d502ee10a80bb0269019e0338403090e0c6c08b84ed12fa10640718395001e196205dc0bb099608140cc4135893e04d44924111899623a410581d5023e1f42060c4cb039a12c431b40ad814617ac0748403025e07d427680c1022206c416b81dd03f623a43f3811f07aa1e9c05681f70fa107760ee81fb823e13fc13c41b18362070434d8d3b0156235421188d8818302540604111814607d4276812f0bd6179423781fb010e085408841fb91f6249448c8923107a24141ea82e103ef0cdc01e824083eb00c404880f283d7244448786791ac207020eec11f0fa907361d4811f102d070619181c1103e24520d8c8f90846245a0ccc11f069104d6491883d120a145434540e981d2387414f80950e0903a62b880e8825f0234051412b823e2002074c0a308de019c14f808d0dae17ac074847f062e34e42f2840301f6013c04382151c5e077429886a90a1a1a0c6dc83e50b0a16f422b849102560c042ed86ad0d6a1a7430083a9023e04d2095c49f025e0244095412f825e08fc0e0869b1a7638143f085510fb104be490883b0a32240a095c0f30562195c116822719f5044608f81fb0f6903a60518d390bca200c08f89108177206408f89248147015445d805501d2019c05d82ed062203d4088898f01460a9c2f3825503d204ac09784771af21a7c01b808103120a1411783d70a2e25a20c4c05511de23a40e085170d4904be02a81e90b7e127c272813908aa1c3c14288e082570154170883310a6217c2b5846303e1028e05d806705da04444c78311054e17b405182548223019c2bd80ba81d3019c05d82ed01ea09d41b5898f03d204442f380e9025615c402a813908aa16fc1e2849f0fe2252402a81390ad60704648869b0d46166c308862101161ae41d5840912a6016c182412b80aa09d442641118176019c176827506d6263c2f680a38ae2015442e813912e2254424f84e5007a0f44051870f17a2187434081ff00062d6205dc12b020a04442b880550b3a04bc4a28055107202ea097c0550b7e1394170885b10662124105828305f61b82095c0e9024d02ee100851b007a06641d9406780ce02ec70c8861017617bc09580bb1c32019c097847f03120234133845d079615c418585bf036235244178e131165062605d8e1900ce062408f87c683133864452412f8176179470c8067118104ae05d8e1900ce17ac45f40bb80aa019c05d823503ca0f246a68897110e10ec22c812b0f7e10cc2cc85790b2a21b443a88211132162422182db0a3611fc4c985d882570154050888f1a9a11641e488871c0600dc0f28897023e21d42f38899112a14541e8855b10da02ac35685d10d3a0ebc1f385c48177019c05d859900f102ee05d812702560a941e485791a9a10ec22c859503d6041409785690bf20732097c2db03ee04bc0c481f18c9217220f5c05503ca258a095c06700f102ee033812b0bda179c23c855b00aa03d43e588d1118a233c4668463076207ac05d412b80ce049c219843b1a9a01e2093c05512f102ee43b882c80f3015445d406780f202ec69c81df00ce049c2f2808d08ba07d404a8873112609e4435412780ce02ec03c81df1a7204ac2b585e503821a6c3508d3b0be607d4040823110ce02ac43d4067817601e40ef8d39024e07c4033823308ba07d404a895904f2238a11fc8550a2e1454422423380ce) (ReplayFast.packedGroup 6 0x99417e82e10a2e35e401b80aa807b07a407a803d00960b9c19e8139050a2f1c055856f079d02ae142813903d208bc3878081093e0ef434f404b81ea00f428b807902720624117852f009500f601b803d1af2278c1d782ff06460d2404084ac812300040588021041a07a405580cf01ea019c2b7819301a200dc04889e281a3127c1e780d105ce04e45e880030dd50346025813900f1012e22a804a819f0cac0878264815700d400080b101560acc16782fd0a2e062c01c86a481570cb408480b300bf06140784035800202c41968021041a0c440f482d705ba22f41d98455047e00d4116856f074e033c08680b30a22073c0eb8251030604542cd85a1057a0b2c1ef403587660a1401a80f508ee08c434f808107ad00d610c83b304660e9c0ca814104620fbc2f3825f03f50006058832d0042083401a82d707660b9400083cf079208cc1d380390282018c1f7822d00be179c0fd405f88ce02ac0f886ad0ad2183c14c824c80030ecc05882d7065a0084106800100be08b42f380d103f608cc1d3818b02821a6c31d83ee806b02c4196802101f600d208cc30302360d5a01ac223006a145c06340358bce000402f80c7025a00d4084410385ca172c3138463048100d60a083ef024200d407440fb81620cb4010820d01f6017c11180d1879235341c98067079e127c21e843b0b4e166c0c982250de102c609180a1005603a2050c11d00f9022613c811b04c5017e18882e90436052c1244021865a08340108df9001a338c0088007163a0cac4c7805f016209dc11988bd007202840448231039611cc1e740b1963a001c0088ce3026e02c428b83c504c60c040e5826b032a15ac4bf808902f630a2058c0b10bda0aaa058c0070022338c00685ed05ce0f3c1d581cb00720c5c04480a197862f040bd8b2680bf0834010800719c600346fc86cb03a6017a010c00d0041012e17283cf0646065c231862c804300842f680d1041a0c440f4804b014203ec70189e31af2099411d811d02fa09e41008631060d028609b81e9074e028413183ab0a2e001c02f404b85d2083400a8019026e0c440f4804b039e35b411d82d5020608f431f83a70142098c1d583090a2e0b9422a825b0e32090423185cb0d3618440de85e7014e0c140a940a18162046c13c8517040100862f680d105d2083400a83110056028400680fd00320f0c1ef835b0c2e04640e781d303ae087411d82d5022a001c11e871909e207240108bd71662058c5f1402183a600840bd816717a500860038021165907260e98019000e1b2c07e81cf05aa08f411d81d700d207240108b8d167a150c07f823283932d045cb8bb501fe0fb41204021800e074c27b81650d9603f41108019039e074c0eb823b05aa001c11e8b6d16de2ce45b18543004102861e78049000e02820d0c3070236096a084c0e901b3046c03e40b1823609e4058820081a30ba4008800d02060834288813703d217b406781c501d200e40cb86210d46189c06340cf84ee0ecc11980b18072220c0c5406f8e8e145c3c340598ea2198c3c2402d859a0064123402b8bce077c03782ed00560104081802d019215bc13280590b06388c19b81f5061a0a1c04e82e2815307dc0f68e1303e901be037802b03be15bc2c180a9019209941e7849f07ba109c61380cf175d01be0ef856f0b0602a400583cf093e0282016c0a9005603242b782650b06077c016806f065a0f3c24f80d1001602861ee8427014201a45f7406f85da00b4225843d085200ac2b783130916045c2c18e2303be0bb41e7849f0b5a263c17c83d2805b15bc0ef8041005a0f74037402d805a077c10681a28153001400189e281432ccc0388bae805b00ac0d0804b0b0615bc0ef83a9018e0ab4088402b83be0fbc0338223005a0fbc01581df014204b2016c02d0626077c21b848d024102861e084250392028403c402d80560c4c176802d03a20104215402d80560fbc03381df05da02a4325832d0162088c096812107821624146802d00f22e44390859b042e140a058c02b07de019c05f8dde815300ac18982ed085210ac3258429054610a4140802b07de019c0ef85e70b5a003411180a903da0b8c0fd802d027208245a640a981620d3c18088bd015201740a2836e81630f0447482b10162080c6b4402b80560c4c08b843b1aee002c282402b85da192c015827d087635dc020856f0d1a15bc0ef802b04fa10ec6bb804101b217b41e740d9805615bc0ef83ef00ce099406d83dd166e01945d7402b87de019c2b7826503be160c01589e30082000c14e83cf093e034638580d901a22d0a015c29d05da002c015865503be15bc025858301f60424220855d0bce0fbc0338005085e09944c1829307ca0b9c17f8235055a0b8a015c42f00160fbc033856f04ca10c401580d9130510c60ef856f0b0610bc24f83cf084e0bb43258bae885f15bc0ef83dc8857040c0848de90931109e6e28110848b09142a5854d0aaa34b21f0c6c919be0f8466640d781ae09821ddc3eb0776184c1d2442186e235cc5aa405580aa1e0218cc05506310fe602a86e884cb015413243f380aa126a1f2c055134d0f8602a89c085bb015416e43c580aa0f121e7c05509c9098602a8260878f015439743b380aa25c21d7c05512a10eae02a879e875301544a243a580aa10aa1d1c055085d0e8602a843086af)) (q (ReplayFast.packedGroup 6 0x9e0fa838d18b60e0c62b84d503f619046d981ff03ca053c0138029185e09b462141e5880a101c0f28c6283ff07d41c18c5703fe100c20380bf817e30ba0ffc1f5071231541f7800518061b4c1e341fb83ea0e3462d838918aa2d540fbc005180507d60fb81f518ad07e62d08c6283ef001460181f7006600246cb8403018631540958c5a83ef07d41a98c5683eb04640048c5483e3024c03d41ed9c1e1a1a0f5c5a518b507a62cf8c6083570f9c0d581519ae205420f2c271185d077e1f98c6283b700dc0098c54815712ac20380aa83b30b7c08e81fe80830a9c02040e585de0b12020c04101ca076c0ec873c83b70394020811b0345076608f87728343046c0d041d7984603fc5f341cb8eea047c39f41c9839204cc08c8d0c8393341c03e8d18838f31ec08c8c748363047c08d877283471f6c092873c834304943ee4199999a046466840e7826a3322020c04101ce0742072c04101ca121c08b831b00a219f2042cc990232325a020c2a7020a062418f808501160f24020804c832f33b408c8cf283070d6c27d417f86b60e8a0bec35b1bd5054e1ad833a82a30d6c1d0414f86b60d4201bc373006d052e1b88036805f00bc01b4149879a00da0a3c3d5006d05161bb80368287108c01b413b86d200da09ac367006d04ce1b2803682630d8c01b412786c200da08cc35f006d04561bc803682170dd401b40938cda065a045c31f013500b615f802c80f3179403c407d86da00da03cc17f01260c74200807d0bce066c38d808b00f2025609482648117179c04540799c4601e40ed8111041634d4021857d0d2a001400882a90641024e2f386df02fe01f42f38095011501e60be807880fb17942f38093011609ec23b8105023e04a4132818300f9024e2f285e70116024c0a5810480eb15fc03a40a98ef2046c3f040a3880e101461b4089986a102466a403d825200f2026c04d02160a84044810304a90226026810b05420224049827b08b20bc402a82c1062a0c44125856902220f3c03e80a30b8a068c34d80a91a76382a085c04d024e022602a80670a26064a026c18b00aa0a84044810b0342013470981ca82171adc081cbf70001022602a80890556032435b80010376179c42783cf022903de5bc8b7b0a922dfa068c4f5090a0d62056c451089a1034207827e814f17d41cc80368107030c0414081802a06ca03cc2e105060bf2035c39701a200da02ec131006d015602a805c80cb04a4111405d8bda370a02ac2f30b6e017402a82970686043405981c900a1015602e805500ca000435b406583ca062a02ac05502220fbc0f281bb03f217b40d885e1033214cc2c482130a4e079408882a5036207e40dd814f0a1e041202ec1e5021101560f2810903ca01540288e1e80ab06ec0a08777054201360008693026900de01b87e7015a01546a784df01620f6c05d804c80ab353c18f826f00ce0136092877a804300840268de504da383409980d1015a121405882f8809b03940198e0d1bca1772010cd851bca09b40a280a70502013402a839700d601740328055009a09b403c8dbf07de1104010813b065202fc18980fd04da0a842918d91029900866df846b08da121c29582671bca0e5c136810b0186168c2d486c107ea053424e860d04e60d2c0e9854b004209141f084050a92334a03ccde500aa0e5c02687e680d7379402a8397009a09b436080af0965019603285e502210176185834700ba07aa032cde500aa0e5c026826d028a029c140893b11be017449f405584da01aa026cde504da01ac0684023809a019402682eb0ac604b4026814d0bce008c175828500f2051c153805503ad01e6000881c8047008c03c406584ea1632011c04d01920fbc35b80010046040c088404d8abe0422011c55f02860a8417586ad0d621a7431285ff0bce17b40888149029a05441608313064a04d408c815303e6051c2998023038e166c2e38065009a32740408557061208042e080f682a3050c0a4814d0d6217fc31286ad0d3a0a846ae81d9000207a408885ed0abe179c0a182a1004603241f7853d00aa04b4090858907f232fa011c11902a6051c29981c700ca01342ac8309040213dc2928022829304442af85e70d6218940a182a105d60c3c641815103d200040a9853303b205240a280f9038d07662cd813c83af14f4653413980f204e40e241d18006196201ac77f0ee61e3c3c8876b05b60bec1038034839f336c13240f981f201f20e5c3ab023608020e4c2c903b106f666184071865022e6d482430eed008604580210a8e151466e41a99b260d520cbcc8118b506561d682af02be0cc20c5c10503130494074418380ce141c13740859c06026a041c08501061d720bec28b05220d3a0a5c1291b52136c132412b87d2108208ac12b139e1d22081c6050bce048207dc0fb1966056463d40fb82e6059c62440f5803a206c41f8b6681a303441bb837506ca2e8a068c6ef06f20da468b40cf81ba032c61d40b1887a3452055c4bd19e90246654815b03b9012e15b82c2807b123c0d4887a807310fc34240378cce02b201ac51508ca1b6a010cce50aa634aa000c5ed034608340e280b1065a00841068001006a024401b80c700f207a401e803901d100f628b82e50d2e187431086810d4613e46d785cb0c4e040c12e856909c20d5c1a083fd010208ba01bc03d0566) (q (ReplayFast.packedGroup 6 0x114c169844f089211042a0826500320b442db805901a602ec00580a50a1206dc09180db01510166000845305a6113c224854104ca069400c82d10b7616dc1c18389000a1a3c02c80c7098a000c0d780010252048c04183fb0bde1d72041c32d010602ca063c01905a2000c0db40598b6e127c063812300b1031e0698a208177036c4c040b38892113c50b80dd1422168c20a8a2d080a0fba054c5b700b2127c4d4405d872a0172046c08d0001028e6e7826481430cc419789a4811717bc000406580ca037c66440858b5a0156042801b00aa0c82042c15502ea122203bc5ad01aa019403b817502be04c4650407782320572032c0df006e2dda02ac15702de2d7a029c1c502ae0212010c11519a10006050822300aa014c000802101d10006000836a8043014c01080d880a701542f680550bce048402980e900aa022c063807700ca0422045c0a900a901de08886270d3618ec096405380ee015408880010056179c15382550622014c07c853d06322fe2032c0c90325015608280a1063e01542f880650ba6041c04d818880ab0284111805501160622050c0a10252048c0ef80e8804703744ca40018bde000408885ed0056040c0118d3504ca179c051811d03b20ec410040a3823a0c1a04ec4c70c9901e603c81e303b9025e08a810b16f102465bd814519ad02260a2813300fa2e4a031c00919cd01460288afb022a267a028c1450216268a010c04d00a200846d440518042388c04d818a804300ac0748123029e008c010829500c6083a010c02b01d2048c711814f021a0a6c011807701660fbc02881bb000203c423a8139004101e60488c6e80cb01e42f8404d80ca0132043c1bd0b46028c044406580ca02ec032810f00ca010c01482f1031d0196032804d08de025a032c04d00ca02740974065839e00ac03681cf009a076c032846f010e099401581e503520aa413682150d0d079602680650b5a06a20edc46f090e08aa0d4c1cf03da076a0c7c1e5009a196465e82b70576121c237818f00a2013423781cf010e07b400d801300ca06a42d381e88353073c02681ed00ca07ac0d4805c83db00ac10a41eb809a01940e7802b072a0f64028821504ca10640ed8e23055107a66cc85ad03b609941ec80130396071411486f883b703740ed41e584ce0132032c00503a101360ef81cf0056013403241cf811a00ac2ce8d35039d077e015810483b7036c5b941498efe049447e4147828e05244a341cb83962e7408c8ba8839704ec01b8d06838b330408c8cc2836306c45ca813b19fd06c601b8119174106860d081ca834b124c27741a38b5a03c20cccd0502762e6a0bdc17b026a04545d24195890a35f417c81a482f72ecc09d8d1c82a7054c5cc814b1765054e01b81151a2101be0378ba502322e62037c0370276340a02cc0590e921464037414f8bde088a08fc195083a1042083c72d0bca088a073c2651a6a1b1206fc13b02322dd2066c1990296039a062c0c517f6052c5ff40c5823204d45fe40bf817e2fac08c8be6817f04d40a58be48153008c0e2409b80ce0fba013c0a9023e009a026c09b07920132049c1b1034501fe09a81191a2501ee10481f303fa208a014c02900ef082408840298bde00a2038c119173d01b610281fd106900a610282091219009e0928744803f007c5bc813b199d007e099814516ed006e0138b4d0052314c00d817b18b5006e0148c53004e2d3400f8c2f003603342d08c630d9e0fcc62b807102fe0e0432e801d0c1601fc601806d03c901c601380bf169900a60138b4d005204542d68c5a8053007c6178027169a00a462b80cd00e2009c0148c57003e30bc03b81ed0d9d01de0138b4d00ee300c0148c57003e30bc066817f0cba182c04980c480ef00a462b8027169a007c61780cd00f6316c08a807706f631542578167188613d406f86cf02fe197c6bf8153073e0e1c13240df80f6316c0138b4d003e30bc066802918ae045403b837b18aa06ac0f4407780ee0072049c25304d101de0138077169901ee0138b4d03b600a462b8027169a007c61780cd00e30df462a81ab085900a60138b4d003e30bc00d80cd0276101c1f9817f18c619746d9814f09aa07aa00fc027169a00a406f801f18a500a60138b4d03be315c03d8c5b07e607e200fc027169a077c62b801f0126315401b807b18b6379462184e3020e053c32880710051041e0ef8c5700f6316c202810683bf009c5a6809318aa00dc03d8c5b070201dc00e409380f6316c0138b4d012602fe09d8d9718ad024e03d8c5b004e2d341be8c570126310c0b18c53020e009c5a680db07e5024e03d8c5b06fa315c0138b4d00e202bc0ef407b804e2d3427b868702f602bc0388c5318c638341f98c5680e335a4013c02700062f12013c02700e20072014cd9502fd0086004802700f6314c0498c2f0042310c2018029017e315c26e8a5b18bd02fe0138403003a07d462a8003178a00a462b838514b607c462d402980f600a4629409383ea101c62b838506fe1b3c0138403081501ee0138403003a07d405f8c57070a0dfc52d8c5b18aa317c04980d709a201ec60181e580162f1205fc281080e30bc2028c63015e0c9a013c1f5071a316c0138c530712315406b81f6804f07d4020802707b2099400280be804f010401383dc817f034c60140298082100c20381e5017d) (ReplayFast.packedGroup 6 0xae02b803507a2048c0af802b0f1d015e01a80c104ca0f4408e87fe806b00d4045812c806b0c7c01a8103012900d64a3831f0069009e1e580c10196015c0558107004d03061e5810701821dfc08d87ea81830f440604107820e026a0b6c0cb012505a60458dca82c70ce45a9415f825224320adc6e70e19054e09181290ee5045e0e980f08227044c2858116829f003c06ac01301a9051e5a08135167d0516108845d027904560a28115006e2b720a2c9a30296265a06ec21503ce084a037c02f028e05ec2d68b8b01ba051c0378145001e004c5998b4301aa2f6a0a2c147028a01ba0a3c147066a365c0a941479b1e053c6cb8146829f053c68884e902b6363c65785010986056463b415b829e365c5d9414f822a2e6427b8d8f028f00541e9412b82562eac09a8bb6825704ec08a8d1e804304ac09d802082572ddc09a8b7a80fb01f408c8198816704ac059413d805a333401b8b7a82672e4c2028b9e80a3365c0448353004a0f8c05d8050811336941a58009093a0d540354071811206c2011c02300c3022c10a859d0125008e2d685a70046018404582150b3a061c10983db00e213ac25280fd08660c6c0a08117027a09bc0ad821f033a1014031c14104de116c1cf8063016318640a7406381c200ee0a189070076065c0318c6704b2306201dc28f05122272011c08b00e213ac27384a50162008c13785a70b5a084c10a813301fa02ac065831b007e045c09e815b028e087c01d819d003a055c2028cb08267139c0588023026501f60cc8037174d01c603e80710b5a056e0048145802603ca03ec4e700e20514275803316e216b45c88157002a2d72038c07d07b6139c0a28071006604e404d85a701160fbc0a1845b029f241c0a4c1250f1101c60388baa828b13ac273813b196a058c2d68cf48267026c049407d8292139c03e8133028a34240048baa8293139c68d813b02322ec40048d0e827302ec07c80ed811603b2095c139023233aa076c0ed011e0d3420d818481db04ac0764139869a049c0a7412b81c2041c06a804307b502ce0598cf081db02d404940c18f1e046c3ff40278116009c01ac3d10291009e0968027024a10cc01a40b38296339a047c0090166010420180c30062000c0038005016e177c047813901da03040958c648273306460b849702963072060c40301da13dc0608d7d0256056c64f40ed82d2339c24b8cea811f010400280ed0bbe000c06a8031016e001c00480b30186023c6be8413092e04e40b6815f02e2035468981d7195a095c3b5416d82e2055c609413981aa05d409c8c050296302a09cc16d01fe04e20bacbcf02962f220b6cc4704c2313209cc13902ca31d209cc14b07d2323c12b876c811f001400180d5006202dc00380090166023c6f1813902da301c5e58c4907d203fc3b682570b4231f20b6c031000a02dc0478de302da055c608416d8082002405980310006001c00280b70bbe023c6f1813902d303540afc3e90116068209ccc7102ae32aa047c005000600c400380090806030c047814b02e231c2047cd01038e30945f5822707d2023c303865f074903066738cf102563062059c0b3018104c609c810b026104e609c813300fa340209cc1391a1505760ae8119029630920aecc23026a30820aacc17023230620a7c13519cd04e608c8d16826304d40a58cfe825f0fa40d04051816601440b6412d91fa0f44486410f87c6043a090c08b012500ee090813300750486674811919dd04460b48177038d00060ed8000821f295c00040d181a20002086cd81000104261df8000820f0fc4000410583a20002058c0b1000100e601c80008207070400040f9899a0002078c273000103a64de800081bf277c00040db8b16000206ccd390001035632c800081a719a400040cb9b7e0002064c52b0001031e6c180008177121400040b388d20002055c487000102a61ec8000810717ac0004079892a000203ac49300010186248800080b311bc000405788da000201fc46b000100ee03e8ce6805b04540a58b74804706d400040198882112c011802d000211241698453089e0694020829f018616f42dd84f10b52168c000844905a6114c22781a5003200ec1bd8d7d0dea02840d584b915bd00ee224844f082a0fbc041803b02e612e402b835c805b0004011844905a6114c2278441034a16f42dd803f09e201641c183890d1e0fdc070859b082e0fbc0e6802d015501662dd85bd09e2006403080590ae5018607885bb0b7a13c400c85af015e15ca02cc61f09ea14d201fc001004611241698453089e069400c85bd0b760b34278803f01e201646d385af00c201d4279857280c316ec2de84f1003216dc2c2849d06b21bac6be857280b303cc009805c807f000422482d308a6113c0d285bb0b7a13c42f7802300320b1c1c1838900b216bc030826f0a6e066c0ca803f00f22b7c1f381a080c302a4030803f015e0752054c2b51586073405781be80b31124227859b082a0fbc02c808395e2101458a40598892113c20a83ef018600140168a1104c22ae2016c061007e05c402b402380b2008c04180050059020e011805900320b34002824e8047000422982d3089e150413280d3017602a401180cb130a020c2d689a481070004198844f02b6020c4c640a98002114c169844f0a82036c132408384da06546f440598002)))) (q (q (ReplayFast.packedGroup 6 0xca006c04100650026004805d001a001c0e3400d82620334045800902ba09bc0a1800d0232101c61f840500fe0a0409b80af00b50036680804b038e12ec00686151b3a322c19f400d844e04040c38214801301740a5813502e2001c6384003804a002400180a9068a009a004c00d011600240ad80090073022c0a9401f80ba085402340098012000c012803900ba0ee41db808b003e011a01cc08b007234d410a403980060134045800d004a00e406985010e9a1304037807d00ca151c6e8403989d601dc2758015010900260458009003f023410a400980060094014801e80070024012800d0006014c1c7800d0065000e02980390005014e054803280730e2c01940038006043422380f9006500360128039009e02a4029838f001a13c2029c0150071013e01c8025000e005402e84c30372140403b802300b9012e003805c8073022c02980550272026c01c8de301b2024a01cc055007200a4065403980aa014c0128039015200ec011874c807702a4004808b042608540c081870272026c13780df00820e7c025804f0006175c1ff85a700c2050c01d81550f1203fc5ef406181b2022c030812505121daa030c5c3114900ee06c80df0082022c08c803a809702a4069808b042a0374001804a807300240458215018206b401c810c80ab0384029808b004a02a402a806104de02dc6f180a9014a01da030c053015216840128055034601840998067011616b42d3809301b2378c03b8213042a008c08c8187030214840314061827600dc638816f02b2339c6f28caa80ab16b405484c10a0213ac011805480a70094029806100d60ee402e40618006014e012802f0272026c029808b015200fc0b6405b80c202ca029c025005e037c020803500b602cc098804f02220f2c029804500c301840b881651892049c6234061838e055c6598119195900be03580a900ba0edc036802f00c101b602e808b008d00be017805d00d60edc054808b008a011e0408020808b022c08b8212805f01ac054805d076e01bc0458573012a04ec09a8b5716620ccc0c88021042a0b1417782f7005e10142d1812a805f01ac0548095027604d45ab8047083e01741da80c3007e064c05d818d0dea0eec0098146804b00941a28025005e02a401c80c6805f0094039802f008a022c001807b042a01b4343407381160094022802f042a01cc03dc0d101f101ce24b8084808f028425c84b4808b011c022808b00e302ac049404581f20092017c025005e02a4274837d098612a4006c39b001a0432017c007004a02a41a280a6805b023c019402586a600bc0168071004a01c4017802d008901c60768032808b00a409e402f805a363c321849709d214042618085097e0112016c6890e2e00b4017801506a6363c004841f0ae60ee41db83b5007e02ec5e6804b065a037416282b9057e115c0568573002601c402780eb055101c62b982ef05460b12017c353007e036a016c02d076e003c00a8d8f00121a1c07a807303dd00b60048d8f0e2e01c401780150d0e0ccc0168b5680e3005400783b50012363c08f803f083e06cc038835303c202ec22b840f01de013a038c07b0d0d00b6016810b02f20582016c0970121009e1c88070803701a45ee4011819613dc00880a7004e00540b9801a8023009c07480d701960dec016809d09ee032c06b802d004e030c0b382610022303a04ec167192d009e06b80cb004e00b66be84f51b0a0e1c6fb40278196030c06b802d01d2009c04e8b7504c22cec27b8010813b13dc1bd8b7901ee153c5be80830139009e065802d01f6009c5bc40fb819603a406b80c309ee0dec5ba84af04c22cec07d818309a6135c5c08b5f1afa165c6c240fb8cea36540bf84031b0a0046008868681d300b406583db012d00b606580e9005a035c6c784f7002a032c34340e981960d14016c4f7005a02a405340d7819613dc02e80d7002a1a1a06bc0cb09ee017406b8537029a0504045814f0125035e06584f700ba0054045826f09ee032c00d868702e62ddc2038405169202bc5c040cb80a60f2c06b80cb007e009a06bc053079603a2029c03100a6035c09c83530012033206bc04100a6037c1ed800901ad014e06f808b0082014c13781390bbe002408780fb020a0e341ed41058116041c665812f182903ee09c802680a7010406f803501f6050c03380df0116014c06c81a10b4e0ff2029cde30806300402080fb000e014c00d40fb880630041c680fb199e10142d08cdc81f70e3401380e1807e032c07440d79996335c66280d71829037e07080de81cb039410a40e9820e048206fc0410309031601380bf807e01e202dc0c500b602fa01ec0df1bbe03bc01e40e78116241a002c0050209006615f801880a3029c028806a8103020403640b1894a0d52052c0fb01ce0294022c5a101d203ec05d808b0b5a084c10a8d351b2e024c08b80450c06069c05840a581f6009607380e9004a045402e808b0426085469a8109014a050404940a5842a34d4109818101761b14077831b0172029402282a902d6005a084c7e90b5d039e2d3811500ba363c041808b0b52084c10a85730022043c0e180f30ac2039c18d819c81f704e401940c180720422052c239014901fe03f8d090296347a04ac0fb02c5015e0388643014d00d600480f280572f6459a816717e1009e015802704c9) (q (ReplayFast.packedGroup 4 0xdec2d483e0802f03f4021831b1ac6067400b80bd0032067a00bc01706f603d2002c0210116012410a8011003500060008005007b013401c4005800204740458dcc80030004045800502d2009e0108092800b013400f80fd000a0994017835306b200c425184fd01e60b640098237004e006403a839d08ad001600f808b01f20d4c05a815a8003007c045805f0002044c3624001803e017c045805900f2000469a80f9004a00f46e580ef000a36640a2403d823a373400f853f007a033a000c2650252047400087da8097007c13283db005e032404480568087007c1e580c48037006c5bd40378086027a017c0b500bd00b60d580368043022c081401f811602ec00f809b00e1007e00f80ab1b9d007e0558dca802b2eec2028ba8801b004466b40038b5a00b4001800d00d5000e006802101160f6c001802d0b5a017400f802d0b5a017400a83db077200ba00fc0f1004a1b12001c3db005a16b402e8015005a16b402e83b9076e00bc001801f0942129c02582c503a6014417a86c5012a0af4355812b01721014137405181ca0aa2010c02d0b5a022c010404b876e18d2010c21300520082016c353005a02c4025402d817602fc2d6834d005a0142025c00307b5011e1f384b702f9009e06f80a6804b0ee406a400980ba0034059800901be) (ReplayFast.packedGroup 3 0x2f940168bec801f2fd40168be8800b11f402f4003803e000404582810052000c077841b0426021c1374003800a010401480210006000404580b501c609bc00880450132168c2d485ad072a003c00b801500320fac0a480e680332cfc2028b46802f01a4015840517d6059c5ea40118082030c00885a3000216b45bd8cd107e63382002c04d003e000c07c803904c9000600f800502260002006c15304c9000600f8001000603e40064005803e000400180f9000a0036006808b014500360458026800b007c000800301f2010c045803d04ca00a405a80e300820a9452d8d8506b2129427e821f000a005c1098011001a))) (q (ReplayFast.packedGroup 2 0x14000808b006200a406580df005e09bc10a8045006a001c00480230a021d3425f813f001600ec1ed400b87fa010c0e4801d0c9e050c45b4005800603cc0618001000a012c009805d0c12013a002c00301e6022c017826f01860004009800b00ba00142d3800f026600541f38151008d003e034800f080a) (q (ReplayFast.packedGroup 1 0x6000808b0006001401e815b003e099407c803f00f2020c012805d0b4e136c01b81cb0e561c8c2b586f8800b007c045804d006603e400640038006) (ReplayFast.packedGroup 0 0x8b0002009c0458dcf02d1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19989 : (runProg 6 (evenMask 217) (s19989,get4 s19989 0) p19989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h44 h66 h72 h80 h84 h103 h108 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s19989 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z5290 u39 39) u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u8 Z1215 8),Z6160,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2188 u108 108),Z7165,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3339⟩,⟨⟨Z459,(R Z5547 u120 120),Z459,Z459⟩,⟨Z1413,Z6416,Z1413,Z1413⟩,⟨(R u45 Z2395 45),Z7541,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3827⟩,⟨⟨Z696,Z5720,Z696,Z696⟩,⟨(R u29 Z1557 29),Z6612,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7735,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z4990⟩,⟨⟨(R u93 Z1070 93),Z5964,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,Z6827,Z1850,Z1850⟩,(R u124 Z2988 124),Z5158⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5426,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1307,Z6216,Z1307,Z1307⟩,⟨(R u44 Z2243 44),Z7248,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3531⟩,⟨⟨Z504,Z5598,Z504,Z504⟩,⟨Z1451,Z6460,Z1451,Z1451⟩,⟨(R u113 Z2508 113),Z7579,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3876⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5748 u120 120),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u16 Z1623 16),Z6692,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2770,Z7789,Z2770,Z2770⟩,Z5023⟩,⟨⟨Z1125,Z6000,Z1125,Z1125⟩,⟨Z1930,Z6848,Z1930,Z1930⟩,(R u128 (R u124 Z3083 124) 128),Z5186⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5466,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1345,Z6276,Z1345,Z1345⟩,⟨(R u109 Z2316 109),Z7390,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3632⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z5631 u39 39) u103 103),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u93 Z1489 93),Z6510,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2551 113),Z7633,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4649⟩,⟨⟨(R u66 Z928 66),(R (R Z5789 u39 39) u103 103),(R u66 Z928 66),(R u66 Z928 66)⟩,⟨Z1749,Z6758,Z1749,Z1749⟩,(R Z2839 u103 103),Z5067⟩,⟨⟨Z1158,Z6054,Z1158,Z1158⟩,⟨Z1972,Z6906,Z1972,Z1972⟩,Z3175,Z5233⟩⟩,⟨⟨⟨(R u8 Z359 8),(R (R Z5513 u39 39) u103 103),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1384,Z6380,Z1384,Z1384⟩,⟨(R u45 Z2334 45),Z7509,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3729⟩,⟨⟨Z593,Z5675,Z593,Z593⟩,⟨(R u29 Z1507 29),Z6550,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2590 49),Z7676,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4928⟩,⟨⟨(R u20 Z996 20),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1821,Z6807,Z1821,Z1821⟩,(R u113 Z2928 113),(R (R Z5119 u39 39) u103 103)⟩,⟨⟨Z1197,Z6094,Z1197,Z1197⟩,⟨(R u45 Z2084 45),Z6984,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u128 (R u124 Z3291 124) 128),(R Z5264 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z5294 u120 120),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z6182,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R u44 Z2199 44),Z7207,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3417⟩,⟨⟨Z478,(R (R Z5561 u39 39) u103 103),Z478,Z478⟩,⟨(R u20 Z1418 20),Z6428,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2420 109),Z7552,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3848⟩,⟨⟨(R Z721 u80 80),(R (R Z5726 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),Z6654,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2713 113),Z7739,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4997⟩,⟨⟨Z1101,Z5976,Z1101,Z1101⟩,⟨Z1857,Z6833,Z1857,Z1857⟩,Z3018,(R (R Z5165 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5436,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,Z6224,Z1322,Z1322⟩,⟨(R u44 Z2249 44),Z7280,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3572⟩,⟨⟨Z522,Z5602,Z522,Z522⟩,⟨(R Z1460 u84 84),Z6472,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7585,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3880⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z5754,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u128 Z1645 128),Z6718,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2783 u120 120),Z7810,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R (R Z5032 u39 39) u103 103) u120 120)⟩,⟨⟨Z1135,Z6012,Z1135,Z1135⟩,⟨Z1940,Z6853,Z1940,Z1940⟩,(R u128 (R u124 Z3091 124) 128),Z5213⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5476,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1355,Z6352,Z1355,Z1355⟩,⟨(R u109 Z2320 109),Z7492,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3639⟩,⟨⟨(R u44 Z569 44),Z5636,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1493 93),Z6518,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2555 113),Z7643,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4908⟩,⟨⟨Z962,Z5797,Z962,Z962⟩,⟨(R u66 Z1756 66),Z6767,(R u66 Z1756 66),(R u66 Z1756 66)⟩,Z2846,(R (R Z5094 u39 39) u103 103)⟩,⟨⟨Z1172,Z6064,Z1172,Z1172⟩,⟨Z1976,Z6949,Z1976,Z1976⟩,(R Z3181 u64 64),Z5241⟩⟩,⟨⟨⟨(R u16 (R u8 Z364 8) 16),(R (R Z5524 u39 39) u103 103),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1391,Z6388,Z1391,Z1391⟩,⟨(R u109 Z2356 109),Z7514,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3756⟩,⟨⟨(R Z612 u80 80),(R (R (R Z5683 u39 39) u103 103) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),Z6562,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2604 113),Z7689,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4933 u120 120)⟩,⟨⟨(R u20 Z1000 20),(R Z5843 u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u44 Z1827 44),Z6812,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2946,Z5129⟩,⟨⟨Z1201,Z6126,Z1201,Z1201⟩,⟨(R u44 Z2151 44),Z6999,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u128 Z3300 128),Z5271⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z5303 u120 120),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6192,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2232,Z7218,Z2232,Z2232⟩,Z3460⟩,⟨⟨(R u66 Z496 66),(R Z5568 u120 120),(R u66 Z496 66),(R u66 Z496 66)⟩,⟨Z1425,Z6436,Z1425,Z1425⟩,⟨(R u128 Z2469 128),Z7558,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3855⟩,⟨⟨Z750,(R (R Z5731 u39 39) u103 103),Z750,Z750⟩,⟨(R u93 Z1581 93),Z6664,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2734,Z7754,Z2734,Z2734⟩,Z5007⟩,⟨⟨Z1114,Z5984,Z1114,Z1114⟩,⟨(R Z1866 u108 108),Z6837,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u124 Z3031 124),(R (R Z5170 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u66 Z182 66),Z5441,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1330,Z6246,Z1330,Z1330⟩,⟨(R (R u44 Z2268 44) u60 60),Z7312,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3595⟩,⟨⟨Z536,Z5620,Z536,Z536⟩,⟨(R u29 Z1474 29),Z6484,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2526 49),Z7597,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3884⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5767 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6725,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2787,(R Z5038 u120 120)⟩,⟨⟨Z1143,Z6020,Z1143,Z1143⟩,⟨Z1948,Z6861,Z1948,Z1948⟩,Z3105,(R Z5218 u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),Z5488,(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103)⟩,⟨Z1359,Z6360,Z1359,Z1359⟩,⟨(R u109 Z2324 109),Z7498,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3647⟩,⟨⟨(R u16 Z577 16),Z5646,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1497 93),Z6526,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2576 49),Z7654,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z4913 u39 39) u103 103)⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u84 84),Z5809,(R (R (R Z985 u67 67) u81 81) u84 84),(R (R (R Z985 u67 67) u81 81) u84 84)⟩,⟨Z1789,Z6796,Z1789,Z1789⟩,Z2853,(R Z5098 u120 120)⟩,⟨⟨Z1179,Z6072,Z1179,Z1179⟩,⟨(R u8 Z2046 8),Z6954,(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z3209,Z5251⟩⟩,⟨⟨⟨(R u16 (R u8 Z368 8) 16),(R (R Z5534 u39 39) u103 103),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1396,Z6396,Z1396,Z1396⟩,⟨(R u109 Z2360 109),Z7522,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3793⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5698 u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),Z6580,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2615 113),Z7699,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4966⟩,⟨⟨(R u20 Z1004 20),(R Z5864 u120 120),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u44 Z1832 44),Z6816,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u124 Z2973 124),Z5138⟩,⟨⟨(R u20 Z1206 20),Z6136,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2170,Z7025,Z2170,Z2170⟩,(R u128 (R Z3314 u120 120) 128),Z5280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5312,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),Z6204,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2238 u108 108),Z7239,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3505⟩,⟨⟨(R u66 Z500 66),Z5580,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u124 Z1443 124),Z6452,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2496 49),Z7569,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3868⟩,⟨⟨(R Z774 u80 80),Z5737,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),Z6680,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2750,Z7773,Z2750,Z2750⟩,Z5014⟩,⟨⟨Z1119,Z5992,Z1119,Z1119⟩,⟨(R Z1870 u108 108),Z6843,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3051,(R Z5174 u120 120)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5459,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1336,Z6264,Z1336,Z1336⟩,⟨(R u45 Z2312 45),Z7344,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3615⟩,⟨⟨Z557,(R (R Z5626 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1485 93),Z6496,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2531 49),Z7618,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4229⟩,⟨⟨(R u20 Z894 20),Z5774,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1733,Z6751,Z1733,Z1733⟩,(R (R Z2834 u103 103) u120 120),Z5050⟩,⟨⟨Z1147,Z6034,Z1147,Z1147⟩,⟨Z1963,Z6876,Z1963,Z1963⟩,(R u109 (R u93 Z3147 93) 109),Z5226⟩⟩,⟨⟨⟨(R u8 Z354 8),(R Z5495 u120 120),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1370,Z6368,Z1370,Z1370⟩,⟨Z2329,Z7504,Z2329,Z2329⟩,Z3677⟩,⟨⟨(R u16 Z582 16),Z5656,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1502 29),Z6538,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2586 49),Z7662,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4920⟩,⟨⟨(R u20 Z992 20),(R (R Z5822 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z6801,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R Z2865 u64 64),Z5108⟩,⟨⟨Z1186,Z6084,Z1186,Z1186⟩,⟨Z2067,Z6969,Z2067,Z2067⟩,(R Z3234 u64 64),Z5259⟩⟩,⟨⟨⟨(R u8 Z372 8),Z5540,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1409,Z6408,Z1409,Z1409⟩,⟨(R u109 Z2365 109),Z7531,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3811⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5715,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1536 93),Z6592,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u20 Z2647 20),Z7720,(R u20 Z2647 20),(R u20 Z2647 20)⟩,(R (R Z4983 u39 39) u103 103)⟩,⟨⟨(R u20 Z1008 20),Z5954,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u44 Z1838 44),Z6821,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u124 Z2984 124),(R Z5144 u120 120)⟩,⟨⟨(R u8 Z1211 8),Z6150,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2184 u108 108),Z7114,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3326,(R (R Z5285 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z5291 u39 39) u103 103),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u8 Z1217 8),Z6162,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2189,Z7203,Z2189,Z2189⟩,Z3395⟩,⟨⟨Z471,(R (R Z5551 u39 39) u103 103),Z471,Z471⟩,⟨Z1414,Z6418,Z1414,Z1414⟩,⟨(R u45 Z2398 45),Z7542,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3829⟩,⟨⟨(R Z718 u80 80),Z5723,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),Z6616,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2681,Z7736,Z2681,Z2681⟩,(R (R Z4994 u39 39) u103 103)⟩,⟨⟨(R u93 Z1083 93),Z5966,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,Z6829,Z1851,Z1851⟩,Z2990,Z5160⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5427 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1309,Z6218,Z1309,Z1309⟩,⟨(R u44 Z2244 44),Z7251,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3536⟩,⟨⟨(R u66 Z505 66),Z5599,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u124 Z1452 124),Z6462,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2511 113),Z7582,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3877⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z5749 u120 120),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R Z1628 u64 64),Z6694,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2779,Z7803,Z2779,Z2779⟩,(R (R Z5029 u39 39) u103 103)⟩,⟨⟨Z1132,Z6006,Z1132,Z1132⟩,⟨Z1934,Z6850,Z1934,Z1934⟩,(R u128 (R u124 Z3085 124) 128),(R Z5188 u120 120)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R Z5473 u39 39) u103 103),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1348,Z6282,Z1348,Z1348⟩,⟨(R u109 Z2317 109),Z7489,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3633⟩,⟨⟨Z565,Z5632,Z565,Z565⟩,⟨(R u93 Z1490 93),Z6512,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2552 113),Z7634,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4689⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5790 u39 39) u103 103),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1750,Z6759,Z1750,Z1750⟩,Z2841,Z5068⟩,⟨⟨Z1167,Z6058,Z1167,Z1167⟩,⟨Z1973,Z6911,Z1973,Z1973⟩,Z3176,Z5234⟩⟩,⟨⟨⟨(R u8 Z360 8),Z5514,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1385,Z6382,Z1385,Z1385⟩,⟨(R u45 Z2335 45),Z7510,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3730⟩,⟨⟨Z594,(R (R Z5680 u39 39) u103 103),Z594,Z594⟩,⟨(R u29 Z1508 29),Z6552,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2591 49),Z7680,(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4929 u39 39) u103 103)⟩,⟨⟨(R u20 Z997 20),(R (R Z5830 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1822,Z6808,Z1822,Z1822⟩,(R u113 Z2933 113),Z5120⟩,⟨⟨Z1198,Z6102,Z1198,Z1198⟩,⟨(R u109 Z2110 109),Z6986,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u128 Z3293 128),Z5267⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5297,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u8 Z1221 8),Z6185,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2209,Z7209,Z2209,Z2209⟩,Z3422⟩,⟨⟨(R Z481 u2 2),(R (R Z5564 u39 39) u103 103),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1419,Z6430,Z1419,Z1419⟩,⟨(R u109 Z2421 109),Z7553,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3849⟩,⟨⟨Z722,(R (R Z5727 u39 39) u103 103),Z722,Z722⟩,⟨(R u29 Z1568 29),Z6656,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2714 113),Z7742,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z5002⟩,⟨⟨Z1107,Z5978,Z1107,Z1107⟩,⟨Z1860,Z6834,Z1860,Z1860⟩,(R Z3021 u60 60),(R (R Z5166 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,Z5437,Z141,Z141⟩,⟨Z1323,Z6226,Z1323,Z1323⟩,⟨(R (R u44 Z2265 44) u60 60),Z7284,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3575⟩,⟨⟨Z524,Z5610,Z524,Z524⟩,⟨(R u29 Z1468 29),Z6474,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2523 49),Z7588,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3881⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z5762 u39 39) u103 103),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u128 Z1647 128),Z6719,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R Z2784 u120 120),Z7813,(R Z2784 u120 120),(R Z2784 u120 120)⟩,(R (R Z5034 u39 39) u103 103)⟩,⟨⟨Z1136,Z6014,Z1136,Z1136⟩,⟨Z1941,Z6854,Z1941,Z1941⟩,(R u124 Z3093 124),(R (R Z5214 u39 39) u103 103)⟩⟩,⟨⟨⟨Z300,(R (R Z5482 u39 39) u103 103),Z300,Z300⟩,⟨Z1356,Z6354,Z1356,Z1356⟩,⟨(R u109 Z2321 109),Z7493,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3641⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z5637,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 Z1494 93),Z6520,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2556 113),Z7644,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4909⟩,⟨⟨Z980,(R Z5798 u120 120),Z980,Z980⟩,⟨(R Z1759 u97 97),Z6793,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2847,Z5095⟩,⟨⟨Z1173,Z6066,Z1173,Z1173⟩,⟨Z2030,Z6950,Z2030,Z2030⟩,(R Z3182 u64 64),Z5242⟩⟩,⟨⟨⟨(R u8 Z365 8),Z5525,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1392,Z6390,Z1392,Z1392⟩,⟨(R u109 Z2357 109),Z7516,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3763⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5685 u39 39) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z6564,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2605 113),Z7691,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4936⟩,⟨⟨(R u20 Z1001 20),Z5845,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1828,Z6813,Z1828,Z1828⟩,Z2965,(R (R Z5130 u39 39) u103 103)⟩,⟨⟨Z1203,Z6130,Z1203,Z1203⟩,⟨(R u44 Z2152 44),Z7003,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u128 (R u124 Z3302 124) 128),(R (R Z5277 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5305,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z6194,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2235,Z7221,Z2235,Z2235⟩,Z3489⟩,⟨⟨Z497,Z5571,Z497,Z497⟩,⟨(R u20 Z1427 20),Z6438,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u128 Z2475 128),Z7559,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3856⟩,⟨⟨(R Z771 u80 80),Z5733,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),Z6666,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2736,Z7757,Z2736,Z2736⟩,(R Z5008 u120 120)⟩,⟨⟨Z1116,Z5986,Z1116,Z1116⟩,⟨Z1867,Z6839,Z1867,Z1867⟩,(R u124 Z3033 124),(R (R Z5171 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u84 84),Z5449,(R (R (R Z192 u67 67) u72 72) u84 84),(R (R (R Z192 u67 67) u72 72) u84 84)⟩,⟨Z1332,Z6252,Z1332,Z1332⟩,⟨(R u45 Z2299 45),Z7332,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3596⟩,⟨⟨Z544,(R Z5621 u120 120),Z544,Z544⟩,⟨(R u29 Z1477 29),Z6486,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2527 49),Z7599,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5768,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6726,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2796,Z5041⟩,⟨⟨Z1144,Z6022,Z1144,Z1144⟩,⟨Z1950,Z6869,Z1950,Z1950⟩,(R u45 (R u29 Z3115 29) 45),Z5220⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5489,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1360,Z6362,Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z7501,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3649⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R Z5648 u120 120),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1498 93),Z6528,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2577 49),Z7656,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4915⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u84 84),Z5810,(R (R (R Z986 u67 67) u81 81) u84 84),(R (R (R Z986 u67 67) u81 81) u84 84)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z6797,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,Z2856,Z5100⟩,⟨⟨Z1180,Z6078,Z1180,Z1180⟩,⟨Z2047,Z6960,Z2047,Z2047⟩,Z3211,Z5253⟩⟩,⟨⟨⟨(R u8 Z369 8),Z5535,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1406,Z6402,Z1406,Z1406⟩,⟨(R u109 Z2361 109),Z7523,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3794⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5700,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1533 93),Z6582,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2616 113),Z7702,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4971 u39 39) u103 103)⟩,⟨⟨(R u20 Z1005 20),(R Z5865 u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u44 Z1833 44),Z6818,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u124 Z2975 124),(R (R Z5140 u39 39) u103 103)⟩,⟨⟨(R u20 (R u8 Z1207 8) 20),Z6138,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z2172,Z7029,Z2172,Z2172⟩,Z3317,(R Z5281 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5420,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),Z6210,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2239 u108 108),Z7240,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3527⟩,⟨⟨Z501,Z5586,Z501,Z501⟩,⟨Z1445,Z6454,Z1445,Z1445⟩,⟨(R u49 Z2505 49),Z7572,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3873⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z5743 u120 120),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1593 93),Z6682,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2754,Z7774,Z2754,Z2754⟩,Z5015⟩,⟨⟨Z1121,Z5994,Z1121,Z1121⟩,⟨(R u109 Z1905 109),Z6844,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u128 (R u124 Z3079 124) 128),Z5177⟩⟩,⟨⟨⟨(R u8 Z262 8),Z5462,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1341,Z6270,Z1341,Z1341⟩,⟨(R u109 Z2313 109),Z7349,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3617⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z5627 u39 39) u103 103),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u93 Z1486 93),Z6500,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2532 49),Z7620,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4345⟩,⟨⟨(R Z908 u2 2),(R Z5775 u120 120),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R Z1735 u2 2),Z6752,(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R Z2835 u120 120),Z5062⟩,⟨⟨Z1148,Z6046,Z1148,Z1148⟩,⟨Z1966,Z6881,Z1966,Z1966⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z5227 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u16 (R u8 Z355 8) 16),(R Z5499 u120 120),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1380,Z6370,Z1380,Z1380⟩,⟨(R u45 Z2330 45),Z7506,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3708⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z5658,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u29 Z1504 29),Z6540,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2587 49),Z7663,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4922⟩,⟨⟨(R u20 Z993 20),(R (R Z5823 u39 39) u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1818,Z6803,Z1818,Z1818⟩,(R Z2866 u64 64),Z5110⟩,⟨⟨Z1193,Z6086,Z1193,Z1193⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6974,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R Z3235 u64 64),(R (R Z5260 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u16 (R u8 Z373 8) 16),Z5541,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1410,Z6410,Z1410,Z1410⟩,⟨(R u45 Z2383 45),Z7533,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3813⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5716,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z6606,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2649 u60 60),Z7724,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z4986⟩,⟨⟨(R u20 Z1009 20),Z5956,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1845,Z6823,Z1845,Z1845⟩,(R u124 Z2985 124),(R (R Z5149 u39 39) u103 103)⟩,⟨⟨(R u20 Z1212 20),Z6154,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2185 u108 108),Z7128,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3327,(R (R Z5286 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5292,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z6170,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u44 Z2197 44),Z7205,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3412⟩,⟨⟨Z472,Z5552,Z472,Z472⟩,⟨(R u20 Z1415 20),Z6420,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2409 109),Z7543,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3830⟩,⟨⟨(R Z719 u80 80),Z5724,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),Z6620,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2682 49),Z7737,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4995⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5968,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1854,Z6830,Z1854,Z1854⟩,Z2997,(R Z5161 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5433,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1311,Z6220,Z1311,Z1311⟩,⟨(R u44 Z2246 44),Z7259,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3540⟩,⟨⟨(R Z508 u73 73),(R (R Z5600 u39 39) u103 103),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u124 Z1455 124),Z6464,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2512 113),Z7583,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3878⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z5752,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u128 Z1641 128),Z6696,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R Z2781 u120 120),Z7804,(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R Z5030 u39 39) u103 103)⟩,⟨⟨Z1133,Z6008,Z1133,Z1133⟩,⟨Z1936,Z6851,Z1936,Z1936⟩,(R u124 Z3087 124),Z5208⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5474,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1350,Z6286,Z1350,Z1350⟩,⟨(R u109 Z2318 109),Z7490,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3635⟩,⟨⟨Z567,Z5633,Z567,Z567⟩,⟨(R u93 Z1491 93),Z6514,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2553 113),Z7635,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4904⟩,⟨⟨Z936,(R (R Z5791 u39 39) u103 103),Z936,Z936⟩,⟨(R u66 Z1751 66),Z6761,(R u66 Z1751 66),(R u66 Z1751 66)⟩,Z2843,(R Z5069 u120 120)⟩,⟨⟨Z1169,Z6060,Z1169,Z1169⟩,⟨Z1974,Z6947,Z1974,Z1974⟩,(R Z3179 u64 64),Z5238⟩⟩,⟨⟨⟨(R u16 (R u8 Z362 8) 16),Z5516,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1388,Z6384,Z1388,Z1388⟩,⟨(R u45 Z2337 45),Z7512,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3735⟩,⟨⟨Z599,(R (R Z5681 u39 39) u103 103),Z599,Z599⟩,⟨(R u29 Z1509 29),Z6554,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2602 113),Z7683,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4930⟩,⟨⟨(R u20 Z998 20),(R (R Z5831 u39 39) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u44 Z1823 44),Z6809,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u113 Z2934 113),Z5125⟩,⟨⟨Z1199,Z6114,Z1199,Z1199⟩,⟨(R (R Z2133 u73 73) u97 97),Z6992,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u128 (R u124 Z3296 124) 128),Z5268⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z5299 u120 120),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1229,Z6186,Z1229,Z1229⟩,⟨Z2229,Z7210,Z2229,Z2229⟩,Z3427⟩,⟨⟨(R Z483 u2 2),Z5566,(R Z483 u2 2),(R Z483 u2 2)⟩,⟨(R u20 Z1421 20),Z6432,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2424 109),Z7554,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3850⟩,⟨⟨(R u16 Z729 16),(R (R (R Z5728 u39 39) u103 103) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1569 29),Z6660,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2719 113),Z7745,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z5004 u39 39) u103 103)⟩,⟨⟨Z1108,Z5980,Z1108,Z1108⟩,⟨Z1863,Z6835,Z1863,Z1863⟩,(R Z3023 u60 60),(R (R Z5167 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z5438,(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1327,Z6228,Z1327,Z1327⟩,⟨(R (R u44 Z2266 44) u60 60),Z7285,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3589⟩,⟨⟨Z531,(R Z5613 u120 120),Z531,Z531⟩,⟨(R u29 Z1470 29),Z6476,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2524 49),Z7591,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3882⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5763 u39 39) u103 103),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u128 Z1650 128),Z6720,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2785,Z7833,Z2785,Z2785⟩,(R (R Z5035 u39 39) u103 103)⟩,⟨⟨Z1137,Z6016,Z1137,Z1137⟩,⟨Z1943,Z6857,Z1943,Z1943⟩,(R u128 (R u124 Z3096 124) 128),Z5216⟩⟩,⟨⟨⟨(R u8 Z308 8),(R (R Z5483 u39 39) u103 103),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1357,Z6356,Z1357,Z1357⟩,⟨(R u109 Z2322 109),Z7495,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3642⟩,⟨⟨(R u44 Z574 44),(R Z5643 u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1495 93),Z6522,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2557 113),Z7646,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4910⟩,⟨⟨(R (R (R Z983 u67 67) u81 81) u84 84),Z5800,(R (R (R Z983 u67 67) u81 81) u84 84),(R (R (R Z983 u67 67) u81 81) u84 84)⟩,⟨Z1765,Z6794,Z1765,Z1765⟩,Z2850,Z5096⟩,⟨⟨Z1175,Z6068,Z1175,Z1175⟩,⟨(R u8 Z2043 8),Z6951,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z3183,Z5246⟩⟩,⟨⟨⟨(R u8 Z366 8),Z5527,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1394,Z6392,Z1394,Z1394⟩,⟨(R u109 Z2358 109),Z7517,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3765⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5686 u39 39) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1529 93),Z6572,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2613 113),Z7694,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4958 u39 39) u103 103)⟩,⟨⟨(R u20 Z1002 20),Z5846,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u44 Z1829 44),Z6814,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2967 u60 60),Z5131⟩,⟨⟨(R u8 Z1204 8),Z6132,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2156,Z7006,Z2156,Z2156⟩,(R u128 (R u124 Z3303 124) 128),Z5278⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5306,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z6198,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R Z2236 u108 108),Z7230,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3495⟩,⟨⟨Z498,(R Z5577 u120 120),Z498,Z498⟩,⟨Z1440,Z6440,Z1440,Z1440⟩,⟨(R (R Z2483 u80 80) u108 108),Z7567,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3861⟩,⟨⟨(R Z772 u80 80),(R Z5734 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1583 93),Z6668,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2748,Z7761,Z2748,Z2748⟩,Z5011⟩,⟨⟨Z1117,Z5988,Z1117,Z1117⟩,⟨(R Z1868 u108 108),Z6840,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z3034 124),Z5172⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5456 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1333,Z6254,Z1333,Z1333⟩,⟨(R u45 Z2301 45),Z7334,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3613⟩,⟨⟨Z545,Z5623,Z545,Z545⟩,⟨(R u29 Z1483 29),Z6488,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2528 49),Z7603,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3886⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5770 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,Z6729,Z1712,Z1712⟩,Z2828,(R Z5047 u120 120)⟩,⟨⟨Z1145,Z6024,Z1145,Z1145⟩,⟨Z1951,Z6871,Z1951,Z1951⟩,(R u45 (R u29 Z3121 29) 45),Z5221⟩⟩,⟨⟨⟨(R (R (R Z351 u67 67) u72 72) u103 103),(R Z5490 u120 120),(R (R (R Z351 u67 67) u72 72) u103 103),(R (R (R Z351 u67 67) u72 72) u103 103)⟩,⟨Z1368,Z6364,Z1368,Z1368⟩,⟨(R u109 Z2326 109),Z7502,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3672⟩,⟨⟨(R u44 Z580 44),Z5653,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1499 93),Z6534,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2578 49),Z7658,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4916⟩,⟨⟨(R u20 Z990 20),(R (R Z5818 u39 39) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z6798,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,Z2859,Z5103⟩,⟨⟨Z1181,Z6080,Z1181,Z1181⟩,⟨(R u8 Z2049 8),Z6962,(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z3228,Z5256⟩⟩,⟨⟨⟨(R u16 (R u8 Z370 8) 16),Z5537,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1407,Z6404,Z1407,Z1407⟩,⟨(R u109 Z2362 109),Z7525,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3797⟩,⟨⟨Z618,Z5701,Z618,Z618⟩,⟨(R u93 Z1534 93),Z6584,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2617 113),Z7703,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4980⟩,⟨⟨(R u20 Z1006 20),Z5868,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u44 Z1835 44),Z6819,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u124 Z2976 124),Z5141⟩,⟨⟨(R u20 Z1208 20),Z6146,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2179,Z7034,Z2179,Z2179⟩,Z3318,Z5283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z5423 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1287 93),Z6212,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2240 u108 108),Z7242,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3528⟩,⟨⟨(R u66 Z502 66),Z5591,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u124 Z1446 124),Z6456,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2506 113),Z7575,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3874⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5745,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1595 93),Z6684,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2756,Z7782,Z2756,Z2756⟩,(R (R Z5021 u39 39) u103 103)⟩,⟨⟨Z1122,Z5996,Z1122,Z1122⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z6845,(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,(R u124 Z3080 124),(R Z5183 u120 120)⟩⟩,⟨⟨⟨(R u8 Z263 8),Z5463,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1342,Z6272,Z1342,Z1342⟩,⟨(R u109 Z2314 109),Z7351,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3619⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R (R Z5628 u39 39) u103 103) u120 120),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u93 Z1487 93),Z6502,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2549 113),Z7625,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4561⟩,⟨⟨(R u66 Z926 66),Z5782,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R Z1736 u2 2),Z6753,(R Z1736 u2 2),(R Z1736 u2 2)⟩,(R (R Z2837 u103 103) u120 120),(R (R Z5065 u39 39) u103 103)⟩,⟨⟨Z1154,Z6050,Z1154,Z1154⟩,⟨Z1970,Z6887,Z1970,Z1970⟩,(R u109 (R u93 Z3151 93) 109),Z5229⟩⟩,⟨⟨⟨(R u8 Z356 8),Z5501,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1382,Z6372,Z1382,Z1382⟩,⟨(R u45 Z2331 45),Z7507,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3725⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z5667,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1505 29),Z6546,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2588 49),Z7665,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4924⟩,⟨⟨(R u20 Z994 20),(R (R (R Z5824 u39 39) u103 103) u120 120),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1819,Z6804,Z1819,Z1819⟩,(R u49 Z2895 49),Z5116⟩,⟨⟨Z1195,Z6088,Z1195,Z1195⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6976,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3237,Z5261⟩⟩,⟨⟨⟨(R u8 Z376 8),(R (R Z5543 u39 39) u103 103),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1411,Z6412,Z1411,Z1411⟩,⟨(R u45 Z2385 45),Z7537,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3823⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5717 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z6608,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 Z2662 124),Z7725,(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R Z4987 u120 120)⟩,⟨⟨Z1042,Z5958,Z1042,Z1042⟩,⟨Z1847,Z6824,Z1847,Z1847⟩,(R u124 Z2986 124),Z5152⟩,⟨⟨(R u20 (R u8 Z1213 8) 20),Z6156,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R Z2186 u108 108),Z7131,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3328,(R (R Z5287 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5293,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u20 Z1219 20),Z6180,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u44 Z2198 44),Z7206,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3413⟩,⟨⟨Z475,Z5554,Z475,Z475⟩,⟨Z1416,Z6426,Z1416,Z1416⟩,⟨(R u109 Z2412 109),Z7544,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3847⟩,⟨⟨(R Z720 u80 80),(R (R Z5725 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1566 29),Z6624,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2708 113),Z7738,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4996⟩,⟨⟨Z1095,Z5974,Z1095,Z1095⟩,⟨Z1856,Z6831,Z1856,Z1856⟩,Z2999,Z5163⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5434,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1321,Z6222,Z1321,Z1321⟩,⟨(R u44 Z2247 44),Z7267,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3566⟩,⟨⟨Z512,Z5601,Z512,Z512⟩,⟨(R u124 Z1458 124),Z6470,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2515 113),Z7584,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3879⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z5753 u39 39) u103 103),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1643,Z6714,Z1643,Z1643⟩,⟨(R Z2782 u120 120),Z7808,(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R Z5031 u39 39) u103 103)⟩,⟨⟨Z1134,Z6010,Z1134,Z1134⟩,⟨Z1937,Z6852,Z1937,Z1937⟩,(R u128 (R u124 Z3089 124) 128),Z5210⟩⟩,⟨⟨⟨Z293,Z5475,Z293,Z293⟩,⟨Z1354,Z6350,Z1354,Z1354⟩,⟨(R u109 Z2319 109),Z7491,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3637⟩,⟨⟨Z568,(R Z5634 u120 120),Z568,Z568⟩,⟨(R u93 Z1492 93),Z6516,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2554 113),Z7637,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4907⟩,⟨⟨(R u20 Z941 20),(R (R (R Z5792 u39 39) u103 103) u120 120),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u66 Z1753 66),Z6762,(R u66 Z1753 66),(R u66 Z1753 66)⟩,Z2844,Z5093⟩,⟨⟨Z1171,Z6062,Z1171,Z1171⟩,⟨Z1975,Z6948,Z1975,Z1975⟩,(R Z3180 u64 64),(R (R Z5239 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u8 Z363 8),Z5521,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1389,Z6386,Z1389,Z1389⟩,⟨(R u45 Z2339 45),Z7513,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3739⟩,⟨⟨Z605,(R (R Z5682 u39 39) u103 103),Z605,Z605⟩,⟨(R u29 Z1510 29),Z6556,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2603 113),Z7688,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4932⟩,⟨⟨(R u20 Z999 20),(R (R Z5837 u39 39) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u44 Z1826 44),Z6810,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2942,Z5128⟩,⟨⟨Z1200,Z6118,Z1200,Z1200⟩,⟨(R u44 Z2150 44),Z6995,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u128 (R u124 Z3297 124) 128),(R (R Z5269 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5302,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z6188,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2230,Z7215,Z2230,Z2230⟩,Z3452⟩,⟨⟨(R Z485 u2 2),Z5567,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u20 Z1424 20),Z6434,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2435,Z7555,Z2435,Z2435⟩,Z3854⟩,⟨⟨Z741,(R (R Z5730 u39 39) u103 103),Z741,Z741⟩,⟨(R u93 Z1580 93),Z6662,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2731,Z7746,Z2731,Z2731⟩,Z5005⟩,⟨⟨Z1111,Z5982,Z1111,Z1111⟩,⟨(R Z1865 u108 108),Z6836,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z3029 124),(R (R (R Z5168 u39 39) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R Z5439 u120 120),(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1328,Z6240,Z1328,Z1328⟩,⟨(R (R u44 Z2267 44) u60 60),Z7308,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3591⟩,⟨⟨Z534,Z5618,Z534,Z534⟩,⟨(R u29 Z1473 29),Z6480,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2525 49),Z7592,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3883⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5764 u39 39) u103 103) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1653 u80 80),Z6723,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2786 u120 120),Z7835,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z5037⟩,⟨⟨Z1142,Z6018,Z1142,Z1142⟩,⟨Z1947,Z6858,Z1947,Z1947⟩,(R u124 (R Z3102 u108 108) 124),Z5217⟩⟩,⟨⟨⟨(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R (R (R Z5484 u39 39) u103 103) u120 120),(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103)⟩,⟨Z1358,Z6358,Z1358,Z1358⟩,⟨(R u109 Z2323 109),Z7496,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3644⟩,⟨⟨(R u16 Z576 16),Z5645,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1496 93),Z6524,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2574,Z7652,Z2574,Z2574⟩,Z4911⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R Z5807 u120 120),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1788 u39 39),Z6795,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2852,Z5097⟩,⟨⟨Z1177,Z6070,Z1177,Z1177⟩,⟨(R u8 Z2045 8),Z6953,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u128 Z3195 128),(R (R Z5250 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u16 (R u8 Z367 8) 16),Z5530,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1395,Z6394,Z1395,Z1395⟩,⟨(R u109 Z2359 109),Z7519,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3767⟩,⟨⟨(R Z615 u108 108),Z5688,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1531 93),Z6578,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2614 113),Z7697,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4960⟩,⟨⟨(R u20 Z1003 20),(R Z5853 u120 120),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1830,Z6815,Z1830,Z1830⟩,(R Z2970 u60 60),Z5133⟩,⟨⟨Z1205,Z6134,Z1205,Z1205⟩,⟨Z2161,Z7011,Z2161,Z2161⟩,(R u128 (R u124 Z3309 124) 128),Z5279⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z5308 u120 120),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1254,Z6200,Z1254,Z1254⟩,⟨(R Z2237 u108 108),Z7238,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3496⟩,⟨⟨(R u66 Z499 66),Z5579,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨Z1442,Z6450,Z1442,Z1442⟩,⟨(R u49 Z2492 49),Z7568,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3866⟩,⟨⟨(R Z773 u80 80),Z5736,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),Z6676,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2749,Z7770,Z2749,Z2749⟩,(R (R Z5013 u39 39) u103 103)⟩,⟨⟨Z1118,Z5990,Z1118,Z1118⟩,⟨(R Z1869 u108 108),Z6842,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z3035 124),Z5173⟩⟩,⟨⟨⟨Z247,Z5457,Z247,Z247⟩,⟨Z1335,Z6256,Z1335,Z1335⟩,⟨(R u45 Z2303 45),Z7341,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3614⟩,⟨⟨Z548,(R (R Z5625 u39 39) u103 103),Z548,Z548⟩,⟨(R u93 Z1484 93),Z6494,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2530 49),Z7606,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4165⟩,⟨⟨Z883,Z5772,Z883,Z883⟩,⟨Z1723,Z6743,Z1723,Z1723⟩,Z2831,Z5049⟩,⟨⟨Z1146,Z6030,Z1146,Z1146⟩,⟨Z1962,Z6872,Z1962,Z1962⟩,(R u109 (R u93 Z3141 93) 109),Z5223⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z5494,(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨Z1369,Z6366,Z1369,Z1369⟩,⟨(R u109 Z2328 109),Z7503,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3675⟩,⟨⟨(R u44 Z581 44),(R (R Z5655 u39 39) u103 103),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1501 29),Z6536,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2579 49),Z7661,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4917 u120 120)⟩,⟨⟨(R u20 Z991 20),(R (R Z5821 u39 39) u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6800,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R Z2864 u64 64),(R (R Z5107 u39 39) u103 103)⟩,⟨⟨Z1184,Z6082,Z1184,Z1184⟩,⟨(R u8 Z2050 8),Z6965,(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z3229,Z5257⟩⟩,⟨⟨⟨(R u16 (R u8 Z371 8) 16),(R Z5538 u120 120),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1408,Z6406,Z1408,Z1408⟩,⟨(R u109 Z2364 109),Z7526,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3799⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5709 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1535 93),Z6588,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2628,Z7718,Z2628,Z2628⟩,Z4982⟩,⟨⟨(R u20 Z1007 20),Z5922,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u44 Z1836 44),Z6820,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2979,Z5143⟩,⟨⟨(R u8 Z1209 8),Z6148,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2183 u108 108),Z7087,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3324,Z5284⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5424,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z6214,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2241,Z7243,Z2241,Z2241⟩,Z3530⟩,⟨⟨(R u66 Z503 66),Z5593,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u124 Z1449 124),Z6458,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2507 113),Z7578,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3875⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5746,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1606,Z6690,Z1606,Z1606⟩,⟨Z2757,Z7785,Z2757,Z2757⟩,Z5022⟩,⟨⟨Z1124,Z5998,Z1124,Z1124⟩,⟨Z1924,Z6846,Z1924,Z1924⟩,(R u124 Z3082 124),Z5185⟩⟩,⟨⟨⟨Z267,Z5464,Z267,Z267⟩,⟨Z1344,Z6274,Z1344,Z1344⟩,⟨(R u109 Z2315 109),Z7356,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3620⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z5630 u39 39) u103 103),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u93 Z1488 93),Z6504,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2550 113),Z7628,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z4573 u120 120)⟩,⟨⟨Z927,(R Z5785 u120 120),Z927,Z927⟩,⟨(R Z1737 u2 2),Z6755,(R Z1737 u2 2),(R Z1737 u2 2)⟩,(R (R Z2838 u103 103) u120 120),Z5066⟩,⟨⟨Z1155,Z6052,Z1155,Z1155⟩,⟨Z1971,Z6896,Z1971,Z1971⟩,Z3158,Z5230⟩⟩,⟨⟨⟨(R u16 (R u8 Z358 8) 16),Z5502,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1383,Z6378,Z1383,Z1383⟩,⟨(R u45 Z2332 45),Z7508,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3726⟩,⟨⟨(R u44 Z585 44),(R Z5668 u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1506 29),Z6548,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2589 49),Z7675,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4926⟩,⟨⟨(R u20 Z995 20),(R (R Z5826 u39 39) u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u44 Z1820 44),Z6806,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u113 Z2927 113),Z5118⟩,⟨⟨Z1196,Z6090,Z1196,Z1196⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6982,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3263,Z5263⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5544,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,Z6414,Z1412,Z1412⟩,⟨(R u45 Z2394 45),Z7540,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3826⟩,⟨⟨(R u16 Z682 16),Z5718,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1556 29),Z6610,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u124 Z2668 124),Z7733,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4989⟩,⟨⟨(R u29 Z1044 29),Z5962,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z6825,Z1848,Z1848⟩,(R u124 Z2987 124),(R (R Z5157 u39 39) u103 103)⟩,⟨⟨(R u20 Z1214 20),Z6158,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2187,Z7139,Z2187,Z2187⟩,Z3335,(R (R (R Z5288 u39 39) u103 103) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19989 ok19989)
