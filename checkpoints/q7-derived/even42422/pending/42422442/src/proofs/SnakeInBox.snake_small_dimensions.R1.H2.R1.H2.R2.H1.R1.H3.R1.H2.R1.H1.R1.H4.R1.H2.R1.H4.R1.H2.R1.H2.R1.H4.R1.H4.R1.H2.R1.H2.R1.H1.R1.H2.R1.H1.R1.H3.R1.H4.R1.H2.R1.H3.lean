import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s35483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 1098992666072973344) (lf 57349)) (node (lf 101716168335525) (lf 105558351306816) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035937878814244998) (lf 9298059828740921819182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 140754334302278) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370119) (lf 3490145) (lf 135252279214136) (lf 110511187370119)) (node (lf 8929043885775664726162) (lf 1135039060579942512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939107644646129676) (lf 8265060179407863906358) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722712109) (lf 8707601867903835865096) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1220755) (lf 900803493190197272) (lf 9076689904751377694788) (lf 1220755)) (node (lf 35737953558569) (lf 963853888912998424) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443400341) (lf 2056219) (lf 16443400341) (lf 16443400341)) (node (lf 141303419347177) (lf 9395503116) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12617678988) (lf 864786796906020910) (lf 12617678988) (lf 12617678988)) (node (lf 16980091061) (lf 7084360466799689891884) (lf 16980091061) (lf 16980091061)) (node (lf 761883) (lf 138002668584992) (lf 761883) (lf 761883)) (node (lf 1711436585663037532) (lf 8707908119275567382548) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1335443) (lf 3408193) (lf 8707610890496253411364) (lf 1335443)) (node (lf 1400875) (lf 109956397858883) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 7379517383576880857140) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 1130537662458789992) (lf 7986815079) (lf 7986815079))) (node (node (lf 909820592747806859) (lf 3285391) (lf 17181491270) (lf 909820592747806859)) (node (lf 103916265447573) (lf 7895981166252251250712) (lf 103916265447573) (lf 103916265447573)) (node (lf 1062963875027648652) (lf 8855337980866691924032) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 130307900154029) (lf 135249057988616) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282159251) (lf 1134990677303123992) (lf 1153049061109858372) (lf 12282159251)) (node (lf 101717107974313) (lf 9297933724652820332584) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215151174) (lf 140754333794312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 7674521152677973508110) (lf 2007157) (lf 2007157))) (node (node (lf 1466531) (lf 1135014320159031342) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 7896071249239915102252) (lf 1564847) (lf 1564847)) (node (lf 6510338135) (lf 1130512369261789222) (lf 6510338135) (lf 6510338135)) (node (lf 141304224686305) (lf 7969885235038023893014) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 1153030367264423972) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 1008918473160097859) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906183) (lf 8855337974269622157364) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 8707502788712033533960) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 3219847) (lf 135255500439656) (lf 11745222791)) (node (lf 65424633258023) (lf 7379508360984463310872) (lf 65424633258023) (lf 65424633258023)) (node (lf 62127843434569) (lf 9298239982621621616704) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 9076680864566774104072) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346057) (lf 1008913530189774888) (lf 1153049061244076102) (lf 48929945346057)) (node (lf 499755) (lf 7527136365566029725736) (lf 499755) (lf 499755)) (node (lf 9076798002144061571270) (lf 1130504671472320532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974935) (lf 1153022669206519822) (lf 974935) (lf 974935))) (node (node (lf 8412526037914533249156) (lf 963877534721294388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 1080958476085739564) (lf 1597507) (lf 1597507)) (node (lf 12986944727638820388896) (lf 16846274670) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3514795) (lf 13153894432) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9002902911963730853926) (lf 9597689991)) (node (lf 131403384938639) (lf 138551552344142) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 9298239976024551850036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110461640) (lf 738665108095631368) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1225023081257484296) (lf 878294296514854936) (lf 1153030368606601272) (lf 1225023081257484296)) (node (lf 135801968418983) (lf 7527136356769936703512) (lf 135801968418983) (lf 135801968418983)) (node (lf 132505178579145) (lf 1135019264605536332) (lf 132505178579145) (lf 132505178579145)) (node (lf 131957436235950) (lf 8560262102494514708488) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 119307280507029) (lf 918841537910636588) (lf 1153055658985029712) (lf 119307280507029)) (node (lf 2056371) (lf 963862685006020648) (lf 2056371) (lf 2056371)) (node (lf 5973286937) (lf 1130531059885998102) (lf 5973286937) (lf 5973286937)) (node (lf 7986913337) (lf 1153003977911222292) (lf 7986913337) (lf 7986913337))) (node (node (lf 8486322024707362447522) (lf 107214598160438) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490495621) (lf 7527091332868290822190) (lf 13490495621) (lf 13490495621)) (node (lf 1990887) (lf 1130517868833275972) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 891820483057057824) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 1062968266563715104) (lf 1106053)) (node (lf 128105521160359) (lf 1008911880586788928) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 8855355985369596788782) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 1071971067906097179) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261243017) (lf 3195235) (lf 118760409858116) (lf 110512261243017)) (node (lf 31339638464533) (lf 7379454317788934766616) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724082829) (lf 1008906378532208694) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930605) (lf 7674593206973476683784) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147957909) (lf 83568118751256) (lf 8707800059272789360708) (lf 12147957909)) (node (lf 3825655833) (lf 8265105198911463276568) (lf 3825655833) (lf 3825655833)) (node (lf 16443285653) (lf 1130494775062216712) (lf 16443285653) (lf 16443285653)) (node (lf 1085498367919587536) (lf 108861046964236) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14899724438) (lf 900815587818102830) (lf 14899724438) (lf 14899724438)) (node (lf 1564735) (lf 8264952087519248678956) (lf 1564735) (lf 1564735)) (node (lf 12765570287955020955674) (lf 138004682096672) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 14020088509751603462204) (lf 90170020102166) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 114360215797796) (lf 1409359877)) (node (lf 15772000427) (lf 963880284506996808) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 8855256909476329340980) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 1130537662727225452) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988683) (lf 3457393) (lf 130855843250256) (lf 11610988683)) (node (lf 134702322458773) (lf 6641611576436974796824) (lf 134702322458773) (lf 134702322458773)) (node (lf 61028197523471) (lf 8265060184905422045248) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 7674674271766769500168) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14429642887) (lf 810740302842593320) (lf 1153056757691367492) (lf 14429642887)) (node (lf 106115288703145) (lf 7527055300772736909352) (lf 106115288703145) (lf 106115288703145)) (node (lf 103367511432038939215052822) (lf 1130531059214909452) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566517) (lf 1107963581577822222) (lf 8389566517) (lf 8389566517))) (node (node (lf 55528894341157) (lf 878307492533633076) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568160) (lf 900814488709169196) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778327) (lf 1130534359494672422) (lf 778327) (lf 778327)) (node (lf 141304157569248) (lf 1153049058022850582) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 108862791794726) (lf 13221666949)) (node (lf 130303739076749) (lf 1080976073842098252) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035269) (lf 8265060178308352278580) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584161895) (lf 81372987424776) (lf 7584161895) (lf 7584161895))) (node (node (lf 5435940877) (lf 3441021) (lf 17181802604) (lf 5435940877)) (node (lf 93696104730989123407855638) (lf 8264952076524132401176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7583965263) (lf 9298077857433082495048) (lf 7583965263) (lf 7583965263)) (node (lf 62129856700463) (lf 8560181037701221892104) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 31337759285257) (lf 1135014319756378152) (lf 1153056757825585222) (lf 31337759285257)) (node (lf 516123) (lf 9298023796645367906344) (lf 516123) (lf 516123)) (node (lf 9076798002144061472918) (lf 1130531059751780372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986896951) (lf 1153030365788028942) (lf 7986896951) (lf 7986896951))) (node (node (lf 88859811120685952419553314) (lf 1080962874132160564) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 680003) (lf 9298122878036193493036) (lf 680003) (lf 680003)) (node (lf 141302345441489) (lf 1130511270958104632) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211529) (lf 15570108448) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 9076734924254977064998) (lf 10134610055)) (node (lf 1071961176664260750) (lf 1080981565829988419) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5302231115) (lf 7896071254737473241142) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110232232) (lf 882780298318970888) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12013707411) (lf 783715955561054232) (lf 8781587028970692018232) (lf 12013707411)) (node (lf 135801968320663) (lf 8855301930079440338968) (lf 135801968320663) (lf 135801968320663)) (node (lf 131955422757064) (lf 8855446073854818779212) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946257) (lf 1153040260990173192) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 101715094446217) (lf 1008900880973979692) (lf 1153051261475323992) (lf 101715094446217)) (node (lf 4362575925) (lf 9298122875837170237480) (lf 4362575925) (lf 4362575925)) (node (lf 14564384921) (lf 140754333909014) (lf 14564384921) (lf 14564384921)) (node (lf 7852597337) (lf 90169885884436) (lf 7852597337) (lf 7852597337))) (node (node (lf 1384489) (lf 1008906383028650038) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 9297978763947629002798) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 1130533261996294212) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 1062957271447273504) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1062977062656868384) (lf 1597573)) (node (lf 128104447385737) (lf 1080969471201927232) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852103) (lf 1080959575597367342) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 1130531064315183192) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793297612932) (lf 3178857) (lf 17181474884) (lf 7379454317793297612932)) (node (lf 93089501971846011145191444) (lf 9297915701458217795608) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306155323589) (lf 8855401025763917086774) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 107761266884616) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1237015) (lf 1008895936929988632) (lf 1153035866970128452) (lf 1237015)) (node (lf 31339638497305) (lf 9298167903037351002136) (lf 31339638497305) (lf 31339638497305)) (node (lf 134154513055892) (lf 1130512367248523272) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986913395) (lf 1153022669072302092) (lf 7986913395) (lf 7986913395))) (node (node (lf 6509830169) (lf 963865983540813870) (lf 6509830169) (lf 6509830169)) (node (lf 4228309039) (lf 7379517379178834346028) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 16845668388) (lf 1728715) (lf 1728715)) (node (lf 1153060609606975676) (lf 108861718052886) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 130852890460196) (lf 4630618117)) (node (lf 1417261) (lf 1080973869248479299) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 864790089736650804) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 140754334629998) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3391859) (lf 127557845188696) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 7527055291976643887128) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 100949364644900102929432590) (lf 1008911876090347584) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590573) (lf 9076626821371245559816) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143619768341) (lf 878307491728326696) (lf 1153035867104346182) (lf 18143619768341)) (node (lf 7084382990303170461848) (lf 7379508369780556333096) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135804250415303) (lf 16845488142) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 1153012773601722382) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413531813) (lf 918833290969448500) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197744825) (lf 9298059827641410191404) (lf 141300197744825) (lf 141300197744825)) (node (lf 1827031) (lf 16845832248) (lf 1827031) (lf 1827031)) (node (lf 141303352131776) (lf 972867685371379744) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1543577607) (lf 3408207) (lf 129753513033766) (lf 1543577607)) (node (lf 1062952877763674252) (lf 117653516173379) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595131529) (lf 1008905279020580916) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047028777) (lf 6789077433839769534472) (lf 7047028777) (lf 7047028777))) (node (node (lf 2214699017) (lf 3359103) (lf 17181884534) (lf 2214699017)) (node (lf 101717107957911) (lf 7379517368183718068248) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223437) (lf 1135017065582280776) (lf 6510223437) (lf 6510223437)) (node (lf 7449731119) (lf 1153030365385375752) (lf 7449731119) (lf 7449731119))) (node (node (lf 48930482233353) (lf 819749701120606252) (lf 1153040265822011472) (lf 48930482233353)) (node (lf 1564861) (lf 8265042157312772997160) (lf 1564861) (lf 1564861)) (node (lf 6510288983) (lf 140754333892628) (lf 6510288983) (lf 6510288983)) (node (lf 135805928259798) (lf 9076734911060837531662) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100617059377319) (lf 864791194952532022) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 7084360467899201519662) (lf 1728707) (lf 1728707)) (node (lf 140752589619408) (lf 1130531062167699512) (lf 140752589619408) (lf 140752589619408)) (node (lf 3375377) (lf 16509747232) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355901063) (lf 3277145) (lf 107764488110136) (lf 13355901063)) (node (lf 3691421747) (lf 1080987066810892384) (lf 3691421747) (lf 3691421747)) (node (lf 1679437) (lf 7527172402059630149686) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1044909887320227848) (lf 16040960235) (lf 16040960235))) (node (node (lf 945853788350218387) (lf 810731500307120152) (lf 8781623057767711047736) (lf 945853788350218387)) (node (lf 9076626847213796245654) (lf 8265042148516679974936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990867) (lf 1135024762163740750) (lf 1990867) (lf 1990867)) (node (lf 1657386792662138960) (lf 9003074032256896827400) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 828746454143238280) (lf 1080971124496269356) (lf 1153056759033544792) (lf 828746454143238280)) (node (lf 8389107765) (lf 6641611587432091074604) (lf 8389107765) (lf 8389107765)) (node (lf 15101272265) (lf 262171) (lf 15101272265) (lf 15101272265)) (node (lf 1693418338862825560) (lf 17181081620) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 31338833174537) (lf 1135007172595253302) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 7896071250339426730030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 140754334285892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 972886377069330464) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1108016358136594464) (lf 1597575)) (node (lf 1044928033423917192) (lf 1135012667535679552) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166964745) (lf 9298122879135705120814) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 1130538760896692312) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3195245) (lf 129755660517446) (lf 11476770955)) (node (lf 101716973740197) (lf 7084324427007554584600) (lf 101716973740197) (lf 101716973740197)) (node (lf 1062963875027697860) (lf 9298239977124063477814) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 139104396091627) (lf 127552476479496) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268893319) (lf 1080953530968047640) (lf 9076770969544670511172) (lf 10268893319)) (node (lf 4362543145) (lf 7084324435803647606824) (lf 4362543145) (lf 4362543145)) (node (lf 48934106488855) (lf 1130533257969762312) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662547) (lf 8560262104693537964044) (lf 16443662547) (lf 16443662547))) (node (node (lf 319523) (lf 1080959579020197934) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 8855256905078282829868) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 140754334023716) (lf 6510321741) (lf 6510321741)) (node (lf 210014640652350) (lf 17181098006) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 1153022670682914852) (lf 9463472261)) (node (lf 59926403915789) (lf 1135017070347386952) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 9298023803242437673012) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 76974940848136) (lf 16577847527) (lf 16577847527))) (node (node (lf 5301723147) (lf 3424633) (lf 135254426697816) (lf 5301723147)) (node (lf 31339772796967) (lf 8855220865286147522584) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750412365) (lf 8855401031261475225664) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 7969876220142187741192) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 18143619768329) (lf 918826693899681832) (lf 9002983994349209714758) (lf 18143619768329)) (node (lf 864792845495894168) (lf 7379517376979811090472) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 118211661586583) (lf 137998641659924) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 130851414065166) (lf 2023543) (lf 2023543))) (node (node (lf 125906229502117) (lf 98961281540148) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 8855355984270085161004) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106389051217826615441096736) (lf 14496235547) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3350935) (lf 828753594659684384) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3539279) (lf 7305739406784581795878) (lf 4764852231)) (node (lf 11142328850567594852390) (lf 123158389325902) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668906121) (lf 8855401024664405458996) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 7969669054559328321544) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1224996691770441736) (lf 3473791) (lf 8560172056890246201400) (lf 1224996691770441736)) (node (lf 101717107859607) (lf 8264961083723387158552) (lf 101717107859607) (lf 101717107859607)) (node (lf 7583965257) (lf 9298239987019668127816) (lf 7583965257) (lf 7583965257)) (node (lf 131957436268774) (lf 8781587002582412951560) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 84628054252200188107210760) (lf 878307491996762156) (lf 9003074071839315427408) (lf 84628054252200188107210760)) (node (lf 1564851) (lf 7896125290236420390952) (lf 1564851) (lf 1564851)) (node (lf 5973401625) (lf 1130504671606538262) (lf 5973401625) (lf 5973401625)) (node (lf 135805122822326) (lf 1153052356020912142) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100617059360903) (lf 900827140072210486) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 7896017207143898185774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1130538758749208632) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 936849882931986464) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2751668233) (lf 3375457) (lf 127555697705016) (lf 2751668233)) (node (lf 16308936883) (lf 1135030259721961539) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947140) (lf 8855337975369133785142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 90169080578056) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876947) (lf 878301993096364056) (lf 7969885260326791331908) (lf 10268876947)) (node (lf 35737953558581) (lf 7896125281440327368728) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443449555) (lf 8855446079352376918102) (lf 16443449555) (lf 16443449555)) (node (lf 132507192107217) (lf 1153056753664835592) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12617678988) (lf 810743601377476654) (lf 1153052362329145452) (lf 12617678988)) (node (lf 1581245) (lf 7895990184446622285868) (lf 1581245) (lf 1581245)) (node (lf 1008925627905540248) (lf 138001863180320) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072827) (lf 7969885233938512265236) (lf 2072827) (lf 2072827))) (node (node (lf 57728185999397) (lf 900827140743299136) (lf 57728185999397) (lf 57728185999397)) (node (lf 127007083520135) (lf 900815588220796974) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047258181) (lf 1130533262130511942) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 972891874627551264) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 1107999865461932064) (lf 548869)) (node (lf 92919941079177) (lf 107215269249088) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 918829986730311726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 1130522267685158992) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261111943) (lf 3514795) (lf 17181376568) (lf 110512261111943)) (node (lf 1482805) (lf 6641584554839210524696) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114897932) (lf 8855355989767643299894) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930564993069) (lf 1153011673687425032) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10268876933) (lf 900827138058944536) (lf 1153030369411907652) (lf 10268876933)) (node (lf 35737953558553) (lf 1008889885857792024) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443449541) (lf 1130484879457419272) (lf 16443449541) (lf 16443449541)) (node (lf 132507057856721) (lf 828739301008474124) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14966513807) (lf 864786790463569966) (lf 14966513807) (lf 14966513807)) (node (lf 1548461) (lf 7379508371979579588652) (lf 1548461) (lf 1548461)) (node (lf 778323) (lf 118753161642011) (lf 778323) (lf 778323)) (node (lf 1711436585663037500) (lf 1153049057888632852) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1597587) (lf 3440961) (lf 101166076067876) (lf 1597587)) (node (lf 3154485291) (lf 109964249645128) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 7527091336166825705524) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 1130538761970434152) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3342703) (lf 118761215164496) (lf 1155085)) (node (lf 101716973625493) (lf 8264916047727113371672) (lf 101716973625493) (lf 101716973625493)) (node (lf 61028331806791) (lf 9298059838636526469184) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091621) (lf 17180983304) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14429642899) (lf 1135014318682636312) (lf 1153051260133146692) (lf 14429642899)) (node (lf 106115288719529) (lf 6641611585233067819048) (lf 106115288719529) (lf 106115288719529)) (node (lf 103366625961301253300994070) (lf 16845471756) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566579) (lf 738668406630514702) (lf 8389566579) (lf 8389566579))) (node (node (lf 1351717) (lf 878301994975412276) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 6510338127) (lf 1130522264866586662) (lf 6510338127) (lf 6510338127)) (node (lf 141304224686273) (lf 1153030366324899862) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 8707908128071660404772) (lf 11074117765)) (node (lf 11068532865973856010252) (lf 1008918479804039244) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502125705) (lf 9298059832039456702516) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 9076437670186895654920) (lf 15503777959) (lf 15503777959))) (node (node (lf 95667109314694) (lf 3375485) (lf 17181769832) (lf 95667109314694)) (node (lf 65424633159703) (lf 7527082313574408159256) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436465225) (lf 918844280381472840) (lf 5436465225) (lf 5436465225)) (node (lf 7584211047) (lf 1153029265873731592) (lf 7584211047) (lf 7584211047))) (node (node (lf 18143619751945) (lf 1080956280485314600) (lf 1153051260267364422) (lf 18143619751945)) (node (lf 499739) (lf 864783492666884136) (lf 499739) (lf 499739)) (node (lf 8191327264458147414166) (lf 1130511268542185492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974903) (lf 7674728318260832927758) (lf 974903) (lf 974903))) (node (node (lf 8412526040113556504708) (lf 1008905283517022260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 1135001672419491884) (lf 565315) (lf 565315)) (node (lf 123710025179345) (lf 16846323828) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 13288128544) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 7969930279830390702118) (lf 10134560903)) (node (lf 855780147877691534) (lf 1008923970718318627) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8560262142083443769480) (lf 7379562420672666271798) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110461608) (lf 747672307484590088) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1225023081257467912) (lf 774708756306296856) (lf 7969930289725995352120) (lf 1225023081257467912)) (node (lf 135801968418967) (lf 864774696573861912) (lf 135801968418967) (lf 135801968418967)) (node (lf 132506252353741) (lf 8265105227498765598796) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407344877742) (lf 8707836055084459556872) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101715094462601) (lf 107213927071788) (lf 1153056758496673872) (lf 101715094462601)) (node (lf 2056363) (lf 1008898681950814248) (lf 2056363) (lf 2056363)) (node (lf 12691792317210438467608) (lf 1130534358420930582) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986815065) (lf 9932374036) (lf 7986815065) (lf 7986815065))) (node (node (lf 8486285992611741450374) (lf 963870386754863158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369609413) (lf 7896026214343152943150) (lf 15369609413) (lf 15369609413)) (node (lf 1892547) (lf 972885277557686299) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 936856480001851424) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 1071975465952673824) (lf 1138821)) (node (lf 128104447402121) (lf 1008911876090257472) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 9298077843139431333934) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 1130537660848177232) (lf 16443580645) (lf 16443580645))) (node (node (lf 756688309476966532) (lf 3228003) (lf 127556503011396) (lf 756688309476966532)) (node (lf 64325255864357) (lf 756688305516773400) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886871749) (lf 1080963973643878454) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 8707610875103090622472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12147925125) (lf 107212584894488) (lf 8781587035567761784900) (lf 12147925125)) (node (lf 35737953542185) (lf 8855401009271242670104) (lf 35737953542185) (lf 35737953542185)) (node (lf 134154915823812) (lf 16845438984) (lf 134154915823812) (lf 134154915823812)) (node (lf 1153054011731804368) (lf 114358605185036) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14899724430) (lf 95668451000366) (lf 14899724430) (lf 14899724430)) (node (lf 4362592311) (lf 8855247897879028072492) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 138005084799008) (lf 1827027) (lf 1827027)) (node (lf 141304224719085) (lf 91269531746326) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 118758262374436) (lf 2483101701)) (node (lf 11745452171) (lf 1008916274136809539) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 9297978767246163886132) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 140754334613612) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758472331) (lf 3482023) (lf 134154378182736) (lf 13758472331)) (node (lf 6936804533563976614036) (lf 6715398552731947221016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100949364644900102929465414) (lf 8855355995265201438784) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091565) (lf 7969822176946659196936) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429905047) (lf 878300894658461736) (lf 7969930297422576746566) (lf 14429905047)) (node (lf 106115288703129) (lf 8264925063722461151272) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441748167) (lf 1130533258238197772) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 90169483231246) (lf 7852564533) (lf 7852564533))) (node (node (lf 88255274378863047984037892) (lf 900818892459933748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702560) (lf 7896107278036934131756) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 778319) (lf 1130537658029604902) (lf 778319) (lf 778319)) (node (lf 141304157569216) (lf 747687700647411744) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 114360350015526) (lf 13221798021)) (node (lf 846771849111306380) (lf 1135019267223158860) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455598217) (lf 8855355988668131672116) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161893) (lf 8707529810309797806088) (lf 7584161893) (lf 7584161893))) (node (node (lf 2214715401) (lf 3473789) (lf 135255903092846) (lf 2214715401)) (node (lf 93696104703966975552176150) (lf 8855247886883911794712) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62127843418185) (lf 963880277192065096) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449960527) (lf 8707754990291166740488) (lf 7449960527) (lf 7449960527))) (node (node (lf 48929945329673) (lf 878297596391964716) (lf 8560262142076933308496) (lf 48929945329673)) (node (lf 417835) (lf 7527172394363048755240) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 1130534358286712852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798647) (lf 8707800029585975410702) (lf 7986798647) (lf 7986798647))) (node (node (lf 88859811084653856798556166) (lf 1135006073083625524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 8855446056262632734764) (lf 1614019) (lf 1614019)) (node (lf 123709958062288) (lf 1130512370469748792) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260681) (lf 15838576672) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 1153035864956862502) (lf 11208351879)) (node (lf 1071961176664227982) (lf 1080981571400237142) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15772262603) (lf 8265006136212335362102) (lf 15772262603) (lf 15772262603)) (node (lf 1080992018976014504) (lf 891787497707929608) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14161191059) (lf 783709902542848024) (lf 9002947957855609290808) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 9298023787849274884120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 131956429430988) (lf 9298167931624653324364) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856913489) (lf 8707908112678497615880) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 119307280490633) (lf 1008913530458210348) (lf 9076870059731589120088) (lf 119307280490633)) (node (lf 4362575917) (lf 8855446054063609479208) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 90162369658907) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852597305) (lf 101165002326036) (lf 7852597305) (lf 7852597305))) (node (node (lf 31338833174565) (lf 1008906378532118582) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821735768226848834) (lf 7379562416274619760686) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925283) (lf 1130534361507938372) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 1071964470836232224) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 140753058463776) (lf 1138823)) (node (lf 128105521160329) (lf 1080971125838446656) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874311) (lf 1135002771931119662) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 1130533263338471512) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812294652502150) (lf 3211625) (lf 114362497499206) (lf 900812294652502150)) (node (lf 93091568025198314593337380) (lf 6420241640352802766872) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724033677) (lf 9298122883533751631926) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623630630988) (lf 108860778528776) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 47832447000599) (lf 1008889885857701912) (lf 8560262135479863541828) (lf 47832447000599)) (node (lf 3825639465) (lf 9298239960631389061144) (lf 3825639465) (lf 3825639465)) (node (lf 134154915709076) (lf 1130517864806744072) (lf 134154915709076) (lf 134154915709076)) (node (lf 7986896947) (lf 7969885229540465754124) (lf 7986896947) (lf 7986896947))) (node (node (lf 53330676293657) (lf 1008901984982138926) (lf 53330676293657) (lf 53330676293657)) (node (lf 516151) (lf 819749695416352812) (lf 516151) (lf 516151)) (node (lf 2056403) (lf 1130504672546062372) (lf 2056403) (lf 2056403)) (node (lf 1153060609606910140) (lf 114359276273686) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 134151425392676) (lf 2483200005)) (node (lf 24741897609229) (lf 1080973874818842696) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 7896071253637961613364) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1130538762775740532) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758734477) (lf 3252619) (lf 129756868477016) (lf 13758734477)) (node (lf 9002857884217955877012) (lf 783709903281045528) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 100949364644899552838074382) (lf 1080969471202017344) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 1153022668803866632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13745439023113) (lf 900812289282998307) (lf 8560262136579375169606) (lf 13745439023113)) (node (lf 864792845495992488) (lf 8264952085320225423400) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441649815) (lf 1130531059349127182) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 107761669537806) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95119098552453) (lf 918833285130903604) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728441) (lf 918828887218683948) (lf 141300197728441) (lf 141300197728441)) (node (lf 1843297) (lf 16845930564) (lf 1843297) (lf 1843297)) (node (lf 1157563658807279808) (lf 1071946878649925664) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 134151559610406) (lf 2617319431)) (node (lf 1062952877763625100) (lf 117660831105102) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107668971721) (lf 1080962874132250676) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 7231799291609604079624) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435924489) (lf 3383707) (lf 7305793459875714990136) (lf 5435924489)) (node (lf 135802102669491) (lf 7527091320773662916632) (lf 135802102669491) (lf 135802102669491)) (node (lf 7583965261) (lf 8265105225299742343240) (lf 7583965261) (lf 7583965261)) (node (lf 110620845065368920025317422) (lf 7969930263337716285448) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 48932092911641) (lf 878301994438541356) (lf 8707908152260916215888) (lf 48932092911641)) (node (lf 1548467) (lf 8855337967672552390696) (lf 1548467) (lf 1548467)) (node (lf 53332287348761) (lf 82465519788054) (lf 53332287348761) (lf 53332287348761)) (node (lf 135805928259766) (lf 8707836058382994440206) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 96218610196615) (lf 864791188510081078) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 7379508373079091216430) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1130533261190987832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440913) (lf 2097184) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 108863999754296) (lf 13356032135)) (node (lf 3557187603) (lf 1080987063388209219) (lf 3557187603) (lf 3557187603)) (node (lf 59928820162629) (lf 900819986267308086) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1062924286098145288) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 878300893584719896) (lf 9076770962947600744504) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8855337958876459368472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 1080987063388209230) (lf 1728659) (lf 1728659)) (node (lf 1657386792527921232) (lf 1153051256106614792) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 972861642219094152) (lf 1135001675037114412) (lf 1153051262549065832) (lf 972861642219094152)) (node (lf 8389107757) (lf 6715398563727063498796) (lf 8389107757) (lf 8389107757)) (node (lf 15101272217) (lf 2056224) (lf 15101272217) (lf 15101272217)) (node (lf 1693418338862694456) (lf 8707691946493453205524) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 57728185999399) (lf 1135014320695902262) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821735768159698950) (lf 8265006131814288850990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 1130517868967493702) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 1044943972181000224) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 140753461166112) (lf 1204363)) (node (lf 8560118005452542083208) (lf 1135014321366990912) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 8855446057362144362542) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 140754334449752) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3244397) (lf 130855172161606) (lf 13624254603)) (node (lf 101716973740181) (lf 7379472332187444281368) (lf 101716973740181) (lf 101716973740181)) (node (lf 936861435992506508) (lf 7527172407557188288576) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507057873101) (lf 129751499767816) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282175639) (lf 1080947480969371672) (lf 1153040265016705092) (lf 12282175639)) (node (lf 4362543129) (lf 7379472340983537303592) (lf 4362543129) (lf 4362543129)) (node (lf 65426915254295) (lf 1130534357481406472) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662515) (lf 8707836057283482812428) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351843) (lf 1080959575597277230) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 7379562415175108132908) (lf 1581247) (lf 1581247)) (node (lf 8389402717) (lf 16845684774) (lf 8389402717) (lf 8389402717)) (node (lf 210014640521278) (lf 7674674279463350894614) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 7969876235535350530084) (lf 10000343173)) (node (lf 11068316684945203691532) (lf 112155421147203) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119311039013063) (lf 7527172400960118521908) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911047) (lf 6789032397843495747592) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301723143) (lf 3449251) (lf 17181638744) (lf 5301723143)) (node (lf 31339772698647) (lf 9297942723055982067736) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843434573) (lf 9298122889031309770816) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368015970476) (lf 8560172030501967134728) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 31338296188951) (lf 918841537642201128) (lf 9076770970644182138950) (lf 31338296188951)) (node (lf 864792845361676440) (lf 7896026211044618059816) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 135804116164759) (lf 1130493676355878932) (lf 135804116164759) (lf 135804116164759)) (node (lf 974963) (lf 135249460641806) (lf 974963) (lf 974963))) (node (node (lf 6641602578041397330052) (lf 107214463942708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441922748) (lf 9298077842039919706156) (lf 140750441922748) (lf 140750441922748)) (node (lf 12986944728738600517664) (lf 16846094424) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3416479) (lf 1107976775717404704) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617434119) (lf 3178833) (lf 7674674288259443916838) (lf 2617434119)) (node (lf 11142328842320922066958) (lf 131948912164931) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560262142083443769540) (lf 9298122882434240004148) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388457) (lf 8559964864919107715080) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10035389081661311385608) (lf 3506559) (lf 1153029269094957112) (lf 10035389081661311385608)) (node (lf 135802102669479) (lf 8855256894083166552088) (lf 135802102669479) (lf 135802102669479)) (node (lf 7584096337) (lf 963882476215320652) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796782) (lf 9002947931467330224136) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84628054252200188107194376) (lf 900814488306475052) (lf 1153051260938453072) (lf 84628054252200188107194376)) (node (lf 1564843) (lf 8265060171711282511912) (lf 1564843) (lf 1564843)) (node (lf 6510288969) (lf 1130511268676403222) (lf 6510288969) (lf 6510288969)) (node (lf 1112522164304265398) (lf 1153055654555844622) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 127005875364007) (lf 918841538581725238) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940559313576148996) (lf 8264952088618760306734) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876163) (lf 140749836845083) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 972878680487821344) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4899151881) (lf 3408225) (lf 129754720993336) (lf 4899151881)) (node (lf 12282388627) (lf 1135030264486920288) (lf 12282388627) (lf 12282388627)) (node (lf 100344237589254090412032012) (lf 9298059833138968330294) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 6789140484234552836104) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190675) (lf 864780748853870616) (lf 8560181070686570725444) (lf 99516071190675)) (node (lf 31339772813353) (lf 8265060162915189489688) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564352149) (lf 9298167937122211463254) (lf 14564352149) (lf 14564352149)) (node (lf 141303419363561) (lf 78074720927756) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1212556) (lf 819750800632234030) (lf 1212556) (lf 1212556)) (node (lf 16980123837) (lf 8264925065921484406828) (lf 16980123837) (lf 16980123837)) (node (lf 778333) (lf 108856349032475) (lf 778333) (lf 778333)) (node (lf 2056435) (lf 8707754996888236507156) (lf 2056435) (lf 2056435))) (node (node (lf 57727112224777) (lf 918839882200670272) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023044231) (lf 7896107279136445759534) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258149) (lf 1130534361642156102) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 1044949469739221024) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 548883) (lf 3457327) (lf 140751447654432) (lf 548883)) (node (lf 128104447402149) (lf 963875879145463872) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575395639430) (lf 7896125293534955274286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 1130531063778312272) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370117) (lf 3539297) (lf 108864805060676) (lf 110511187370117)) (node (lf 29140480991253) (lf 6715371531134182948888) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724082885) (lf 9298077847537477845046) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722662957) (lf 91268592222216) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 12147957909) (lf 918817891968114712) (lf 7969930296323065118788) (lf 12147957909)) (node (lf 4362543159) (lf 1080947480969461784) (lf 4362543159) (lf 4362543159)) (node (lf 14564237461) (lf 1130485978969063432) (lf 14564237461) (lf 14564237461)) (node (lf 141303419347153) (lf 90169349013516) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12751913102) (lf 878307492130979886) (lf 12751913102) (lf 12751913102)) (node (lf 16980091053) (lf 7527082324569524437036) (lf 16980091053) (lf 16980091053)) (node (lf 778267) (lf 138004279394336) (lf 778267) (lf 778267)) (node (lf 1711436585662906428) (lf 10066591766) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 107763145932836) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 963880282359513160) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 7896026217641687826484) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 140754334580840) (lf 7047274535) (lf 7047274535))) (node (node (lf 3020005381) (lf 3375473) (lf 127557308317776) (lf 3020005381)) (node (lf 134702591025317) (lf 8855211858086892765208) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535523106831) (lf 918839882334961728) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823949) (lf 7231952413996934955016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782145171) (lf 774711505823563816) (lf 1153052359644790852) (lf 118209782145171)) (node (lf 106115288719513) (lf 7084333443002902364200) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038939215151126) (lf 1130504670935449612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679221) (lf 9529720846) (lf 7852679221) (lf 7852679221))) (node (node (lf 29140078370853) (lf 864790095440904244) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806208975238779568160) (lf 8855301941074556616748) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 794719) (lf 1130531060959739942) (lf 794719) (lf 794719)) (node (lf 141304224555201) (lf 1153035863883120662) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 101166210285606) (lf 13221601413)) (node (lf 95119232770189) (lf 1080976071694614604) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 918833285265195060) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 1152999579059339272) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739465) (lf 3391869) (lf 130857722298476) (lf 1006739465)) (node (lf 93694038668630720082395158) (lf 810731501045317656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192783) (lf 7896125307828606435400) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 7674737322161552801800) (lf 7584211023) (lf 7584211023))) (node (node (lf 31338296188949) (lf 1134999473395925027) (lf 1153052359779008582) (lf 31338296188949)) (node (lf 516147) (lf 7896071247040891846696) (lf 516147) (lf 516147)) (node (lf 9076798002144061571222) (lf 1130512368053829652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 8707745986390446866446) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368103) (lf 1008905279020490804) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 8265105209906579554348) (lf 581699) (lf 581699)) (node (lf 141302345490649) (lf 16846340214) (lf 141302345490649) (lf 141302345490649)) (node (lf 3383707) (lf 13959299104) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 8707800042780114944038) (lf 11208302727)) (node (lf 1071961176664260774) (lf 1008923970718318659) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8560262142083443753096) (lf 7527136373262611120182) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8855486620552901755048) (lf 9127067656) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1543675923) (lf 774702703288090648) (lf 8560226100085774745656) (lf 1543675923)) (node (lf 105015642742935) (lf 7896071238244798824472) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353737) (lf 8855401037858544992332) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 9002983960264349253640) (lf 1974385) (lf 1974385))) (node (node (lf 119307280507017) (lf 963864889196724268) (lf 8707908156658962727000) (lf 119307280507017)) (node (lf 1126004373065187498) (lf 1134999473396236328) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101272279) (lf 1130537656955863062) (lf 15101272279) (lf 15101272279)) (node (lf 7986815033) (lf 1062930883167911956) (lf 7986815033) (lf 7986815033))) (node (node (lf 8486322021408760414342) (lf 963870381587324982) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 8264961095818015064110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 1130522266879852612) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 972885277557686304) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1108004263508508704) (lf 1204357)) (node (lf 101716168319113) (lf 1008913531800387648) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 963865983540903982) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1130538760359821392) (lf 15638241477) (lf 15638241477))) (node (node (lf 900803497552822404) (lf 3309923) (lf 134153572876356) (lf 900803497552822404)) (node (lf 64325255864341) (lf 7895963151853741735960) (lf 64325255864341) (lf 64325255864341)) (node (lf 112713566560397) (lf 1135007169977630774) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792429613) (lf 1153012773199069192) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1220741) (lf 963853888912908312) (lf 9002947964452679057476) (lf 1220741)) (node (lf 35737953542169) (lf 9298122867041077215256) (lf 35737953542169) (lf 35737953542169)) (node (lf 118761350267028) (lf 1130504670667014152) (lf 118761350267028) (lf 118761350267028)) (node (lf 1153054011597586640) (lf 17181016076) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 122058542596238) (lf 95662746656814) (lf 122058542596238) (lf 122058542596238)) (node (lf 4362592303) (lf 9297969755648862617644) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 138005219033120) (lf 1827019) (lf 1827019)) (node (lf 141304224653501) (lf 7305658333195195957270) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 127554355527716) (lf 4630585349)) (node (lf 15772016811) (lf 1008916280780783688) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 7379562419573154644020) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 1130537662861443182) (lf 7986798631) (lf 7986798631))) (node (node (lf 11610988677) (lf 3506545) (lf 135253889826896) (lf 11610988677)) (node (lf 9002857885867424759972) (lf 7084333434206809341976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100948774286038799349235726) (lf 9298077853035035983936) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057627309) (lf 8560117987306438590472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7896026202252887867526) (lf 819747502097350696) (lf 8560226107782356140102) (lf 7896026202252887867526)) (node (lf 101716973658265) (lf 9297942731852075089960) (lf 101716973658265) (lf 101716973658265)) (node (lf 122610110881991) (lf 1130537656284774412) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549875) (lf 6789140487533087719438) (lf 16980549875) (lf 16980549875))) (node (node (lf 88255274414891845003001860) (lf 900818886352986164) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047669792) (lf 8265042159511796252716) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15101321431) (lf 1130538757541249062) (lf 15101321431) (lf 15101321431)) (node (lf 141304157438144) (lf 11006148640) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1105927) (lf 3490125) (lf 118758396592166) (lf 1105927)) (node (lf 1062952877763674276) (lf 1135019264605519939) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 9298077846437966217268) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161865) (lf 1153002877594271752) (lf 7584161865) (lf 7584161865))) (node (node (lf 5435940873) (lf 3506557) (lf 17181818990) (lf 5435940873)) (node (lf 93696104730989123407757334) (lf 9297969744653746339864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5436448841) (lf 1008916274136858696) (lf 5436448841) (lf 5436448841)) (node (lf 61030076637231) (lf 9002902895471056437256) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 48932092846101) (lf 810742501865848876) (lf 8707836094666878156880) (lf 48932092846101)) (node (lf 417819) (lf 900812289685913640) (lf 417819) (lf 417819)) (node (lf 1777753) (lf 1130537656821645332) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 8781587005880947834894) (lf 7986667575) (lf 7986667575))) (node (node (lf 88859811120682653817520134) (lf 1135006070465912884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 9298167914032467279916) (lf 1630403) (lf 1630403)) (node (lf 140752589668568) (lf 1130517868027969592) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293449) (lf 15972810784) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3178841) (lf 8707908129171172032550) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 1135024764781297750) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 8855301946572114755638) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 936823494652723208) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 878297595049787416) (lf 9076734934150581715000) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 900803493592891416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131956429430984) (lf 1008923970718318670) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129722695761) (lf 9076842994153359736840) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119309428007061) (lf 1080958479508570156) (lf 1153052360986968152) (lf 119309428007061)) (node (lf 8389140541) (lf 9298167911833444024360) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509721) (lf 137999715434528) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852466233) (lf 114359142055956) (lf 7852466233) (lf 7852466233))) (node (node (lf 22542605918217) (lf 1008913531129298998) (lf 22542605918217) (lf 22542605918217)) (node (lf 98530627489893313900199942) (lf 7527136368864564609070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990851) (lf 1130537660042870852) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 140750642249760) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1071986461069115424) (lf 1204359)) (node (lf 828755251310133384) (lf 1135012667535654947) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453641) (lf 8265105211006091182126) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 1130534362850115672) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812294652502148) (lf 3309929) (lf 118760544075846) (lf 900812294652502148)) (node (lf 93091568025198314593337364) (lf 6641602569237720039448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306155323533) (lf 8855446061760190873654) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623630630956) (lf 114358336749576) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 84023517546404981246148614) (lf 1008913529116033048) (lf 8707836088069808390212) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 6641602578033813061672) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 1130522262853320712) (lf 1761367) (lf 1761367)) (node (lf 13651122103080490516530) (lf 8707754992490189996044) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 6510092321) (lf 1008901980485607470) (lf 6510092321) (lf 6510092321)) (node (lf 516143) (lf 7896026213243641315372) (lf 516143) (lf 516143)) (node (lf 2056395) (lf 1130533259848810532) (lf 2056395) (lf 2056395)) (node (lf 1139548161054703804) (lf 130851950936086) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 135250937036836) (lf 4630683653)) (node (lf 59926403964965) (lf 1135017068199903304) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 8265006135112823734324) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 140754334679156) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3375481) (lf 130856380121176) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 7895990173451506008088) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1712209) (lf 1135012667535769664) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 7305793433487435923464) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 31337759301653) (lf 900827139132686376) (lf 8707836089169320017990) (lf 31337759301653)) (node (lf 864792845495992472) (lf 9297969753449839362088) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804250415255) (lf 1130485979774369812) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 114358739402766) (lf 16980549813) (lf 16980549813))) (node (node (lf 99517145063557) (lf 918841538447507508) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115624304824) (lf 7896125292435443646508) (lf 106115624304824) (lf 106115624304824)) (node (lf 53332287299617) (lf 16845946950) (lf 53332287299617) (lf 53332287299617)) (node (lf 3187075) (lf 140748494503968) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 135251071254566) (lf 4764803079)) (node (lf 1433647) (lf 123156241842254) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 1135006070466002996) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404873) (lf 7305586267904576503816) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436088333) (lf 3408255) (lf 7674728341350577111096) (lf 5436088333)) (node (lf 105015777091751) (lf 819738700300075032) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192777) (lf 9298122893429356281928) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 8560226073697495678984) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 48932092846089) (lf 864785697394393132) (lf 9076843033735778336848) (lf 48932092846089)) (node (lf 1548459) (lf 9298059825442386935848) (lf 1548459) (lf 1548459)) (node (lf 5973401673) (lf 1130494776001740822) (lf 5973401673) (lf 5973401673)) (node (lf 135805928128694) (lf 1153040261392826382) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 127005338443943) (lf 878307492667850806) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940561512800755778) (lf 7527082325669036064814) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892581) (lf 1130534360702631992) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 882806686598234144) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3391835) (lf 114361557975096) (lf 1122313)) (node (lf 12282405043) (lf 1080987068958376032) (lf 12282405043) (lf 12282405043)) (node (lf 44535388872717) (lf 7896107283534492270646) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1071931485487104008) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182836929063844724740) (lf 819744752580083736) (lf 1153056756886061112) (lf 10182836929063844724740)) (node (lf 9076653868811560468630) (lf 9298059816646293913624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 1135030259721961550) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 1153052355618258952) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972878684850651272) (lf 1135001672419401772) (lf 1153052362060709992) (lf 972878684850651272)) (node (lf 12953559221) (lf 7084333445201925619756) (lf 12953559221) (lf 12953559221)) (node (lf 14564270233) (lf 138001057775648) (lf 14564270233) (lf 14564270233)) (node (lf 1693418338057388088) (lf 1153022669609173012) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 57727112241161) (lf 900825483422728227) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 8855301942174068244526) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 1130522267014070342) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 1062958370958917664) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 140753863868448) (lf 1335435)) (node (lf 1044936279962468488) (lf 918844280247222339) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852101) (lf 9298167915131978907694) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 1130533264412213352) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3309933) (lf 134153707094086) (lf 11476787339)) (node (lf 134702591025331) (lf 7527046284777389129752) (lf 134702591025331) (lf 134702591025331)) (node (lf 1062963875027697804) (lf 900825483825446976) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507057873069) (lf 130851011411976) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14429659287) (lf 1080971123154092056) (lf 8707908145663846449220) (lf 14429659287)) (node (lf 3825541145) (lf 7527046293573482151976) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 1130537656016338952) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880275) (lf 1153040261258608652) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368227) (lf 1080971124630487086) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 7527136367765052981292) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1130504672680280102) (lf 8389369933) (lf 8389369933)) (node (lf 210014103650366) (lf 7969876227838769135638) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 1153029267752779812) (lf 11074084997)) (node (lf 11068532865973856059428) (lf 112163272900684) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035271) (lf 900818886755680308) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 8707493781512778776584) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301985295) (lf 3506553) (lf 129757942218856) (lf 5301985295)) (node (lf 65424767508519) (lf 6715425574329711493144) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436465229) (lf 8855446067257749012544) (lf 5436465229) (lf 5436465229)) (node (lf 9298226494919463764140) (lf 8707745983091911983112) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 48930482233367) (lf 107213658636328) (lf 1153040265150922822) (lf 48930482233367)) (node (lf 516157) (lf 9297978760649094119464) (lf 516157) (lf 516157)) (node (lf 135804653068487) (lf 1130494775867523092) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986896951) (lf 17181032462) (lf 7986896951) (lf 7986896951))) (node (node (lf 8412526040113757855906) (lf 963869287243235380) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140750441922744) (lf 963864884029276204) (lf 140750441922744) (lf 140750441922744)) (node (lf 12986944728738600452128) (lf 16846225512) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3449251) (lf 140748628738080) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 3211601) (lf 7674728331454972461094) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 131954482479182) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7969930299079227113608) (lf 8855446060660679245876) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 8707538817509052563464) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1225023080049508360) (lf 3539327) (lf 7674737348549831868472) (lf 1225023080049508360)) (node (lf 135802102669463) (lf 9297978751853001097240) (lf 135802102669463) (lf 135802102669463)) (node (lf 101553901350691461298487368) (lf 1008918473160114252) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1080995317913796782) (lf 9076734907762302648328) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84122774184073) (lf 900827139401121836) (lf 9076870055333542608976) (lf 84122774184073)) (node (lf 2056383) (lf 8855355982071061905448) (lf 2056383) (lf 2056383)) (node (lf 53332287234073) (lf 1130512368188047382) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986913385) (lf 1153056754067488782) (lf 7986913385) (lf 7986913385))) (node (node (lf 127005875298439) (lf 100066497511478) (lf 127005875298439) (lf 127005875298439)) (node (lf 11953940561512599404548) (lf 7084369475098456277038) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876131) (lf 140754334187576) (lf 1876131) (lf 1876131)) (node (lf 3162391) (lf 1062950674377408544) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4899282953) (lf 3440993) (lf 130854232637496) (lf 4899282953)) (node (lf 16308953267) (lf 1135039058432458864) (lf 16308953267) (lf 16308953267)) (node (lf 100344827885064449117683724) (lf 918834384776822838) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 7305649318299359805448) (lf 1941613) (lf 1941613))) (node (node (lf 10268876947) (lf 864774695835664408) (lf 8707755023276515573828) (lf 10268876947)) (node (lf 31339772813337) (lf 8855355973274968883224) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443400389) (lf 9298239994716249522262) (lf 16443400389) (lf 16443400389)) (node (lf 132507192074449) (lf 738667307118886924) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1540244) (lf 819750794189783086) (lf 1540244) (lf 1540244)) (node (lf 12685058221) (lf 9297942734051098345516) (lf 12685058221) (lf 12685058221)) (node (lf 761939) (lf 138001997414432) (lf 761939) (lf 761939)) (node (lf 2056427) (lf 1153030366190682132) (lf 2056427) (lf 2056427))) (node (node (lf 57728185999369) (lf 918841539252813888) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575462789314) (lf 8265042160611307880494) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852630117) (lf 1130537660177088582) (lf 7852630117) (lf 7852630117)) (node (lf 3457321) (lf 1062963868517138464) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 1044953867785797664) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 963877535526600768) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 8265060175009817395246) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1130533262801600592) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111941) (lf 3162467) (lf 114362363281476) (lf 110512261111941)) (node (lf 64324987412517) (lf 7084306412609045069848) (lf 64324987412517) (lf 64324987412517)) (node (lf 130306155323595) (lf 963870381587415094) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930637) (lf 7305658325498614562824) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1253525) (lf 918841536568459288) (lf 8560226106682844512324) (lf 1253525)) (node (lf 3825655849) (lf 1134990677303214104) (lf 3825655849) (lf 3825655849)) (node (lf 16443449493) (lf 137997836353544) (lf 16443449493) (lf 16443449493)) (node (lf 141303419314385) (lf 107761535320076) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14899396750) (lf 900815593925050414) (lf 14899396750) (lf 14899396750)) (node (lf 2072765) (lf 7896017206044386557996) (lf 2072765) (lf 2072765)) (node (lf 680011) (lf 138004547862560) (lf 680011) (lf 680011)) (node (lf 1711436585126035516) (lf 1062931982679539734) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 872488965) (lf 3506497) (lf 108862657576996) (lf 872488965)) (node (lf 11745468587) (lf 963880277192015939) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 8264961099116549947444) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927751) (lf 1130534364192292972) (lf 7449927751) (lf 7449927751))) (node (node (lf 5167751181) (lf 3408241) (lf 129756331606096) (lf 5167751181)) (node (lf 134702591025301) (lf 9297933715856727310360) (lf 134702591025301) (lf 134702591025301)) (node (lf 61028331806735) (lf 7896125303430559924288) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 7305739390291907379208) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282159239) (lf 783718705078321192) (lf 1153055658179723332) (lf 12282159239)) (node (lf 101717107875993) (lf 7379481348182792060968) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511405016791359471638) (lf 1130517865075179532) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329415221) (lf 828740400520101902) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29140078338053) (lf 864790088998453300) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047702584) (lf 9298023798844391161900) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054863) (lf 1130533259983028262) (lf 6376054863) (lf 6376054863)) (node (lf 141303419248833) (lf 1153040261929697302) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 107763280150566) (lf 11074183301)) (node (lf 130303739125901) (lf 1080976068271767619) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311039013061) (lf 7896125296833490157620) (lf 119311039013061) (lf 119311039013061)) (node (lf 1908841) (lf 666607513789169672) (lf 1908841) (lf 1908841))) (node (node (lf 2214715405) (lf 3416479) (lf 135255768875116) (lf 2214715405)) (node (lf 93696104730989123407855654) (lf 7896017195049270280216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223439) (lf 8855355999663247949896) (lf 6510223439) (lf 6510223439)) (node (lf 7584210991) (lf 7969885227341442498568) (lf 7584210991) (lf 7584210991))) (node (node (lf 48930482233365) (lf 1134999476013858856) (lf 1153055658313941062) (lf 48930482233365)) (node (lf 516139) (lf 8265006128515753967656) (lf 516139) (lf 516139)) (node (lf 9076770979996205891734) (lf 1130522263658627092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986896983) (lf 1153029266276384782) (lf 7986896983) (lf 7986896983))) (node (node (lf 30239724216359) (lf 1008913530995081268) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 8855401020266358947884) (lf 614467) (lf 614467)) (node (lf 141302345490641) (lf 2097403) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178761) (lf 14496235552) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 9002947947960004640806) (lf 13355786375)) (node (lf 1071952929991475342) (lf 1008923977362178134) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1663051) (lf 864791189248278582) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 828737101985218568) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10134659219) (lf 878296495538143256) (lf 8707800052675719594040) (lf 10134659219)) (node (lf 135802505322663) (lf 8265006119719660945432) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159329734856) (lf 9298122895628379537484) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129856946281) (lf 9076770936559321677832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119309428007063) (lf 963864884029186092) (lf 1153049062452035672) (lf 119309428007063)) (node (lf 1548349) (lf 8265105207707556298792) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 1130538756467507222) (lf 14564384969) (lf 14564384969)) (node (lf 7986683961) (lf 140747420729364) (lf 7986683961) (lf 7986683961))) (node (node (lf 8486322024707295297670) (lf 963877534855512118) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 8855256906177794457646) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1130531062973005892) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 1044942872669356064) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 140751984590880) (lf 1335429)) (node (lf 128105521160357) (lf 1080969474624847936) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 1008901980485697582) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 140754334384208) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812293645844612) (lf 3342691) (lf 135253084520516) (lf 900812293645844612)) (node (lf 64324987297813) (lf 8264898033328603856920) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886871693) (lf 8265105215404137693238) (lf 130305886871693) (lf 130305886871693)) (node (lf 59930162339885) (lf 101164197019656) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1482901) (lf 963877532842246168) (lf 9076734940747651481668) (lf 1482901)) (node (lf 4362543157) (lf 8855446045267516456984) (lf 4362543157) (lf 4362543157)) (node (lf 134154915823764) (lf 1130511267736879112) (lf 134154915823764) (lf 134154915823764)) (node (lf 1990771) (lf 7674674273965792755724) (lf 1990771) (lf 1990771))) (node (node (lf 4362346521) (lf 107214061289518) (lf 4362346521) (lf 4362346521)) (node (lf 532543) (lf 7084369473998944649260) (lf 532543) (lf 532543)) (node (lf 2056415) (lf 17181925408) (lf 2056415) (lf 2056415)) (node (lf 1153060609606975724) (lf 101165136543766) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 129753378816036) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 1080973872671359048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 7527136372163099492404) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 1130538762373087342) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472325) (lf 3539313) (lf 17181573200) (lf 13758472325)) (node (lf 9002857885867424759956) (lf 7379481339386699038744) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100949364644900102929465358) (lf 963875879145553984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 8707691939896383438856) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1253401) (lf 864783498371137576) (lf 8707800060372300988486) (lf 1253401)) (node (lf 106115288604825) (lf 7084360464600666636328) (lf 106115288604825) (lf 106115288604825)) (node (lf 135804653084887) (lf 140754333827084) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664576181) (lf 8781388847497343172622) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88255274414894044026257412) (lf 900827139937992756) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187618913452064) (lf 8855337969871575646252) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1843423) (lf 140754334040102) (lf 1843423) (lf 1843423)) (node (lf 1157563658807279808) (lf 828752495148040224) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1006706695) (lf 3359055) (lf 127554489745446) (lf 1006706695)) (node (lf 1062944631225090188) (lf 1135019269370642508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502109321) (lf 963869282075787316) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584161833) (lf 6124994647185017716744) (lf 7584161833) (lf 7584161833))) (node (node (lf 5436088335) (lf 3539325) (lf 17181868148) (lf 5436088335)) (node (lf 101717107957927) (lf 7084369463003828371480) (lf 101717107957927) (lf 101717107957927)) (node (lf 62128917192781) (lf 1080973869248528456) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 9076689871766028861448) (lf 7449927759) (lf 7449927759))) (node (node (lf 31338296188937) (lf 878300894926897196) (lf 8781623070961850581072) (lf 31338296188937)) (node (lf 11584834534455200006170) (lf 7896107275837910876200) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332287348809) (lf 1130538756333289492) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805189939383) (lf 9002947934765865107470) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88859811120685952352403462) (lf 864791188308672547) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 6715425586424339398702) (lf 1663171) (lf 1663171)) (node (lf 140752589668560) (lf 1130522266074546232) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326217) (lf 16375513120) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3211609) (lf 1153049059096592422) (lf 11208417415)) (node (lf 1466419) (lf 1135024762163740739) (lf 1466419) (lf 1466419)) (node (lf 1053954476615417994) (lf 9298023804341949300790) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 972852292208558088) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 810737553325326360) (lf 1153035866164822072) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 7896107267041817853976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761491) (lf 1080981565829988430) (lf 1761491) (lf 1761491)) (node (lf 1657386792662171728) (lf 1153049057083326472) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 119309428007049) (lf 1080958476085649452) (lf 1153055659521900632) (lf 119309428007049)) (node (lf 4094074925) (lf 9298239969427482083368) (lf 4094074925) (lf 4094074925)) (node (lf 119311441666201) (lf 137999849668640) (lf 119311441666201) (lf 119311441666201)) (node (lf 7047159865) (lf 118757188632596) (lf 7047159865) (lf 7047159865))) (node (node (lf 57727112241189) (lf 1080963977066709046) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217785703672605851654) (lf 864786791201767470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 1130538759554515012) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 936857579513495584) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 140753326932000) (lf 1335431)) (node (lf 1044936279962468516) (lf 1135012670153392192) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745223) (lf 8855401021365870575662) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 1130537661385048152) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3178861) (lf 127556637229126) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 6715389545532692463640) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130305886822541) (lf 9298167919530025418806) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824868412175078228012) (lf 118756383326216) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893331) (lf 1080947480969109528) (lf 9002983993249698086980) (lf 10268893331)) (node (lf 35737953443865) (lf 6715389554328785485864) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426915254343) (lf 1130531058946473992) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577896691) (lf 8707800028486463782924) (lf 16577896691) (lf 16577896691))) (node (node (lf 303139) (lf 1008913530592428078) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 8264961094718503436332) (lf 12953575607) (lf 12953575607)) (node (lf 137453853360330) (lf 1130537657895387172) (lf 137453853360330) (lf 137453853360330)) (node (lf 210014640652382) (lf 135249997512726) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 17181212708) (lf 4630814725)) (node (lf 59926403964941) (lf 1135017065582231619) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 8855301945472603127860) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 140754334695542) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3408249) (lf 134154915053656) (lf 1171471)) (node (lf 1499191) (lf 8264925054926368129048) (lf 1499191) (lf 1499191)) (node (lf 44535523156041) (lf 8265105220901695832128) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368016167084) (lf 7674728314962298044424) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 48929945346069) (lf 918826688060915747) (lf 8781623065464292442182) (lf 48929945346069)) (node (lf 833265998702641304) (lf 7084369471799921393704) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804116164807) (lf 81366008160276) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980596) (lf 118756785979406) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 125906229469349) (lf 98966985883700) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 8265060173910305767468) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600517712) (lf 16846028880) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293443) (lf 11140382752) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3490127) (lf 17181229094) (lf 2617368583)) (node (lf 61026049777679) (lf 123151745400899) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 8265105214304626065460) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 7674521149379438624776) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5436088329) (lf 3441023) (lf 7969876246530466807864) (lf 5436088329)) (node (lf 135802505339063) (lf 7896026202248525037592) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510223433) (lf 9298167929425630068808) (lf 6510223433) (lf 6510223433)) (node (lf 132507192058031) (lf 8707800026287440527368) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84628054252200188107210772) (lf 864785690951942188) (lf 1153049061915164752) (lf 84628054252200188107210772)) (node (lf 2056381) (lf 918826688195428392) (lf 2056381) (lf 2056381)) (node (lf 48934106505241) (lf 16845553686) (lf 48934106505241) (lf 48934106505241)) (node (lf 1112522164304265398) (lf 1153049057485979662) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100616656707719) (lf 900819985864613942) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953832472922519257092) (lf 810743595673223214) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925349) (lf 1130537659237564472) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 891813885987192864) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4899020805) (lf 3318163) (lf 118759604551736) (lf 4899020805)) (node (lf 12148170899) (lf 1135030262339436640) (lf 12148170899) (lf 12148170899)) (node (lf 59928551661581) (lf 8265042165009354391606) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 140746615422984) (lf 16040943819) (lf 16040943819))) (node (node (lf 1243022085866012676) (lf 819738699561877528) (lf 7674737355146901635140) (lf 1243022085866012676)) (node (lf 1515577) (lf 918817892102406168) (lf 1515577) (lf 1515577)) (node (lf 14564352197) (lf 1135039055815114830) (lf 14564352197) (lf 14564352197)) (node (lf 141303419363565) (lf 1153055654153191432) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12684796045) (lf 1135014320024813612) (lf 1153056760107286632) (lf 12684796045)) (node (lf 12953559213) (lf 7379481350381815316524) (lf 12953559213) (lf 12953559213)) (node (lf 123709622395033) (lf 107756703186971) (lf 123709622395033) (lf 123709622395033)) (node (lf 1693417238545760312) (lf 1153029266679037972) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 31338833158153) (lf 900825483422752832) (lf 31338833158153) (lf 31338833158153)) (node (lf 118210990497927) (lf 9298023799943902789678) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 1130531063107223622) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 140750776483872) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597579) (lf 3375425) (lf 91270471270436) (lf 1597579)) (node (lf 1044936279962452104) (lf 109962102161480) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874309) (lf 7084369478396991160372) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1130534363923857512) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3244399) (lf 135253218738246) (lf 13624270987)) (node (lf 134702322573461) (lf 774702704026288152) (lf 134702322573461) (lf 134702322573461)) (node (lf 1062962225558880396) (lf 8265042170506912530496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127639757) (lf 134149546344456) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782161559) (lf 1134996726496591896) (lf 9076843027138708570180) (lf 118209782161559)) (node (lf 106115288719541) (lf 8855211866882985787432) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 1130538755527983112) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880243) (lf 1153051256375050252) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400995) (lf 1135002771931029550) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 864785691690139692) (lf 1564855) (lf 1564855)) (node (lf 1826911) (lf 1130511269750145062) (lf 1826911) (lf 1826911)) (node (lf 1720439936224313406) (lf 8707745990788493377558) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 7969885242734605287460) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 963882476215304259) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614601) (lf 8265042163909842763828) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 78074452492296) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222795) (lf 3187075) (lf 134155988795496) (lf 11745222795)) (node (lf 65424767508503) (lf 7084360455804573614104) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750412361) (lf 9298167925027583557696) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007367613317292) (lf 9002893888271801679880) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 31337759301641) (lf 1008898686447255592) (lf 8707908146763358076998) (lf 31337759301641)) (node (lf 499763) (lf 7379562412976084877352) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 16845537300) (lf 135804116066455) (lf 135804116066455)) (node (lf 974951) (lf 7674674275065304383502) (lf 974951) (lf 974951))) (node (node (lf 8412490009117514285188) (lf 963869282075697204) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441906360) (lf 1008900880974069804) (lf 140750441906360) (lf 140750441906360)) (node (lf 12986944728738332016672) (lf 16846258284) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3482023) (lf 12348489760) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3244369) (lf 1153029267886997542) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 138546787237955) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560226109437932765320) (lf 9298167918430513791028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 1153003977105915912) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1225023081257484300) (lf 756694357796782104) (lf 7969885253729721565240) (lf 1225023081257484300)) (node (lf 100617327796375) (lf 7379562404179991855128) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709085556937) (lf 1080976068271784012) (lf 123709085556937) (lf 123709085556937)) (node (lf 131957436268718) (lf 1153035862943596552) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 101715094462613) (lf 918828892922937388) (lf 1153052360450097232) (lf 101715094462613)) (node (lf 1466539) (lf 9298077839840896450600) (lf 1466539) (lf 1466539)) (node (lf 6510288921) (lf 1130517865746268182) (lf 6510288921) (lf 6510288921)) (node (lf 7986913369) (lf 8707538824106122330132) (lf 7986913369) (lf 7986913369))) (node (node (lf 6715398561535624495238) (lf 100060793167926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758963909) (lf 7379517380278345973806) (lf 13758963909) (lf 13758963909)) (node (lf 1925351) (lf 1130512371275055172) (lf 1925351) (lf 1925351)) (node (lf 3277079) (lf 140749836845088) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605869319544422404) (lf 3473761) (lf 134152767569976) (lf 79791760605869319544422404)) (node (lf 16308920467) (lf 1135039055815114819) (lf 16308920467) (lf 16308920467)) (node (lf 100344827939109294114947084) (lf 7896125297933001785398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930667) (lf 7969732104954111623176) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12147925139) (lf 878307490654584856) (lf 9002902928456405270596) (lf 12147925139)) (node (lf 3825655861) (lf 9298077831044803428376) (lf 3825655861) (lf 3825655861)) (node (lf 14161584277) (lf 9298240000213807661152) (lf 14161584277) (lf 14161584277)) (node (lf 141303419363537) (lf 747674506507845644) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1540236) (lf 878301994572759086) (lf 1540236) (lf 1540236)) (node (lf 1548469) (lf 6715425585324827770924) (lf 1548469) (lf 1548469)) (node (lf 761931) (lf 114354578259995) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 1153035863748902932) (lf 2072701) (lf 2072701))) (node (node (lf 10920940896786378424328) (lf 105564055650368) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 963880284776317062) (lf 8855337970971087274030) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 1130538759688732742) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 1071971067906097184) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p35483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a23e2c7bd10c91ed61bc817e8d2f20d443b87ee8c970ddc8f94649905e23044374587905e2304449422589c6137c2e485c7096a27d44058af30f6a1e9436f87f30d8e0e54238822519a2476c2c391831751161e11186892345089636383950b5602f43ce88d111aa23643e287bb0f7e229446188b1100a215437886ef04ba12c4257864f0c92192c1a082250afe161c34b87850ed242d23f9cc0117f2476c36291cf23062dda3dac7ab0312062c03480c3012e1c561c3817e8d2f0f1412f825d0332017c1a582230d2e225c3da87f31072221c0e683f10ba60adc3a185150e1e1c543aa876922d52bce6678bff017a16ac1ca86d10f3a234446c87c50f7e207c461880510aa12bc2bf8af3194209741a083a707560c148e68c7895e71e9466c8a2f18820dd48c883b516a60c7c63c81c704bd28be39483710f09202e4fa84e309be47fc3d2880b23060de48fb83b505ee48941bc866b16a60bdc5d78379145e31040dd9223034a0c94579809500f239e2405d1ff10160dd433550b386f20ed2405c80b0b8e137c27189f523fe1e9490d85c906f20ed419183250cd2460c25a91f702fe025424a920d24321a2474d90b3217a05443279200a43328d46218b550376193c0d2902ca41b2c6c54d864f00f23a62405d1ff06f227d48ff880b05ee0ed2405c80b025e171c26f84e313ea47fc3d284b5230605fc24a83b5065e19a4900864f243242f43448cd1241a31ea90ccba9172248363a19218a40348045a6480b89be47fc3d285c713ea486c12a85c9076a202c0f48336901712d48c1817f0926202c61e8c43241a2e0a405d18310161d0c6398b9118f6483636291db239d202e8c1880b18e62e4463d86c5240e1a248d9d20d0ddd202e0be80f3230609c44058cd117521ca41b88689052a1e0c40788bb1191202e138839308e2481c90888d111ae192432587c50f7a202c45a881505920b1c02d819903961fcc3da882d23661ca43b48a3707aa42228d9c17d01e60a543b9836f027a46ca912d1910646488a38cc77b0e32165a911cccf19b2310463c85ab02fa1ca41b883930e8609c4079879b052a2344469880aa443089c132521f8c66198290dd1ff0f4a27d427184df0b923f1c90d9191243e3f249108fcf0ebe3f4431986610bb21db43a983231f7d488630587370bc2198290fc7690ec61dbc7e78fd11f7e1c5c1918737243b17543a9521b8b923f1c6b991ff09c6137c2e386691f921da43b78fcf1f7e0ecc0bf817d091214042cb466b821e05f2334c6690baa19aa90cc64f2421485e2f085e70db148562ea85d70db146a62d591a8a42718e43a952118d8a481c907c6f1241b234446988a4a4171bbc454c7bf115148268ca88c2a4030624362920111a21f1445286f10dde193c58d868916a9480690092078b561b143cb520586ee0ed2901c32f07690cae195918ea4031d043a1920115a2047463a5201a38604ac57751ff93ea138c2e387ab0ef247741c3817f02fa47dc8fa84890156165c07591e3004947f61b59188a3f70bd48fcc35f04d947de057817ea3eb067c0d08364a3e347c41d451f3844e09428f8d1850f3946263629188a3df0d5413251ed8ef20e143598794a38b0e2c8e251eba3a20ea28f4d1d1074d1f5e41380df0f831f043eb51e7866a3efa8f2c36d06d62ec28f1c0c1031547860778188a3bf2084406c8c7101947761e783d10b2d476e05b818aa333466437951d98d1209028ebc27523ab089c1be8364a3a70c3c39483a70f0647468cb8820a39f0dcc34486ef114a229c3e287bb109e23143c3857b232547360c791c315e5472e18d830f158147261bf91c7820a05f28e2c2710591470e08d8188a383182c33051bd8fd22f7e45f87f293eb138c26f85c9096a2f7c1c4847113ea0e7c1d091c1199e31e418285ab0dc246f28e0c6df23822fe463986c70e860c143708798a3831b142d5879d201623443e2881f114a0eb43b786f0a37f1e6c370d18507591b7e36f85df0dc146f61c4879d0f361b443a18bff073a31e24fac9f5073632824fac39b073e27d46314bdf873e137c271839b07122f7c6508ccf18f20c141d08bff230616ac3688baf0f3a0dac8d3c8dd10530e9c3e1c7c310512f7e26f8389234e31cc1d08bdf230602f436485ab17221e7411191ae90131f0c40451a789be138c25a839b234e0e841c4847113ea0c141d3881f0f8a23441c491b917f246ee36387430f3146e636285ab0e861e5a4fac38906ba0d4464e89f513ee0e845f587ab017a1b242d587430efe1e7446888d511b21f143dd87bf114a22c440288550dde1bc412e84af0cfa17d43248223044a0d2c2c387950d2e1c8444b8715236f1ed444385d2a34f137c8d351b5915623628d3c35102fa469c1b5836f021e30b28d3d1831736063c1b491a6a367460c8d38371176146c63ce91af84ba46b646c91ab915620128d4c6c50f39469e8c1817d153604145c151a587321eaa8d1c6ef23430974452880391a6200a8cfc0e700494676277850ea3371bbc3c39199914e465e46388c4a32b234c46851938afe12ba8c8c329231f0dd41da518d86fa09328c5c5d3112222fc4435189871e16ac3ce91878756461646888d3103d460e0599181870605fa8bfc5a30b7945f61c383af820e05f21d6c3af067a0eb22e0c46b093116fe2e0857b0b7d45ee181838b0759) (ReplayFast.packedGroup 6 0xaec989535182d64d3e01d808ca69b0adc9a5c7170ea54d261e68635088a10029a3c19d10c14d1601d808aa4e3182c37d9270a68716c49a0c39b03154cfe1cf82d6a67b182c99dc6330cc54ce61bc8178a66f18dc105932388a24c8a45fc03501ca0f6c08a882d0fbb22fc3ee533585ba04b2999c2bb03994ca61e5804526510a86150829b06c94a460cc9290a663039408a52ed8c6a0f3422092eca65f0b441b2532d84aa030a995c3c505864be49899305a60a2102994c49707c94c9e2468596a63f183498f45378a6e165a173c05526190b8617082e706c9222646088890ba507960ce81e4a64b18d421b93238c1a199a990c19900a64a463169290a63f10dc330531d85b6079298dc3c3005a0f6a93fc15f245d20be93f882ea63300b42a45317833218b416181cca62b1c5c3a85313833218bc0e6523f8c6e48fa988c3c5033218bc0e683f1056e14543ab530f90824c140e5530d878a18ac28b83f0a61705bc04953098a2a1d5241cc839027e22fc3e3807ea60f219441d530590ee1fe2981c58d09314c0631c92130bce1b6a97fd26b112115261e1860307b5151e2a3858b0a91468e03991a2a5fb15a497dc4ef0a894bbe16192eea5f318ac28f83f0a5ef225403f87cd90ee1f3297ac16500c60242179c63f00ce100a178c2f106b20bca979c03925554bc63058666a5df066497552ed8a66100a975c62500b607321fec3cd07f94ba60cc80e5026a0aec0e692e7822a22863fb87df91421f7a972c21308b2024a15ac06d08010ac615a835305614b8e2d685ca90c301cc43052e1823a16c42a252df820e143a96ec53107f94b6e26f86bea5b311243068660a5af4b5461c837317014b561b6836906d62e32969c19b008606ea968c31105f60c2c56752cf863a0c6455f46bf8ae2172a35dc6bf0bae1aea966c59d014e49443488241119620064558800a5974b2c58284bd15f94b2e26984c915ed4b263d585d0a58f088c12e52c58c36070a961c4ff0b2d4b0636292bf8992473a95ec7170e6d4aee38b86170e6d4ae61a882d78b5e062a169c2d705a60d9295bc39d05d54ad62ea85d70db54ac626492b0a56721244638850a56302f43648f4c8357132426d84d319b900be0cb802f047206aa94ac7172425490692092951e694abe08782aea55b025c06152ab812e02d2954c7790f591d668fa83650e3e0a023aac7550bc21d628f0d1e10b2d4a9e080817c83cf19040f352a589a6466a951c38304994a869508195032223ea950ca09031e244240dc8dd069e20ac40d529f85924a7646b88159176205294dc50902f94a663a9875105d2150a94bc5af0b954a560638f0aa483033c06a8efaa183490486052938c621b62948c2bd03994a3e1cc83b48dbb095436e528d802e17c2945c62f07df0f141f752898c761b62943c3c500be0fc2942c27506c94a0e0ce863d0be14a065ef87c6a4ff23043e4527d97be224242dd26b10b549ee6e192798eba371293bc75d1c1949d621684131a21496e11382628513375c1448d4c8e3b17c43bd871d0b2d0a7630886f70f161ad414e849724b61ada939c44d0cc149c63188662a4df0c2418d8c62918b0e341d347bb918a1eec43d85baa4db232445cc7730f7b1ef445c47818b361e021ecc3c307b10fae1e283eaa4d722fc41c52699f5a3f240f78fb6a4cf0af459c5265832e06aa930c0630119497e06880d71e15469613186dc8e330dc43c144f98c62198214ed2610dee18443c586b70d6a1e2c37b87a90b8a1eac1bb8611053a126c2ca86df242e4694902822724bd0a761bb8611091e091c38c873709f2165c1ae83b5053a464419583650ae2024c931cd731b6e035c68552618dee18443c586b70f561ea41bb925b0b96091c2c786df242e4694902925f8e6e0a741b2525d878617e420f83d8a4b71eac1bb86df242e469490282270e6e0a9412552598e6a1e428e1c39f2385493692685baa4af0f7c24d5231871a48c292ac7310e5a17c2929c7410f2d49461b986910f0d493e2de924d8756120e4408883104d11f623e857f0905466e2ce868723350efe26286c522bd0ef60cd803d0c320a9410681c0812b0efc1a883bc812702540048092a497026c24480b4a49314ec2cb440580e21012923c5bd0f3a49168ca88788fc722ec3f14405879a14fc31f8404a48714fc91e50c1a16241e43b390c0a483490483b8765217149063b78763210148fe0ce82d90412079290cc3cd243113f627e8596a47b0ba4912523b8c16198a91cc63f246f1c5c91ac2dd0ead48ce13e8364a4630db41d5522f81ce04b21ffc3cd07fd48b61e5819b00960092915c4ef0b2d48a6113824aa44f186c02583e4906b21dc41a47eb91821faa912c7170ead488e17c8a8287ff14cc21d83fea43718d48ed52198a6610ec201520d81d20d923f8c5310ead1ee63dc87f090e3228443852018b2e0d5c0c051ff879a0ffa8edc3cd080146d631d864304c9468e1e691a290ab46d442a51cd8ce21b628d1c643080142d632081e4994306740f34baf89be172a5a9c383075d213e42788d310f12bce0868101004927d61e6840491a320142de48b1879a190c20248a586f20eea44dc37b0775221e469884e8fb722843ed48699166226a3c9c7790f252196460882e90c3190c0f2480b91a621823dfc7bf10a91ffe46387fe900b465c43d47f39106)) (q (ReplayFast.packedGroup 6 0x1747274e559f1a3a1c02d8e549f1b014402980551f19467e034919ea89318bc0e5544781d20a029f3c06b27cd511613080c2a71b01b49c6482f905e1522a21c61b088e22aa929c06b24a5510637e92d8a863011ca18543f8e360a02a1ec0470c320aa40e0543b805a01faa1cc20126d950de296852b0b2d03d607a81aca7d7095c9f55435886622aa97fc61f0dd6128c97f54338c1a1124455c045115550061029400a863083c307942f85460702a15c28b2855486e038921aa85b181c1ec54238c6a508aa15c605035950a6235867aa7e318d415a40f5a7e203d2226c60d089a199aa13c2bb167150962298668a84710f415a54218c86078aa0fc065011550760328090a8371154049541982ca4982a0bc45909d94bfe97f83eea82b0f642c38652a827016c15d81cca82318640e0540f86fa47caa06c06302c60242a05c399232150261518178a80f162c2e554058a3210441f853ab8c624eaaa01c60724ca1a5c9b954018c6e183c0f281e30382475c0df53ff8c3607029fec61b037d4fee031816301154fe601e81baa7ef1fac17f81aca7eb1fac0d653f380ce1114047534980ce4d229f8c7db0fd94fbe01f8451011d4fb61bf817ca7d718940fa81ca90271f243e387eb17be06b493281cb039a0dbc142822307220d3c40982c8a6e3014c0fa9370a77b2f7c9f4931300364ef29f4c62f00be2f7c996d32d03954f9e130863d1941494e1309252a7cb4d4c94c536f80ba4dba91ec64124794f8e19283b4a7a70d9433ac2470cea4f4a9f0c5bb0f6e21ea9efc6eb20614f7611685f0a7b71d0458053d9a0464f5e3b29034a7ab177c35a53d3813208ba9e8c39b07754f3e2af855116154f363b49032a79718c430486f50cc54f26239925ca78f182433153c585a204b2999c05b26654f0e31d89f4a78340dc817829d20654efe23883d4a77b0adc096529980624a629ddc71727054ee609d8faca76f40ac28d9034a76b18341f253b38b1a173a9d8c6330ccd3c8e7919029019e3eb29d7c37902f93c8e7919028a75b0e7c0c253ab8df61982791d1e31e454ea63199314a4b3496481153a7a60e0fc29d2c50d0b22126a9d1c58d0b954e8642f8830a73f16bc0c3539d80ce47fa9cdc46d014147ee1ce91faa72b0d7c17a53538b0e4be2995d2f90bf200d4449931190ca4dca577c5510abe2bba987c62307dd4be62fc8652a59b4c14989529988ea4972939c61307c913e690a84f89e5f12942518f2ea4b340b40f9901ea4a718f40f148a38cde228a201c6430805478e0678f2aa3b318d420151c580be4c4245fc137117d234e3209298918f189c98748bb86e64b3214ec671053922ce1b991d891570f2c9ca488f80be4caa446c3c525f1222e02f935291071de492c48818b52494a43bc60d24e506be0cb81ae835b065c0d643d587860f521ebc3c307ad0f761e183dc90eb0be48e241cf8332073a1f8c3c507e1072e0cc81ca839306640e4482b8742478a1f6c3c507d90fce1e283f287b7108c1ed47e790561f9a3ecc82b0fb1215e4418880909b220c42b481d910621323f2c8830fc91f3e40e87ce800f21dc003484190ee2102425c8ab1095211e45588468ffb22ac3fe47d591561f52422c8bb1089203e45d880e8f6f231c3db434f918e0d3a424c8c71091162646985889023234c408485f9166217a2e9c88f0ba521ce44685d29033222c2e9458990e616223dbc8750b110d3e40c834e800f1edc00353998c760ff29abc05926ad4e5e2b292e2a627017c98942e788320b9a15ac3cd05694b160cd92c4805f1804017528b80be4a2a902c39924090ffe03883fea43301c490c422f833e08ba0f1c19d03c507860ce81e088df0f3c23741c38336070a0e0c19b038106f60cd81bc837f066c0df41df833a077a33dc77d0cf51e463bc87908f1f1de43c74403879a100a140c1a1050106ee0cd81ba8f2b1de43ca43e587960f9285ac06f21694ba631f92e8a47f01bc91f52278796489a9cac49307c94e4e13086dea72313bc2a05363822e009291cc20726d9094e29f9238849f093c1aa8252a5d7019c4fa48a180b606649b188a125d50f6e01a83daa71f019c9c6c63b23b50bce22183cd0a620bca9c5c6710d694ca63099328a3af0e748eb538980ca081c98e47fb903a1fea999c1f326654e1e1678364a70b17bc2f28750a70718e43a8527da4fa194a9c0c03f089e4bd29bfc09f0185491e2d29246a6fb022c00580c2a16b067417490b4a5ff4bfc329537b857e147c63a5379833a0b6c32081e0a63b067498e52dd8c7e4b721edc3c30bf20f6a9b7c3c526dd4dde32082db244922c603988b0a6eb066412b81caa6e70f0c1ed41cd83320732999c1990c4a4cca987c19926ae095c98741e780de067417481e6a6db06749b653718052052c03f536f8a320fc2430c19d05b621829b6c2d910c14dae04d8596a6d301b44fa531d8c824c729b3c6410ea14d963c586b4905f20bc03f536381ca04dc08a535b82d24d6a29bc53d0a6d4d863fd85d3103a223a976c07125d94d7e27d8596a5d30f34038853f08054b9602d92e888030f340338400918305bc97248999182226244fc8b3113d4b9e02a813301ca0b0c28f92e726254d760b5935b80760242451c6d30ff6207445153598456098a40bc8d3102e0d3a98fc635263d4d5e31384a907dd4d561cd8184a6a7) (q (ReplayFast.packedGroup 6 0x565e36a86d70be152261ca9488aaf70e64acb42cd881a0b32aadc6252ab554ee1b6953aaa87014caa152ff88264bfa9f2c41f27c952961ca94a48c0b1814abd551589de5452a96c4b92a5954862d59520a9af0c4ca6b5371885e4dc2a02c05d28094fae02993eaa80700dca0153c581da4f12577c55b15dd516e1c9945aa85b00dca16544980be512298cc4252631152601a85488f130dcc3c4523d8a6a48f296ec3cd25b9223602e888cab5b0e6c16b51d386da474a14fc379075d092630a824881d30a7c07453fd80964ff2a6fc37b29bd100e0398402a58b012c96254d58736548a11dd4d5047556ae2d785730b9956a60bf95370169569e0be817f012e2bcaad2c1d700c20862ad1c10d0301516e2d4945aab4316a41c7874129f21612acfc36b07491a0e3458682ab3b16942dd559b83aa1b5c910458586360eb2160d1950f3a1e642c282c1102d56660c985530b7d565e8f783b691371e8c44d55958b5e1e9c2e755938b765646922879a9d0f0e74743558f8afa15ec1c7874129661e6aac6c11b2b170e7c17555898d5a09429d3c6b30f254c4628e87b68493010c12481c28917122c2cb42cd805a17e4166834580fe4c443e442cd8c4600b42fc8559274e4dca165c2cd068a0b2a074c0e9287d561e01b860726e5561603180e702ba04b2ac1c5610abe156466955818a621d52abfc78b2afb17243d4557b851e06b2abcc745262555de432956eaaeb00248ed527da4fa072aab9c423265555c6046808f02de085a463c05f118d1b76317805f17be1b72932c0370c0e4992946c0192519552e224954aaadf17e41ec556d886655a2468c8d10f0d55ae4028786aad3124491355638086558aab3c6092aad55960ae808aaac7185412481be81eb181414780f4aac346f4932555f8072023aaaec6290dd6107c0f793e4aab717d40fa8652a84301cca10555990420e92aa2c613007e112caa255578e02198aaaac20f284951b6304946d0d71473637b86392399554e37b86b68dbb1b740e5555180aa0fc2aa7c671250555361e583cd08c1552e3099544aa930b6c3a955478c26111caa2c49107c9550e0f8815500fd55062ef86bcaa7f11dc21383d8a88318c4a20533180a204cc99848838a620bba352c38111051a6e34d86a50be154f61e883cd0a8554ee2cd91eb0f0d0b161c582c5075220544115539813e025c2cb835702fd54de38a804129f9545e09181290049170627086a909de159c1ef95170a16170492a553589de152aa99c4ef0ace1432a98c22b04d154be1e583cf093154b62cc94beaa571a8c34c85f0a3171694a5492450b751a3e03c80e28d071a3c341918aaa43088c05e9520aa530e7c2d8812b0311549e1cf811b030954962d8811d030d219e3df8866aa4716c408e8188aa430e5436891b0aa3f0e7c0938184aa3b16fc06f951b8fb22212a8cc1810a121282a8bc65507ea116a121c0af030108fe1218341047d54562b49502aa270e6c3d85511a20e3b54207912caa1f10242108ea6aa1b0744133518ba316194aa27c67308dd4a0694081cca0870e1c3c850218b3a513c3c44e819d02410c0fa9020aa1701b42a5426b8c32070a133c26b06b6099aa84c10702f549462cc948324a1541e3548498aa0b07441785503820e1432a80c4bb297553fe08294fd870e05f2a7dc6d104b9535e39483730d121e0c46488cb101e2004a6b54f9a30a1e6aa7bc5ad0ada172a8d7c6d1235e1e7aa7ac0a302f153ce2cd8a2ea9e3088c45d54ef89ea03c2a76c399240553ae1bd8792a9d30dec3d283baa9cf0de49f154e58e521dcaa71c36f034a0c4c14b480984ba202425754e187320caaa6fc7a50f2553762ce878690371d0c138881b0f35536e0e981d9066d51863b994610f3506f630a81bca9b30e5c85954d7834a08f4a6ac34b0525534e0e882648e331ca438c54d190060972a67c6190c2a1e52a66c741062a22e443e54cb84460902a64c0a30e291e26348859d0f11531e1c38792a98b132434494baa987167492854c1868a0a52a5fc46908fd52f62d685cea9770e3c362947d8b5651f295bc1d9256d001e00388728d3b1a9c34e85f0a9730e3ca49c5a9292552de3a094b5871e1e6a7acc6d11eb14f8e1cb93e2a9671fcc29254b186460ed2a57c857117952b643c94aba32a52a62d29456a90b0e14a4254a786160e9aa52c6c70f39528e3a08772a3d347a43c254a183ae0baaa4fd1d10f0d527640e8478a53b0b2494e879aa93713a42e5549984f6525e27980f0a92b07b482754858f425212a49c7410f35524632786f2a91f0ddca2e548d89de150a0e3c2710e86071c163881511ae515aa45c7410e8631d2a44c6c728f9521e27485d0a90b1aac3c95483919a520642b85b6a8ff1d0ca319456a8fb46cc3ce547b8b5e470aa3cc5510b7d51de31f83fca8eb215425554738b5611a4a3354718cfa11faa37c6d10f3951b62ef8660a8d72354a34d197145d519e3ce8855095d51969048784a8c71dcca30c7bd11ad517e079817ca8bb0e641dd545b8e9a1e6aa2cc5ab28af0e4c3a1879aa8ab16b42b285cc83c318dc0f04809901221623f9c7f311b5514e31f8400903b2074466545188de165aa27c8cb109611faa26c24b04521ad2a25c50f0a16463e02492729f1b0e5c18f918e8377011c0dd4e8783a2098a72ac07123fd393e7c68e5500be) (ReplayFast.packedGroup 6 0xe5ca5856b78b525adab9ac37129b91c9e3938888ae67066c0ce8216ae6311a425e84aeae5f457cb23d64718361b1460756478d8e591a901c39b24055cb60899702ae570e6cb94c37707755c9e1c79708ae4b207cb91d19529255c8626484aa8faf1f5c1d6571f85f23252135c21704d60872b8ec6c104d95c6e24a8794ae330e64a5857178d820992b8ad47d16055c4e1cb8323076d5c46392872b0ba55c3e31a85f0ae1b02dcb44c39f2d11226e1cd889aae17524c67c5709861e0ea2b83cb9705f22e8ab82c38b2b3d09ae01e826aae070e4c3a6929f28b55c0616f826284bf1b04440425b84be0d1c12d560989c25822b7fc38b07515bf613888d511ae203440a87bd052a0b2409b8772adf7175439b53ff80964ffab7cd1df05255bde3058736adeb003400a808aade70944126804328215bc61e883cb0a1559be3a1966ead9b31acb668cbcaddf595c7ef56ed819a3992b75c39911355ba61c791a8ac875b84b2180b4adcf1d0ca3156e586d60902b71c7ff048146fe1c587430b5646fab70c013001202d2b6fc75521e95b761c087350f295b6e3a19210adb3138480256d787425b5ab6aca750d8a2962457c8af2da95b5eb3080c100c60612b05c07b1cdd22beb0588aeadab582c63556d38e823be2b68c69119d15b3e2be8524ad9b0e4ca3e8cb0ad97038c25380d8ad9308ac055939aad8f08d43c156c5871e16ac1d4918528ad5b0e1ef850ca56f049c95b56c18f5e420ab5fccb12c2632a2b5ec06f04cd5aee0e88216ad73067c0ce8264ad470aacb5181be83ab075413356b78e9a1e7aa3ec6c5099251f2b5ac4ef0ace0f7c28556b38bbe1adab58c1270242009213cc77b04f15abe203808cacff00240615657acfe410a9d0d3a109b93beeb2b8efb018a0334785424386fe090ab56cae70ab232dab55c7f30a4106d61bf810b03695aa61b583aaad4f1cd495756a59746548465856a38556186415756a180e204b2b4fc395017a1b442d584bd08d22022a50c39f29415a7613a95baab9312f4ae4569b81e653f2b4cc5ab235d5a5e0538691047d08be1178364ad2b1aa43ca4259872a200c12c5693871e0eaab48c31d2d1f01e40ad568d80c2022aa7dc395017a53eaa16c47328595a2e1ca825d8d8e0972b44c5b102560632827c1f9209d5a1e2c9850cad0b04440ab5683a8de33cab40c4bd017a037ab3fc2a729f959ee3a18fd0a92b59ec81694951d3159eeb3d81f503f6407aa33c6550e1146ee2d5946687230e448dd567d9d46415c0f69036acf739e40f78e84acf3178c2f486d8acef1aaca6340a18b1a02a40505675842e1c0404a56738d8a32c2b38d409049559be3a08c8eacdb1034762566b84ea0baab34c07b0ac20562b33c4d308fd59967b881331f31598e0c4806903155986045965b007605e2b2fcfb71e4a095c7e6565da55a0612b2dc03901153bee71f8efb01a63cd2b2ccd0b1b6207f46de56579c7e38e40648e94acab195c2f8565386be092ab28c7ad201d593e01c808cac9b18cc3a94fab80c24ab2731ce6303ee07c47d54e639cc607ac730564b872a524ab24c0791a41591e3688cf2a6fb01849be564580c604b2457c30915cd0b2e40a82ca8fb3038437887d9115d590e006812cac83076c13241e584d2098c31e806503c9528609394a0ac7f46a467a563dab7a233ab1dc5a9294906e635381b8ac7302b4125563782220622b1ac07b0ac2056ab19c4c301c158c61b68784ac5f1eb47ef562d8f623f4ab15c1b1049d58a63458ceaac4f19f4120562589a6338a0dac1b50555588e3548792a8df16aca3756218efe587e3d68fd2ac3b0114286561b80c201a40b9561982ce0622b0bc64d0de51c363d6870ca6c7164424f51c7834257ea160c37d238d096616082588f831f04070411982324d8ab0ac1610311525e08b949683ff15a427792de80fb01f432881fea3ab465c3c3427784ee4752b00c0c12c01584ea61881d2b99090e0858242ac231c843c2560f87be54cab06c18b012e579207fc0ff02160092b05c31b060a2b62b04c3df09414abe1bf92aeab9b167434895ccac0f545c0c4560588da5792b01c35f06aa4f72b00c0bf004903ee07d8024abff06248f0812c8fcb1f9441355fd8d122edaafdc277004957e61ef95b90a15572e2ce8691014e530c465884b2b9632c2159d5630565074e0e980c104cd1f063e08826abeb0994afa8268845f11ac236822eabef011423255f382fa57cc0bf53dda3ea4f741b2531d80d64c72afac06b03c957ce02080b4abe305fc0be8041255557be0d88218abdb3c047e280c91e4957ae0698f0084f309e41b255e987960f3422d55e78bb217543ab429986fa0a62af2c1890316578e03480c2abc3022c22f5357a4d64d5aaefc01b02595776802849502fd576e2759004abb3125427555d789d63f12975c46525d6116a0efc06503bd575627581ab215d574e1ef84988533093414c8364aba3043c0c055cf86363f7aae6c0a72b9712f4a5f55c9814e037a114c229285147ae1c591eaab8f1f0c1d455038aea540aae2c65f0e11570e1c180b304a157061c180b323e556fe1b694c31176233c1a395bd8f860eaaaddc39f06c919ae1bf866aa3331a1c269919929b956e62c88498ab6f0df408795b581660602a6ec68729b956ce05180d883730df40dc95b1844e0932ad7c0a70d1d)))) (q (q (ReplayFast.packedGroup 6 0x8ea40dc393103522fe1e188be91a3166c46857a99d72107c77057a786e61e128eac36d23a95e9674a81ed2095390e06b80cf1c853d4676e80cb1ea15e8eb858666af43190c2f8579fadc205fabced08b081e425abbed77b1d725df47704e999d323a442068e92ac7f58fc46d5591ab2216f2bcdc5a529695e661ac835105595e5e2d2838f249d5e562df979389060eb2bc8c01b001a02d2bbfc19b2efd57f60ca95fcaf1f07d46cd578d871e491abc5c59b0b322d7aae8c37f2ba15e2603d8158af0f39947e481f51f6d5e162139104af070f442f685e30ea61502bc0c0ff02f95deebbd9113081e44cabbfc19f04995df62068ec6aef7106c21390f8ad270db4b4957798c2a1af2bb5c715012e56a2bb4c60b0c1e0ab2bb2c2a72d2957ae8c294b4ab270e3cb1e525f8b4a564a71dd5eb1c76497c06a8e38ae5f40ac82681ed1d2d471e1bf91c7055e0ab40cd80feae17066cb85571f8ab63352b8ac5dd0bd61af2aa0c5d52a8103ee02080faae17067410a5707a256452c20d8ed2addb019c01e808e9e4b3c94b768fc4ad9f16842dd56cd950a0c1454356c18c3e194aaf5cfc52bd63992b56c06900d659aab41c1eb1f592dce1828b72acff166c2cc8cacace7135c66455fb86fe47d4afd8364ac7f215c2de563d86da58f4b184f6f82963a5c0a48f6eac73157c3ba414ba0ee3a3c0a58f6aac53157403d84d708611f063e083acac2f168429055df8026577a810c69106e64082afec19111fd57562659616a9af0e3c8d39492a7a35b3c517538ba4aa1e42163c815058d473e96981bb02f146ce1b282cf04c546be30c8736a35b3d547a0876d1eb50a061918329050145b630a81c284bb09741b241b3836658e27cac0ad020605e212ec2e304b93c3e010812c9c77497c74a4cff99fe035406b8e3a99ff3c3c0688ea8997b002cb3f4b6b82c60622538d6f52c8920a601e808a8f27085c10a80890cc11c7e8e1833a84bb03b438f8280818f031c8be825c850f16ac05e93d084bb09741c78fd3031e031c58794c70cfa5c5212ec25d018e531c38a8247015219f4a7e9043050e32f49d38ca909a60e145048a0d0ef21e4c63580e906ca0e848d94793aa6e1de41cf96b106ca061413d960109d61b7cb97425d850e031c1c387932d9a031c1438a09141a20a412e88b3a9fa03e4bb2952684bb2e8c5f9822304b920a606394fd20860a1c65e9529196e5ab4283874122e21c5c3a886392ce645b2403c1a5168d1e4e33e879284bb32f45f986c7072a046ca939529238602dc65b859f04ba1b7c65888071f2a13248d7884d0a3e12c2143c287018f3f4cb68882905ee031c67f8cbf031e2c445a9838f179a0dac1d3881f232a58fa063c82905ee5b447e98a712ed60e84063818f071e0db41d3881f104246548cb91a929ba2c0c66e9523230647245df962918a20c9ca6b40c79fa65b444148a71018e2d4cb609707016e549a063cfd32da220a45388cb109921b1406388b323064e2a459d6d11fa6031c8c188b294e30bdc65e818f071e0db45878a710742548c8d3970a94e30db41c782f718360e9cb41881e90535b4453891cf105232fc1c7976b19ea46a4a3e88dd0f862dac53d8bcd2bfa0dac8e483a718be0be41858c9716da549c8d6974c905320a45b58a70a98b040cbb44829ada2473c538976b0742548ca6296c106da20a48e4962890530db41c791a928fa2374aea8828ac530e3c6448ced2c52469ca2d56c197461a24b6654c5aed65b448e78a712a4e02dc05f970723925314b608353235a57cab60d5272b1a5d3413096c1219a1b14628830b16c546b60d091aca98b25aca628a58ae0f2e8c9608cb0abab1a24b8391c91711473eb688fd3239e32fc0c78b10a39f29c40638b6ba3065752459cca9031e2bea063cfd32da25c7c5d18cb116d61a2436284c9068e1bbc8e788a7018e1ffc459571f831e2a8ca628b0296d72e8c658868928f929c6b688fd3197a063c5878a71197a5b048e4971e94e33f4cb688cbd031e2c3c5a991c918ba33cca938cff14ea29c465e8bcb2a42584c60d8ce9235a5d34b60830b16d546b61a9827b23ee580212dd1ad04b55b8eb7188a6a9af535c5b141c785f60e540e356078b62581aadac3832b695dde8c18c48aeeb0adc0e757738706568e05695a2ad074654b4156b787265adabb8c5b125f55dbe0d28facaedb0da414a576b8dbe591c866562998a20be464455fdabfa58a45e65769815e05eabb3c36906d62e22bb2d5372c014d860cc936103915c7eb8f8c5caec70db43c355318e2a54dcad492ab2a615d86b70964e8e3b18fc38e5395a72a0992bafc7390ee558162c69604aebb088c1b7834eaeb7167451757598d5a570ababc45526a14f463689730a36732f45f986c723660e42143c38727a108f63ff834f050e08f29c5c4eb0d0e457c8ad921527155b461bc93d0abfb5b4434395fcada35b445e553a7870a4e9abaac38506c95d360e883272b19127624f974d0939595632d9654aea7185435a575180360054061574f80ea05caba6c3df09d95d2e17e82c8ae9313c43ab5747891a1442149c27105255d160e8839d244147c61c791f0ae8710fc04642c584e20b12ba0cea31e1a034c857573faa461d52b9ec3a10bca17ac36c96b8a37f0c148df42c585f20b12b9dc5a90b5633b2a47c7a9291d5ce61b49726ae6f) (ReplayFast.packedGroup 6 0x47ec088db104060d5c2c7835d06c2164c0cd860f2e1e047c32b86330cb20bb44478d670a8235741db85691ab5359e6ae8d6718ea49be3a08e369acf1d0c71b4d5ba4de2b441828ade911f066c307970f1ace36d420c84151aba012c1b1835706c2386c70785050a06552ca1982af04a24b1208fc19b0c1e5c3cc088db1111e080c3be877b2ffa17c46da981b081e047c6e2836106ba0bb40f48d5b303e197c3a189d8b03f35746d74d5b857a1d04966411fb036103c0f4877b06ae0d743bc87510ea6145429a811f056e4b346d181551206197c6ad8daea59b4b34943581b83d21dec6cf862f303637bc3a887530a2a14d415b821126264c14aa8581b9b3e18bc0f493210ff2210402a87411be20fc46ae84150e0e3782c08c2031a15603629a8750afeb1c1c690570f8efa1dec1e6970eafc705246a5564d8efa16542c78def1bbe0f3438e554582aa05246a3553f8eca347aa29c6d1191550ee3ae98090a06375a9bdc7792afa60225ffc6c517fd009e01385f52a7d4cce23b83d89c9f1d843b38e210a0638426aac77d2511352e213943a8eb7014c1e6877d0ef6066cbfe85f10c32352cc13875b0a621dec2c785930ea615126a5cd4b0ef635847118de71c4204fc3ad802d00fe14c43e48e1110ca4c626a5c77b1a96388c6f3875b084a14c47084d4b8ef610bc2138def0fe237926a2c41b084e377a447c36106ba0bac10181e90b1e164c10e820d1a8a187432b86590c6218d42a5888f1aba38da447ce4f06c60d74132836105d636c46da8d4b1ace223c9bd8d54911f0af44478c7925ca1b1c6b14d4b86c60d741328d4b1aaa36a415f851f25ca1b1c6484d4ba5221fe44208d4b1aad4b963a08be29a970af428f97e319224b943b386c51a96141470a4d679aba38046a6cdf1081e34826a2c19b06c20d741758203043a183c106877d0ef65ff42f8821d0b1e164c1e6854b06c20d741758d4d1a8a359c9998d1f1bfe103c6f7533393ce0af41618d589acf34246d0840f1b3d35361e6836106ba0bac0f484070cbe35346ae8daf0b1e164c1e6854b1c6e0af44f3c74113cd35761ab835d0ef2356e1da87aa9a9b36746ac8dcb111e37626a2c58f0b260f342a5836106ba0bac4ec8a290e9a37646d682bb1acd08461088d151bea103c6f242118422343c20c8dde8423102c2128d10841b1decb26420383d2080c1069333080e0844c06981128a635141b0835d05d6163c2c985430ea9351601e835706c20bcc6a2861b0a06141415781c31a9a60946e54d4d85e6351428285032fea0d841ae82eb080e0d8c1ab84130eaa14546a695451b9a19f4c024d4d8ed636ac6a692e51ac93516bfa836106ba0bac6a2840d1ab6367c6e4876b0eaa37b428a92e50a0e350a6a2d7f506c20d741758dcb1b4235743aa851525ca35143b585071bf960461089333041a606cc0898293056607c3b28dcab03f1034c0f582b9bfe10346f758298a065fc6bf88dd9304f1dac71957f18eca5fc2c12c76b1bf9606ec069333080e163c2c9981b0a8a4e72c11ce0d30431d946e6581f9bde60763b28dc8b0374ccc0338357080e60669a8817cb02b37743b28e36b01b4ccc203980d302a605e2998e54afdf5fccbf75815841a4ccc203980d25d20844bf7980d2666101c10692e92fe60842c06d333301a0842c09d8130826107c6ef58139be610346f058119b6a105cbf7d7ef1b9d6036c068db5082e36eac07c76f1be96036203803d283160164558250842308446de5333842236f4c02820d040607a4999580b9b96017c6ce58098eca1d8c6e7533397be4ccc6cd58079b621d946e253339b624ccc6ab87651b8a1dbc6dd82f30a6a36d4beb8754b00b0834108882d1b7a36c43b58dc30ede36ec2818db30bf24dcc28380351a7d600e6e086eb1b6d60063758db52fff18ec6e057fd8efa1dec0cd83cb0c3617c2bfdc5fd08e60f52bfcc2550dc55fde3b28e2eafeb188c3128da0afe71dbc3b18dd8afe31d746eb57ef8eca3862aa2cdd32a8a3732bf6cdf71bce103c68b542d8bf217dc6f653a1a85a11cc9d057eb80ca081c04757e98c2e4672bf3c4cf0d0e2342bf2c6310c7a0862bf1c05d0a3e0fca93ec62524f95c061af9700af7f0e3c2cd97beafc30dcc34488d0afbf0c14b7f57dd8b5e0e6c0c457db805a17fc9b957d988aa557a97bc02d03fa188c97b92f8a77f4efc273453d8a7a51dabebc2b726255f5685d90a10816424244ed7c711395f4e0f59056afa30adc5ef9312af9f018404652878c5e4a1abe6c627236d4436145910c9f733ebc7dc81ed1ccd06be01b81aea9f30e3c2d494f92d2558feb1f94b4af9706941889022af93164428557c7906a0f72ac8c5a52b215f1601b8697a8561a5c1ee57c38d162c82be0c55f0b7d581e1cd9606a33b15948ce572d84e25cb2bdfc36d2b3a497c43d8885232e1f0cb18876107515ef69369630af771bbc454887eaf730ea424185beaf6f0dec3d19622af6b0be41d357b387ce12b2bd8c63507f95ebe2df84832e4d50a618794d68d3f1a7ca1446af8d5e1cc43ca570986d25c229d3c5b30f624e9abd6c5a10aa216eabcec7410a515cee1ca925eabdb5e74213841b2109490692095ecaaff1c14abf42cd80aa0b32a4bc5a52e7503f607e9496a8df0e54a37460580661812bd5c02b2051204e0198812a77b01a49de423b86de)) (q (ReplayFast.packedGroup 6 0x34543af8d1e8423047ca1e94252d0d06de20381b71bee49dc9b3922704225604c12954b1a99609e3be87790e061ad2c12d825082a103c6f058259a26102468755819bee101c9b39227036e49dc1088d111bbe10846f9954b1c014d9e93b8df7036e101c08f95810cd24d9ca198db5303f342cbd0c4151b6d560693b8df7036e0d5c1ae82112ada5604bd083bb2a971724aa557a18ef23804ac4c7070f55560608f92772ada37dc0db82112b02138ca1255819bee49dcab68d4d2a971de4aa5556d823e165424d95630931552e38387a8aa7f50ec6888df3085637d2a1dd43b1a26104468a543b882a10647015367823e16549b393fd09361c0c24f536786c60d5cac452779b7a06dc6fb8d45080e49dc9134d459a8a34442068d0ea4ef460c93b52ef8e0a0eea93bc11f06ae05f408791cea4eb49d4689841b1be537de6fb835d00c2163c031818c9bef00f4203811f011d19963818664910737dc6f384091c0906de20381b724ee4d9a0dbc88325de10b4217811f036e4ff4a9f87650eba50ec9f48e0b1ace385aa9fc58f079a066c3be85950c361c7408f93fd1c32359c70641b78ef637949de81b71bdd4ef63b2875d1b924fa46f6536783364bbc687861b0b1e0f343be85950e3a347c20387f11a2e4ef49b38d12a77b10a468a85030eba34729b3c11f27fa186c1b183572ada6012977c883084e101c6859277823e5bb2727c1990e220b0c2e987fb039d220e6de87f18336183cb8742058ef618fc3f84203a68e220c201411f823e080c6da411f823e0804102819b059a186472751af80a204fc6a54e4f9b7a36c43b58dc29a931df437286e70db2370269acdd70ed2373a41cc02d27910b363be877b079a5e82154cdc91bce1dac6f64203859a080c69a8d0f1072047c1028d170c46080468681e90ef61de43b58d1d1a4246bc1548d5d1a061b949954d35823e081410182cd1a2e080468697fd0c8254fa41cc11f040a080c1668d1707ce08041ab8361081a49d420b8d0f1a2634d468a42cd87ce047c100820504060d5c1b082cd1072106420a97ed1c22381469ac5030a0a0abcc0f48d386ae0d742e483b5255120e608f8205059a1df43bd88390c3a18ac3138e231c3e1d4c0e886e29073047c1028201059a374402a81e911a6186430d8e211bce1d843b6802d1c4638446d685150a6a554441c8d6091a7047c1028201059a374402a83e703d21dec2c785931a6a379c0168d491c421d847118dad0a2a554442187cf00fe234c29a813f1ac13526016811f040a08046e881e90efa1dec3bc91af03620aa46a4814900fe1f2443297db07ae387423886bc9a6b047c10282011ba25ff43208e4f1c450b3608f82cd2ffa190469a876b0ede1d9470c85031c6535963758dc09a6b047c16697fd0c820804a1d8dd8859b047c1008db124ee047c10081e91b660b3469a8e1725de04fc6b287651c664bde29a8daca5df106c02a92f70dca357471a4d3580aa047c0f492ef055234d46a587c91a9f219498d4d35859a052409f8d471a6a48f43b28d4ea5df1dec3bc91aea4ef047c100876b1b6136b63bd936685470a8c6d193e91b5617dc3ae8dac8bef1dec0db42a3879a1df42ca858f03361d8c6d6871d0c321da46d5411f823e366a107c40d0a91047e101811f1a1506de31f85310ea1047e10781b717be224415181e9023e106c029862527d2370c3ae93bd076e3712151c1b717be22443fa8865041e189408f81e90ef61de497782a32b02552cbfe861b07961df42ca858f033649dc2fb8dfd1c2e1c743b18e3285470a8cac0d3e91b6636ec98c8dc2a88737b43b48de4a63717e498d42a38ef61de4aa59443054610cc6da5443aada37f4a04c7691be90a8e30d836306ae164c455850f04a20a8a977c1b717be22441078625023e07a41ab819b27d24bbc1e5861b2ffa560493b981f28865022c00c75d218d56062fb8dc2a4ef49dc21698010ca549de3be85950b1e37cc705871d24ed4bbe08f93e9036e2f7c44887f510ca083c0f4942d25de560421684271bc156066d986250ca600b4ab784d31b6d4bbe08f93e9036e1fd4432820f285a4bbc98dc42726354bbe3bc8ddf1bda1d746f88def0b92560419187ac836f083c08f92ef085a10bc213841b1b764fa4c1281b71b660f2c0cd9826b0531d7471758278efa16542c78db51b861c7493c58259b6636dcc0fd2c51acf012c1b183571acd4bbe0f4811f041e4bbc9f5c62500a6073415b877b1b664fa46e193eb0eba1da46e28dbb0ea656049de8db4a7d717e4449886526354fa63bd87792a954bbe107811f03d21df42ca877b0b1e1de40cd83cb0c364bbc38e8dc50eba4fa2977d2ef2ffa1894029877b0ef236d49de93e9aa96370a9dec7790bee1d743b486531b8a36ec37286391b8e37043d492ff0b9236da977d7fd00a6224493593e91b8218ec31c8db51b8a4c3c97782e71aae36ec0b393bd1a6212940628db72886348a9ded26b250e14549de53e9a7d634c49f49435b03636da9f4c8910c4a4fa469180d11ae54fa6935861b288650d404b8dbb1b6a4dbc9f480691aad606e06b8d72b0231f1c9359309250d48be034922eaa970a948d742a385464b12aa3c77d06c60d7431d938d04c61b8a107c11f041e36f26b3d4432a8e0942447c07f029e36121dbc77b0ea21d4c28a82b72599047e08f82030439) (q (ReplayFast.packedGroup 6 0x36c403086eb1051231e3a48db3076e231c06481b7023e1dec6df8dbd1a6217fc6819253105a366c93581f503e64a1c6858db10a2a0ef49c1927a918f1d2437b8dc68e93370409f956d1b66128c3a488c71b7e24de3be87792ea51d2609f956d1b661d2437289370e1636cc08f956316ae2d6623a8d2296af36cc251811f027e55b430a8dbd0bf20f9c0db8cc308be2d6401e83d9038221945ab4b59823e558c0188d2296af128c31381b7023e0d743bc883b10ba0fbc26e804d0b6620a419587ac926f04fcab68db30e921c22470c47514791d2630784a30efa1de43a486b51b7e231e23986e919bd1d2630781b70efa1dec0cd86e50e9211cc23a8dbf023e558c463474999be330c51e86550be11bae047816f08b50ede1db8db280b30164252930e8cff4ef46f743b7827e55b41e281b7023e1df43bd877903360edc01a86eb0bfe1d2430788e108e62d2c5af893b126e0f642f8882d0c3a18c4319865516ba1ba433f8e2f0e7646da470c7490c1e1bac2ff83b7006a03cc09f81b7023e2384b43937327d220b441b8dcd24d61f3c5ab8d13007a116497a93b11abe22347064b5780aa3562470c0f31a091d261db80f30b261d2430c85108b0f4f242c38d2c8e931bac2ff83b7006a04fcab683c5036e047c3be877b0ef2066c4708b571c0a11cc5af893b126e0f645ae867f0be220b4374861d17be387c8db92830c723694711874926252d5e47086eb027e55b408f8d0908e61bb45ae48e1876e06dc3728b571b791bae1db813f2ada06dc3be87790dd6381c30a86b50dca23847028b578c464caa375c3b701e65a1c1db80f3027e55b40db811f0b26144430c93e90dd62d5c2b3856516962d4425c8b4c96af06dc08f8b5716b21d045a7857116ce12e45b04b598e822d625abcdc5275236f2447ce1d2752431a375c77d0ef2188c99586e50dd61ad47158dd31c4e1ea43b293972776431a1dbc13f2ada06dc08f85931a7e50f42858d09076e00c423a8b4b12760f5c2b38571105a21945ac8b5b17be224c3a08d0f1a4a223c31193e5098a2d5a692c77d0ef61de40cd860f0be218cc32a86b5218d343e0db8d2d1a1e223e7118dad0eaa5f5c6d243b79a12047c69f943d0b26142c09f956d036e1dec3bc888f1a4a0edc33e847316960f542b3857110ca2d6444987411a5a389471187a927061c22696c6230dda4be21dbc11f076e5094694c6151b7d0ede08f943d1a52223c6969563076d34b66e9876b1c3934a608f8e292ac634b2692c5f90c063882447c88f1a1f183c0db811f0efa1dec3bc819b08e62d2c49d85670ae217c45ac86330caa1d043d48e369a1304fc6db4d0380624cca470c7011c1d231e3808d2e911f047c69195631b7d0ede6928d2d0ed634a209fc13f0a9a4d9c09f854d0b26142a107c7690ede375a09fc20f1a0604fc1db876b1b9d0ede09f8d03041e0edc10788d2876f1dac6ee4211910e0a1a09fd57d0422388c708877b0b1e0d7409f85d50ea214d40c4413faafa0844711820f1ba238446f38d03036e047c3be877b0336342402383b70c824bdc6d685f1251a35846f68d17027e605449a856f11c10ede6e881b7023e0d741b08da5076e345c22a942f1ac20bacc0a9426876f017c01681f1076e18e470f88c71a66343c3e3888e9a1f2f7c935888b26264a1c6b082b70a2a05849174d098e4234162c985109a07340c1088dbc9a07340c2fc85f5285a37946f4957f1be1340e68488931122225443287cd304e370c107957d036e047c0cd8619287a34146818def1b92350c6a884551a1e01540148d59829201fa6a8d26b17be1df43bd89350be2190431c8d9f1bd64a2c36894489a07047ca1e81b726e64c6c01a8d0308aa4efc2b9941a9a13609c311820f036e047c2c7835d1b8650f468286530dca15246f88ddd1aa200d49b988370f9e3424bfa8d209a130154bf14d05823e50f4311820f2afa06dc6828dd91b92350401a9373105a49ac684923d1b5a356428a805d07e1342631183e7036e047c1ae8361301636741f881f50a2a34343aa942f05d5341608f858f06ba07f40f98d052fea3422682c11f287a18640db877d0ef6066cc048d1f1a0648f43208dad1a0a17c42b38569026a240ac04c11f0b1e0d74bfa420fa7d2370cabe8dc51b7608446de820f1b3655263bd86412a91083e0db982b036e047c6d9820f1a7e50940b685d528366024685582b8b1e0d74416926b250e14543aa82dd031160260fa83b6aafb55f49f482111b7a1d746e1557d842255f4c048e10b04f4d9c70b557daafa08444698e24b02b047c2c7835d2cb25fd6a178188aafb1d946d8553d832216e29bdc75d0a924deaa18c2ed03e2499aa17c03d08aa4bd2a12c047285d4dee9f48e169bef1ce49bd98149bdb11540b580908a931de4abe42119bee114c10881b72a7a4d9c6f68de51c2e15246a394310ec2373a2a4c62b00aa1524416926b0e820fc26f6d53d0ebe0844a9e8df708a61ce4307936705ce20ec43281b71bda00b4bed83d7284a11c4c1355818ebe370aa9ecdf708a6183c9b3811f0efa1dec2c7819b1b8a18cc3a987510be2198ca9e870705ba36ec6e1876d210550967148e130ebe431a990c1f126414d9e08f943d2d0d49de36886c7199d084610884571bef37dc3838dc69bef047c33442118c1e047cbfa82111a3a19a433184530c66) (ReplayFast.packedGroup 6 0x83c70b42af855e388231ec11f00b20d5c30d93fd06c60ef6ab49804855f1db470840f18096016408f93fd1ace36da025c059023e4ffc1ab836101e2012c22785030a0a4c2c157404b877a012c31dcdb10ede36ea0f9cd9b03e636c21dec0f100b2186c08f8593077a06fa177cdfb1c5e145c70a40fb9b6a371428b8dba809703c402c804b08a236f2025c0f101f6012c02c97fd023e4ffc9fe922705de18ec08480928c770d5c2c783610b260abc2818dbd0c6619a42a086ad111e374c3b38e1285df0164078811f0c36164c1de94252616143a078c0f11a150aa63e397d1302103c608f804b1b7e558c0698d228097606c685811f00b24ff433e836306ae09440258d31019e35ca025c11f00b24ffc02583cb06c2164c0cd80f081f7047c02c84392dd903c60308097011648b408c80fb01e106fea12850e80e7166cb9d40599a0a1fc46de819b1a0a0bbc1668619023e4d1c02c87f1037e01d403984b52ada06dc15484731b8618ecb2c82db24f118ee5a5875d08ca17dc6e242a98336341417782cd0c321fc41548d0505de047c9a382db0cfd0bbe6d9807300b206dc0df8d050fe236f4376883910ca224c68440599b7e0bbc039811f2ac62d640cd8d050c2a1fc402c87491bcd0bbe6d98d050fe236f40df802d00ea34143f88073096a18f4232956d036e17e492e882d10ca2f7c44982ef0dd624dc31d86e52d811bae1778d05037e1bac6d3862500a6073415b8743040a431a375cd0503360b3430c88c68c7b01cc25a956d036e047c5a582ef9a0a1fc40df819b1b7a36fc0fa8615059a366a0dfc059037e1fc46da41bf9a0a06fc6de82ef1a1518ee1e6877d0ef6066c30a97ff0be10bbe17783cd00e612d4ab6877b03364d9c31d87690ec638a471989370c7a18fc34e463b879a1df42ca858f0336384c70b86150eba1c7470c42ef807a047c2c7835d08864bd40c441bf879a1df43bd8593033606fc37582ef1c3e18ec2f886190a16163c1ae875a85df163c1ae82ef1bd61d1c3adc443271a062a3a3c19b0ef61df41e6863b0be21864a2142ef807a047c1ae83610e8e4d1c3ad806708860bcc04892f502de0bba3adc19b0e8e0b3430c8dc30ed236ea3a3c073007a0f340db811f0efa1dec0cd8dc10c7617c430c87471b561d6c3b48da28eb7019c2c9844326ba14423a3c0670e8e07cc6e18db10ed236ec221816f01211d1e312863b0dda17d43be8653112621949e480012ff249f2375c1bf079a1df43bd819b1a2e346c31d85f10c3234743ae87691a3e17dc68a41bf9a1606dc03984b52ada06fc30c86e90d8219f425a85931b661c242398cc70886142a0dfc03d00e61ba4360867d096a55b408f835d03360b340df8db30e1248842398c090da2337a039c0731a090ede6e5835d06c218cc31b8dff28623682039c7f100e636f2101c8690d2901ce1db80590e8e01cc6ef8deb1aaa1bfc6f840738e8e0edc03982028547018cab2420380b2080c1518d111b966024c0742a38efa0a8a101c77d04060a8e4148d1b0c761b6437f8d2084074fa402c8d111bfa6024a0440739a0a1d1c1db86eb0bea06dc08f820327d201cc71682a30dca38c42a487691c290a8e1518da92ab6224c43297da85474d1c16d982880e71df431d86e30db2095437280732f1e06dc151805324f9080e3a383b7126610ec5ab843b0c8e06dc08f835d06c237540fe8b4f2432080c1758d631b522ce415f875a969f18fcbfb4933879a1d1c1db877d0ef6066c499861d0be218641078dcf0ed6609a499c64700ea596437585f5036e24cc43288930ca6352431f90c092670f343be877b033637046dd863b263217c430c8dc28e8f0edc37585f50c8e06dc08f866f0dce187c6818d051a1e36cc6858db12cb20f0c0168d130ca6219444a87cd235e355c3a38dbb0ed20f6caa18b611b851d1e21d853312664ba45a788890e8e37125b0c11f03361864a1e8b609a27187c37385f5036e066c44986532ab607f46ce82cd0c32375c3b491a30876373a687cd051a061bac3738d0f11222f7c0db8d0b00e6366c0fa93ea9a1f1bac0db8d0b00e63426aad8d9a9a0b01646da4d0380b236d4414c11f105101ce08f858f0b26190c9a3807328720b6c8ed89f5087615125b0c2cd1a791bae02c8db50fe236f41e6877d0ef6066c375863b0be21b6430a86ff1c552d5e8d19546918f38a43ae85f7218d1bae0cd86eb118e34a416648c7823e366c0fa8d0b105310fcb7646eb8dd601640cd8de90c2a1d269de964c8dd71bac1e681b70efa16542c7819b1b8236fc30f861525f21c743728dc51bee371c3b1937a8dd706dc08f889310ca36fcab18d23006255bc23889370e0a371a1dbc0591be61fc470283b700b237cc3f88e05079a1df42ca858f0336186438e93e9304518f63be87792ef10ede705875d0ed238342fb8e0280b30164684413f8efa4a4a02cc77d0e92016431886d90df6371a02cc7491b6601642398475027e047c1db95630dee34ba1dbcdb300b211cc6df413f827e55b449b8e1d076e18f202ccdbd027e55b402c89370e920f9c0db811f06c60d5c31e83b701460944375803d242a06fa375cdbf08be1bb4663463d8efa0d8c1ae86d90dbe18f413140599b7a1d244638db3036e17e41db8d3100b220ec43283d4876f047c9298d231b36010c1db813f07ce047c0fa81f31a16))))) (q (q (q (ReplayFast.packedGroup 6 0xf347fb8d03081a404a02cd1dd2de201640e783cb07a214420e7c35d2c290166b7883cb07a214440878059039e159c51189ae839f178c2f6875124de270202cc04b1b32065c1e58df10c060f3470085e90bc60f0401180190bda0a2c6ee8a49080e159c02c8751105a20d471b8bdf24d618ac388888d10e635a409682d9056e36bc02f81cf2516095436686e31c6129263bc8a230e5228e2511c3cd1c020f2c00c8011011a35324edc3cf07a238d42cb49b59cc63ee24d0c4c714b92676059849e927b13442de493b8dca13aa499d2450b6d22b61e783cb2a0d1b0e272929685f74a5c36182fb0e0e186a361c6c30ef24a5c499861a8fe3178c2ed86628d871b0c5408b6114ba331c51985e90bc61b6417d83cd079622b422e87f109be1b44524899d2c2625c45a9891d031e284c1d097dd240a48fc91048ad8d86331c51982fb08ae4a5a3f8c6c3198e28cc2f485e30db20f341e5845d219a370449946c38bd2178c36c82fb0c8e331c94b84b512761b0c51c8a61149e115c2d586c5127a268445687f11a85268668d8932927b406c77a88ad81961bc4b98884d11591b0e2f485db12761ad494b85e30db20bec3238cc7127a288c51e84570d0e1b0c49990c88d871a1c1e683cb009634647138df91bd2365402a86c307de181c8cc883b06e20dcc3f581ae927b16bc2f485db12761ad494b85e30db20f3c1e885cd0b2e34cc02583630d8a389c126896092774a5c2f182fb0bb6137c33042fb9a8e0bec6978d3485f734f469785e90bb60f341e5846108b6137c6a386b51a920bec4fe8a1b0d0e280c2f485e30db21b148bc8e2712650bee26f84b5071e0bec5278a6108d21b148dd80b7017a0b5c1d089a085f70e3c1b68b61031e0bec51e890b29ba472404488cf137624f43e194a685f70db41c786c52dd24a9446e89070f8616bc8e191c901120e9c4ed89b505f624ea6a4ca1307960f445b0818f2a0624726a3c7790eb5350e499901a9a7b34bc30d87a11a6a0f341e584e508b534d666385db079a0f3c2f683d113f228e45b0818f0b5e240c8e19783239227643aa8a29135e1cdc2cb87450e5238ca697cd2f1a6a02524b0c96114921a444b849618d0e1a244b04d359a5e4a5c69983b506ba24ca699c357126534be1e68023003200441e58d2f08c234cc04583232fba18f42d697829a67058cbee4d2f9a5e5f740af8d1e9a5f331c2f185ed120634bc699893500f234d47c689d90ea61d0c7504d359a66176c2f68337072e53a439b96f09a67178c2ed80190bda0ca419187b52de21cdca6f94e904920e6465082189a5f0064008808c9a4b1de43d54d21a132409c11c8f089a3b0e6492d4cc79a3a34bc2088d25198e0f2c8434cc79a3a34bc20b8d250796422c2038cc71a4134be1e58d25079a4212692cd211a3a102c211841d080e0f3484990971b6a1c1c6924d21879a0f2cbea4d1f87960f442864d1d8796348468e90bb1a3e101c663c5e30bb6331a696c3a12a45347e69083cb1a3d345e11c8d169a5318a4a094d25926613b2690c3cd2129347e858840d2111347685184092111345e23b89609a2b5dec20c842f084a43ea689c40b082e3aea687c3e9140534362118ec89a131dfc3d44d058742062a5b0cd730eb52d663a090c68fe317a42f186d90d8a36223adc3cf07a216bc2cb411f8eb6047c1e68d7d081a10246818d84823f1fc43ad83cf07a224cc08f85c50b2d047e1e68b611a06047a499c3cf07a2171c2cb47f18eb60f347fb8b5908161fc4807475b8eb60f341e58d791fda3f8420889331fc9340e7e984070bc6176c33087071f89331e383866096c310742048ff096b30f341e58fed08123fda5a7c5e30bb619825a5c4272cd92ce68ca946e8fe31fc46c089332009294e1d081888eb7294c3ad83cb0b8e35e48ee4a5387963f8a49bc5e30bda1d42499c5c523b9231e2638a3c911f0e3c1d448698cd6271a41cc5a30b42294a414c829147a133c52e48298972131452447f18b92170c6c791dc8eb70f2c7f6474989c257a23a3c0392bed0b5616a93868e3b17542ef86b88dd701949ad467f8bf6194a31ec1632c8918761bc945c8c3716bc2e643bd9e6e3a5c0658fc6855357b474c42a586e61a242cd8786841f0de4ad341f5a8f65cfa0dfc6110f164af208fc11f200e3fe42098ff0836f3fe480187671fb1047e08f8ffb082e3fba08fc42908223fca078c095076a0dec3d44059806e4dca025c0f1009606dc70180592ffa047c9ff81f51b9a0a9470587690ebe06fa0fac7670ede06fe70686331c0906de08f80590c364ff41b18357077a01640df820f023e4ffc152943d2ffa06dc2258449086607d402c8449041e1dbc6de41f59a8237446868dcb2fe619046ce937103ea0aa2157c2250b99083e07881b7041e0abc1128e1a855f083c08f81bf287a03c46a3805927fe0a946e797fd0c3a06dc913844b089210cc2728d151c2237d449b9545005207f402a8e1300fe17d43e688952fde194c31c86e71c29083e08f805927fa083c08f81bf287a03c46a3805927fe0a946e797fd0c3a06dc913844b089210cc68a8e111bea551401481fd00aa01fc3e6889509d61b9432985f51c261c1470d420f86c60d5c249849104a106fe078811f00b2186c2c981bf01e2016431e8449041e34d46e8420f80b218f422480f1041e03c4157420f8ed6) (ReplayFast.packedGroup 6 0x18743c184bf09aa29724ecc0193031233600f89d911991eee3dd878693b30f3c1e5849906f2331c30e8783003205f49a884d7079a0f2c6a487011b41233630e8783003e5edc1e783cb12ba28e42cd8373093219f43c388c3119a465442b861d0f06166c2d2945713b2539c48181910abe16ea530c32329b128f630e87a88e931d2438083ba80b301643bc8a752de1258e23488e1872a1b4405e91ba80b3163c2f188e112c6114caa58a61238201624b1c8e106ae0d743bc85e90bb6258c00f88e100960d5c1ae83cd003200441e783cb093e36fc68b84071479345e23883cb1b660f346de8db50bfe012c08f80190c4636446e080370dce50540f481fb2fb2342a00fc01f0f6929861ab835d0e0e0eea00fc011003e02d251ecd452ae25fac1da4963a5de1ada4b0d56b0b6d23866db861d0f06131c3bc83cb079e238424c867d0a9a18743c18a6112c616942cd83730f0e233442b85bb06ae163c1ae817d032258544b548e1823e0f343bc861d0f0617a42ed80110796007c35e80b512c237e47138de91c0e34ac25188e092c3004400f80b500961de41e58961098e40a46f08d171a4d25865308a3d0d22258a30ec5e90bb60bec30e87a70f4a17142e48d890d6e54bc4b08dbf23b936261bb82fb0c3a17143d287a70bd2176c6c491830d6936268ee83631b11263e209842d1d69241ec128df31a2210846ef475b8d8e1b144c7461d920e1d6a0e7d7a52051047e2f485e32cf2073c3c1811f0f4e18726cfd2092985047e6cf91dd023e1dfc6d38a7500b1369e1ab817f00960d8cb3c8011003e1bfc37b824d2a5e02d26cfc1cf0b5e1e0a08fc1cf0f060bec08f8d9f0ae228e26d2c39f0311367e0e787832cf2007c6ced485070e276e3d096232be5047e0e7878305f659e408f8791870e1e840be85070f21047e4ed81cf0f06286c491818f023d276e0e787830ae60bea02cc05913b5241e1ae835707750a0682281ef20f1073e14081cf1b4e36742cc8a2d120e27f26cec1cf0502369c3608da52bfa1694bc692470b7a27f46cf88791b3a5a2444380b72e62280a6d3cd0f020e53f453a42818bd2178c37196790736073c00f83792da242cc37b95f300470e6c2ed8023002217b46c08227049a0d9414c82810381241e3668da5039e1b042d2838f0f3a236c42b8da7120e16642db85b11229369e0c997c09b4b073c463c4d1118d368e28382aa9b434444898840f1dbd367e1c7839313a93676360887910f64654443879d0f2e0d241c789fd140e280c23493110955343e1e583d1020e1442540c8f306e2235446d919710ae1e142db87210a9a5bc24e3c393248d187630e86e2839f271cb3c83cf0796073c24c86f7215d073eb3c89c70bd2178c37f84e10dc6073c30e83a1079a0654afe95231a1e42820e7d6790dfe178c2f486e30c3a59e437f86f9298e1b04540859b248e0e3c0e789f89503073c51c4a4f86ee480a4e3c3cf079612d424c84b52cf222b433e86ad0dee5b444e389ed0b36293c3c349c7acf21bdcb6888c3232a1b042d2879d071e271a527c36d06e625624b0c961150225dc3458a4e9b33410c28394fc9b0b178c2ed83cd003200441e58d849b2b5eec2df49e78e86279a6c4c04b0499361633195e09a8b3514bf64d519f1a35426c0c04b06c60d5c1264d7d86da5372514c9030aa628a24d0c4db1341343e6878a06839f0f2c0e78fec9a1f343c4fc4d7989b6135c5194d49879a0f2c6a49511081a358e20d8eb69a930f341e590f7169644b26a1c84b10fd34cea7e8507201d34be08785108907120c1d44a7b897216f2533d46910f5296635494c69487197c0464a2d8b3616645274a0d817a5cc24f6c4c714c1271e2638a0292d7131c4854941a98e0e1c26d95dc922b157c2a8890e90d3350c38a478390d2283414f8a5914ea25ac53d8915079e0f2c33596f1138e1534394831506e225044648a2f0f0615ec2ce867d28fe290c24c89ed09c254a42bc494194b229ec4348a0d0cd6271c1b88915062a1ca453a96f10a9a0de4699880f0f7a0a543bb877304e21d044f68a67072e159c51686512962250253ac5db0bda35224b5ca590f5225aa52cc96b122a21a450683790bc617b436694fd0e2a1e8c53a85b114b25b54b3c8a670ea213242ac874122d64574283971b09d525ae43496d1141921a64348d63050625ac2ed85ed07960f440c78915020e34ba6b1c96b070e063c1d7891492d7358c366886912d6358c6bc87a3141a346c2d88a669af3358c4b5801f1ad30e1ca6396231acf1aacad44d639ac621a24cec3cf07961ab44ce4d638506176c53d85ed1ac31cdc3948fce932f12eca5f496b92d63584506496b90d2031c6b1896b050600442ed81c30506178c2f68fad034a25044cb8d510ea659ec4f6499794ea17a42f189970db61b1c7e64d6394ea2964b3c96d50992460c2758ffe9ac30e8c6814d5f8bb617b439b8d598f461aaca754d558d5656c26a8c3990bb6004419181d1076a48141aa81c304ca085c37d80f09a9b1ea41dd4d498cd61cda6a3c3870e6d346e1c78d1a9a87004400f97b70f4659dc05a4d3d870e060269ac3cb07a21cd42884d3381e621a4a7e82830bb617b41e583d11a5f1cdc2884d1b86d25c94b934d038f62031a524c0f3275d27061b691e8911b0f2c1e895028d9b1de48ee43c184ea0c7c1cb82ea839f)) (q (ReplayFast.packedGroup 6 0x1bec9494829841a0b743c047839b6610246db47818b1e0d740c446cd8ef60d741b082ed05d618ccc0645ed80961dec1ab877906c2368cb7b45e38076018c0ae808c8bb70d741b0873905da499a075c0eb23c20f461a8817c8797131c8bf43bf89de159428542fb8302143428780450c2e12341f242cf89b6493a08fc11f150e0c3c541411f862a0c6c59740f180221854aa7401f89ae16fa00cd24528f1004633580110bb617b41d78d471a1d0046078878316c203c43c182fb023e16bc8ee857101e21e0c17d801f0032004404682cf13f1047e078878305f60064008818f0b5e477408f808d12060b3e1df85c91445047e07887830ae20bea078c0f10a9a5bc4078854d023e043c68f411f81e2176c2f689150e6e16c436640f1823e03c4167811f01e2007c2f188ff0612275413a82f707965a9c50d43cb8efe29d208fc11f14ea007c2f18781023e286c2cd959d10f6465c51789a9059f0f2c1e88d2e823f007c2f1811f0b4a1e0416785bb0b7e166425a88ad13f90b3e00f85e30d9a0e1c3bc811f0f0221e443d887d232a21243de85b12952281c4ea87412c961dcc4c28a030e420b3cb4a879512b227f433e80a72a59047e3c0801f0bc6284c26d85bf10f6465c43c919511fe16cc08f801900221ec42d294a5295226144ea88291436166c1528a2f12b226a4ba291d701165924498482990fa1ef400f86cd208616c439094a3140d1fc626d97948bc71e04bdf85e312460c6c4f697948bc71e042f180f12f2616fc25a84c713760da4bd789a1115a231a3c0c01f2bf90b3e1cf801f11fe047c00c80110706089cba291d706ca4884045893113520b3c03c83111ccd187626d85be8bc7043c69a43cd86d20c341d443bf879a0f2c48340f181e2007c18d8315135103c600f88ff061e23ca011c5af0b9d007e14f801f0c3a1e0c0788191230618743c180231052247408f85e30bda242c27586c5077e1ea436685b10ea2297448740f18046007c30e87830bc617b41cd9183105213ac80287a90d9a16c448a87511ff2400c2bc89e701e236123adc5a5294917a61cc9220879f3eec80c82571e51078e0f18f3a8047007c5a9802283c7415412b90ca80b3169449e402390d218743c180590b4a008c1e7801f06ee0e5c1da83231f1a0bdc4ce8a2d0b7a21ec43e91970fc6078ca94861d0f06007c1bb891502fa03cc2f48a2f2d1e248a2f4d68f11e5078e4a48a2f1255008e00c8011079e007c1bb8397076a0c8c0458f8d1abe5ca430e878310d254a44ce8839122a28b43c080590b6e21e443e91950f7a078c3828023032217a20f1c0110bb6070417b801f06ee178c1e680190796117c81486470e021ddc011875b03c65e923c0c5792de10f3e434861d0f06007c4ce8a2d079e248c4f9855f0322462a1e7c8690c3a1e0c02c85a5003e267451683cf032223e4a54866b15011d2649994a8879f18743c18869003e267451685a500b216f443d919710f24654517801f0c3a1e0c08f85e3295227844d1946f12fe0e6c11391912be9016600f861d0f06460c463401f803e01648ee829f079e18742ed85ed0cd61d2443484e10e6e2234b78475b92561ca44a44749ada2006414f80110eb6022c1bc817d079e1ed424a87f1147a1e54283954d0e911d6eb68837902fa0f3c3da849500b2477430e88cd09c21ea414f861d0f06178c2f687950a0e1e043ad48cd879e19ac2ed85ed07960f44466850b0e6e21a43a448cd80b2477414f861d111b16c42bc47818b6224543a887811aa2279c85c478183221e023adc29f0c3a1d6c1cb80f1864603c23c0c8e712165484476475b8f06178c2f687530b6224544f3900c8e9318742764281a4b20a040f5904e89ab166c254ca2f0aa2520a1e7c4d5111a135402c861d0f0612a447388cd079e25c48ee84db0b3e3614be08879232a0de430e8783294a52a44a5971912a50f3e00f84a911ce233426a861d0f060f3c1e597b712ee166c2d28499093619f43ad854d0b76462c43d8953232e28bc3c0894f0e4209d418f92ae8953135400f861d0f0612a43a481910c3a1e0c4d0811f123a242c36290a88e9318743c1839b079e0f2cbdb85a5119a25ac491859b06e60de424c87490cfa15344b048cd8c3a06443c145e9921651bc47644a9803e0f3c1e5849b09aa12a42f4801f079e0f2c24c805923ba178c1e680190bda16c43a8839b2da242cc380845f2cb60c8c4f38fd08eb70f3400c83cb08b6117432f965a8bd301648ee85b10c3a1e0c4d08a6b126e1d0480144a98eb6007c3728a39014618743c1811f0bd2176c1e783cb093219f435b890b09521534b78878b077d12a630e878309b60f34a8e8d950952424a3adc6e50c3a1e0c4d086e509aa047c4668d851ff23ffc3ad96d10c3a178c2f68d510ea6400c2b389e6919b18742af878289ab016430e8783119a13544ec8b4f1af2477449a85b114523fe249ac8cd09aa25745a783790c3a1e0c6bc8a33023e176c00891c91ffe070c4d79029034a24d4a76875a969f135430e8d170f05276646684d5003e28e405184710c3a1e0c2f485db079e0f2c2a684990d6e0dec5a78d7913b2331c68bc191053e240a663c61d0f06047c1e683cb1cda3f8c7f78fff1ff600b4ab7882d26ae547252ec74122b913564668a5d169e13546a44a5d998e00649a893ae94730f3c1e5849a89ab) (q (ReplayFast.packedGroup 6 0x3ee6e380fb055a0edc2a481f311a607d4c0b81f506ba0d8417582050512140c25b8e0d083e37ba25bc4b7083e608225bc50330390a260fa835d06c20bac10297f083eb012c1b0835724ea191c3c1850306ba085c1da938125520bacbf893970ea907ce0f9858f06ba062a0f9c4b701f60ab42a481f3076e1534323804b0ef20a2410d8b5503ea2d442cd85a50b7621e48ca8d6f1a0e35b46ba80530bf6176c92f973b0f2e0cf493e86e70bed07d607d82ad0a9207cc323804b0512086c25b83b706ba35bc6838d750bb636340fa8a890ed605246c585071a7117de2cd85a50f750a2607d82ad0a9207cc1db864700960d8c2ca877b06ae1de41b08061042e4d741558b310512140c39b8611049a2c6c16697d909324bca25bc549055a191c07d804b042e03ec156854903e60d741ab83b5167e12dc0c78a88896f0d742c78189076e059425b454981f60ab41db858f06ba15240c445ed80ba4bfa2a4d2f7300d12de156864701f6012c10f96591b8e0edc1ab835d076a4aa459f857315120c6c0c78d74876f03ec31d82ad9b7a03ec6e3877d0ef61de425b82ad2dee0edcaa58d5d0bda012c6d88d910bee342c6db81f70a9117b6008970b2ca915265988421082a36cc9928db4876f371c07d85930ef21dec15696f7076e183428543b78022012c3be877b076d0ab6008804b0efa1dec1ab8361055a5da42f683b78a925c3c2f88637076e085433443b78c661c1ca9f8657111a0edc68845498bca5e8a25bcdbd01f6371c025835706ba0d841da84b7055a17b42a444b78022371c07d8dbd0cfe0d741ab83b50efa16543bd87790f02018c310954b1a4a1eb438086cd093212dc39385f10cb61baa393c35700c6195c375d35d02f91b36008816500c61df43bd860d27024cdc32b85650d9a3c3c2f844b7935626c44db84b71b6d19fe1ae8357076a012c1b185950ef61de414196f705121884282954b1a4a1c0412684992f3e4d44144462186ba0d5c1da85488bef012c6d88d910516370a2a4c58f0ef21eac95482ef8e0e172a144c04b0512364c6cb828d1a750a26144828b051e3502106c60904190b360258d911a4608e46df420d8e021ada07dc5f7041a03ec6e382cd1b360bbc68585930b1e081c032955f0b2a1bac90042efaa92371431088390e4e15242e486e50cfe106c177467f83f6163c1ae81890cfe059c448857924d6145429995511b691c9e6e287631b750bbe8d18db4859b012c0e282ef043220e41778d0b0056014c0f786251a020b3417b858f06ba35cc3938dbb085e05440c4807f15121d8c088815f102634fa393cd7310720bbc68581ef06ae17243938db510d205b40be48698b1e0d742bc853303111c9e2c7835d08362d440c4819102ce2a22177c2ef06ae163c1ae818b00c2593c0bf42ef8b1e0d745b542cd809617ec6c8420da86a342c2fb820d1b8e03ec16682ef0e4e012c6cd8db71b2237046988d650bf607bc12b805724f91c9e1ae858f031201840b1804b011a366c6db8d911b8200fc01c8db32aba348a2fbc0fb1b79083607d8dbd01f608346db84291b7508366db820d083e17da177cdbd1b6e0bbc1068429083e36ec2fbcdb30bee140c93d42ef9b7a012c6c88d9b03de18946db877b16ae36d41779313259a2f7c28a8891270619fc6e286ed0eba36fc14e8dc285df1dec15b92130e863712166c2cd0b1e0d740c5858f06ba4f9c16c8188859b03ec16698031b790b3607d82ef0096163c1ae8dbd1b6e36446e082cd1b6a128c3938b4d03f6342c9c48dc503121d0c16c8c728e4f012c6c885fb03d2081c97f80551a150b360258d91032e37046de861f0bf60bbc0ce8779059a21a40f482070cfe342c44987eb10e600ac0d68db30c2e184c6e18dbf0e1219bc66c8a310e4d21ce0258d910cfe353c44948698b1e0d749b681888f07604c44142efa34608366de8db7082636d209fc067011903ee0088dc701f618dc10495670cd21c1c2ca877b0efa06742f8860d09321bec8d18db71b8236d43c18dbf1b66128c2398cc281f7371c3be83630b1e0d7407d820d027e508c0c5420d8c6a4e3437d91a4827f18d42c9813f041a4c94978850a841b04fc025877d06c60d5c2c7877910d2084c0f4804b1b76366c6db8d911b82342c6df862900a610ac3378601019a34c403691d9041a4ba46e282ef0e8606640e689d70fea1cec44442ef8ef61de419096f72b0108360258d910056014c6dd858f0b2615146ab820d02820adc940807e827f04fc1099262827f17dc31a93252ace4bc433385f30096366c6db8dbf1b2237046e28db31b860664314866f08e600dc1e187112f8e21ca07dcdc71b6a03ecaa5813f0cd21bec46082ee9073012c6c842ef85de20a60258d9b1b2207b468542ef86c60d741328d0b2f422c9c1778b4c827f0044aa58db50efa0d8c3bd835d042604fc37d86570cb609942f88d0b2f42287c4c382ef8da2370209fc2132a9636d409f981f06c60d7413288ad1b8103ee6e3877d1072371c4148db5111a084c2c783631b820d7413285930a820bbc07d88c7918e1b443628c16918f30343638cee915b49dc5ff8bf885df00442c9858f0a821df43bd87070cae196ca1d85f1144a287c4c386d105dd223633486fb0e0e164c2c785411b7603ec6db8dc10822128c66548698c121c043d486b70d6a092c24a85ca9073) (ReplayFast.packedGroup 6 0xe0c05a48e382225c0a45fc5eb0bba460c1c186b52efd1fb6a3e89fe8fb747441e646f5801e0074a42962301691af61a795588c0b15042a1873902224a72176c4df0ba103de07b839f03420674176952927090a163bc898683ef137c94b40f7850a17742f7832103ee1cdc7e780f703ef1de41c3839f23e903de1428321064e0c94390800f003a07dc1918f01016a0bdc0f486bd134a272c1d68823104e1f8c42b80f701e658d44d583df0c0a3f1c2b8856713861bd44de46058a9a156428584ef137903de390800f002e066c45f89ab00f61584bc4808d1cc2391c019860501ca1fb43ed80f6917f0f7ca998513137a15c44e186f58b365eb235ec321064e0c9419186bd0e5206740cd82191cca01ec51a865f0f563f4a35ec19f0336084c6b98fad1f920a3c3ae8f631fa205dc1694397929a1ca44b9432591de1ca448f428583ee0a141cb832512490e5e49283971f7e24940ce80170336398ca6c965b12aa4724185894c850b0a147df86bd050a53644978d730dea003c0cf8017003a0e7c08d86cd11be0c3449446f5833a0684ac546bd850a25747df4397833a066c77e8eff03d63c0a142c5dd0bde0a141c3837f064a251c6b08928864b0adc45f4285856e22fc14285e50bba17bc0d08927073a35cc31d42858bba0674007819f002e17bc0d0819b050a0e5c1bc8325063e0d9404587791ada35bc683873703da362c1bac9290e52251a142c1f71e02088c17b819f03420adc45f8d711ae624bc1b5838d2b3e207c40b95bb03363eb40bb837f1ec60a1449441f783ee005c00e839f01860b5c05187150f6a587a0fbc5e5002e54a44fa94c9073a0dd40fb8961014617ac2ee819d001e067c00b819b12d60994b9e86bd0dea1be43728fbf1c7605ec0b4808d07be3edc7e28fc31f923f0431793e486eb2584492837506462554190894d2a52346c4b243759f7e07de17b819d034256340fb88e3014625fc18a894d06ea05fa4bfc8e3063625520fbc1f7033625ae7e582391f5907de4b0896b073e028c4bf8e65130a38ec17b819d03361c0c10a8fb71f5a3f2446f807b03ed261605185eb0bba1c5435b497f8bd617740078017011a022c4bf89850d6e261e1c391f492ff0bdc4bf49858bd617740cd87791ada1adc11c8d8692ff197cb99496b85ee06740d0958c92c325844b54977872e25c61bc91f492d70adc7df88bf833a3edc0cd8fad033a49a40f4800f002e07b473293fb1182023c04593f327de3e147e3840702d23f0c7e0805b0a323d8c30388be92c307a40ce800f002e06840cd82f71cc65634045495d833a066cb418fb692b309c4ba540f1873a089c134838306ca09ec13e80f1015202b4012495389b6131c5e0494f89b6131c58245f184d217c4131494b9a263ad249ec2692d72195a483c39b29d123ce1d082d68963169c26183e909611a7e116869e8a9f153c00f425f84be24f430d88f30f5523e61d088ec91e7097c63688f315b6063c49e8c8b11f2241cad085ad192123e612f8c6d13de21a41d08be72a4223e45cc48f384be31b48e48c2906d224f44f7830f0b5e17343d5886907422f9c47988c492930da4a14493d84be31b42b9856515b632440c7866b1a3630a249ac0a328e124c6a8d80e09247154c2dd490f86f205fc491817c84bf27bc1bc92a702fa04341cd8937191616bc64a890f10f24654a378be70cae4d541d785b1025a01bc648825f04cd243e14f8adb07360de44f789370b3e16c4648890f1916154c49a89310b6d24de0c596630bf524d61bc817d021a1ed414f8adb13de02ac3be81911922243cb6749318972320a2a2c4f502461512495c01b002a1baa491d7dd111a56b248ec36d293e0eaa48ac38723ed1ace35995c0921f1664641859b1932157c0c88c91070e1d043aa94fd0e2a40342838c8b0f2a131c24a900281e3089c13191f301e2092a485c15b0fca0ea2483cadb23062e64645952117ce19ac61485cb09be31e403d84b513de0e8441582d7041e02dc636818f061a1f02481c0bf2d9123fe2d7882a91f3320c47f8c95032a23e247fcc8311fe12f464548ffa30202a4056838f190627bc47f818f15b604649cf8c8b016e1b44a3948ff99060e3c47f88f3075523fe1a0969f191523e61c78c950b321344a29924691e7207c8ca946f191523b62d782d700220622473c38f24bd234e394830f2f79233601581ed00a655840e642bd857e0aec82a40859f2e0af47c54081810a0204012485b8826137442d930e916701aca22488d812e0104008488383160d440bf487380c24d42434c5af070e05f40bf953705ae062404b801090270cec7df47f980da47fa3ddce431ea1199630486648f071c1c33446dd8c7220b45ef926b0dba179c8e247818ce6026c23740118022467a107c011041d1df600896068e4f0044bc046eb8022471a366c0112bf51a76008938a81ff004407f469b80225ac208cc011023119fe00888b28caf0044b00463b80224f72310c0112c0517ee00895a68be30044aa745db80221a722e0c0112b2d15260089516896f0044a9543b7802217021b0c0110d350bae0088af2855b004492a4289802217c2012c011004908161e297cc83ef189402981f7005608140e68289061201fa144c5fb27ee1f22102c0530bf607dc01587f50ff21fac3e681ad062a01fa0fad1db0bbe11ba0f9c7a9018d)))) (q (q (ReplayFast.packedGroup 6 0x24ba540c55f2499041608296a283f73a040fd906d03da3baa0fdc1fb03de3a2a53ecb39103d1c7e38f833294ef088cb4549398b3a24e253ac38323e929b61c687292c7927fe2cd83ca9303136cbf046e393fe17ac2f28017003a260437180c3017a3d62535c7411fa129768ca94b8929b003c00e817d129a05ea52ac849114e1bba084c37f0211292e18789c0948b166c48e4a3d874224624c2c19d0336261251cc56b25c50b9617282df06c928d631a807113e928ce13d94ee945b179c35c4a29807e113c0b7941c944b145499848b3812e22ca511c0e501e9287e2cd872924da28ba50dc3870f29284e24284f70b2d0d160168344905f00b4212882e941f0034004812c8be30e741af827d0be128262d4979c940f1694a5b4035806a0f724fec4191a2527be20f8b4a93d30d64b8049e3883a5fea4eec2fd2e5921a60259400854700ec15145458b621512142c28510d124ae006892a835f181c0d747818c164af21b1c35b06c51a86247878084531a8411449db887e4e3a11ec36f0479274617f96fc9387598caff4999873a46ca4c9d5df2c851c9e1bf8726858b0da41624621872a5a621b1c3630c41262e1c395dd298d21662cd978b13162d240ca88589317251c14f83790736460c33593af0f6a2c8405582eb16ca548459680c1076a547c19b48598b365e2c1c7885907565aa41b48b212b6e2cd242cc59b071e207c413919510ae5e6c39c8858930f13cc2864859a92652a45b48b3d02560e7cbb888590ace135c5aa497b844e5d6242cc5bf28f2157c5b49523152120261c6857b0afe12bc4048859068256f2241c4830b7525ae38083b12e6522fe0f188be92331de4baa491187065dfa196d1d510410426196810891eb06744c3905703de430a370c67d079f1ec4a6341e3850a0e7c4b586e1050a19ac4d281e311aa0e844c0946f13fd078e40688f50e421b841c3801d12222464af9977f03c625ac3708a09079e0a1248cc96b0dc223d439089d104e253f40798918922325ac4e8827129fa03cc4888919a30625541b782ff052924461c3801d12f523d61c3801d0f2a23d4b4a8d6691eb1b844b5828503c628241c38795079f19f450784db07420f3a370c28503c61b84488819507420e7ca7f89c3132627a41b482f9118a278c40f46e18dc2246447a495185f209c4bb64919870e078c2f285ef12a203dc3a9967b13d123d637081e3018e544c14246e1923223d41c3801d0dc225eeaf989518d565dfa370d18301ee1b844bd89512a422772370c3050dc252a248cc3a1050923d67e9828503c6544a474d1832bad1bd61c28d54879f2604507825f8b4a52220f1c01d070e078ca4289da83c70a141d08017003a030c2f785e5050a0e7c3a985eb0db645f437a819d03c6097c48c8999031e0f3a0f1c5ef0bca0a141cf875322fa17ac36d819d11ea23a44f781e291eb1bd48be8285073e179447a85eb0db60e240c783ad103e46544fe91a9131525de0c78fbe92bb057c4ae47edabd60e9237ac6f50f4a1e8414285eb0bca17bc1cf83a113a21d4c36d8a070e86432a37ad043070e1de438a86f50fda25dc9d782cd012a0ebc8c196570a0e142419b948703d2101c1668231033640dca0190908fdb0e1c38a86f5298e19f414283890fd9281e50786c7130125ae3bc896a8fdb1fb45074a038c9a5b6a37ac7a10de9097e3a1825e93fb095400b801d01860674b2f496daefe559c4b649f9a956207a47ac31b060a23d24f9c12b2ee127c60ce800f002e066c272808d0dfa0862084c1a1033604224f7c74311e927b62d7800f033e008400e861b252e1eac37f82ab927a5792084c1090555279e40297ac857b067482b85e5002e00842f79455025a1d5c7cc90d113ea0b0c15e90a09223063c0ca891093c7295459c899293c3166cb1849d9a32e53ca4ebc59b0b752756394963093971c0410c49bda32a16943ce49bb88ba084c22d49b78bca17740ce800f002e066c04689b18cc208624d7c59b2c7926ae2f585dd2aa526861c6924c92e714d42bc42bd8a3e278a042c973057a02147c742bd85860af48224973a1020af47cb491f833a066c81b97d321051e1e9a59080859b0e6c166439789ee4c9a166c00f003a25c43bc83570b2a0e5c4b983bb0f5203ec3c382cd12f202d23c3c66b12e21de43c389cb0bba17bc39b8357077625cc3d48dc301f60ed417b85950b2617acb8a820d0e0a495c24b896d0a22142c1ba816d0ace0c8c48f8a6d2e5a27c23c3c9710cd617742f787790e6e0e5c1ab83bb12e61ea46e18729076a26842cd837301f616542c989ab2e2a1c143c3925693571ca407d85951b7e1a444d8897989c2574a3c3c19d033e19f4b8a86f70f0e125c13288c30a1625e48ca85672c9626f24d0c5dd0bde1de439b85e50336270c4bf8d97034a24fc191875313d21d0c719497392e20d5c1dd83970bba25c43bc85950bd61e9c07d86b7080e36fc4d082252ba50e5e33585dd0bde25c43bc8737072e370a4b6c19d033636f46c881ef1b35257e4d0897312da1a1c4af49a98f3a1ba42de49a38bca177433149a1934229f43458a4a93431a443448a44933b40cc82981ed1d3d261e0cd9036930b408c74781ed208925fe4e1872914ed25ae1cd837b23e9259646588cf10021f0cb728347074d25861ab817c92bb16bc00b801d273e06241d080c2929b) (q (ReplayFast.packedGroup 6 0x1e4188815a90130b0c466477d817a0e3426381950b46202492783cb0682534443c4751833a0632393c55f15c51c7e39087768dc7157cbca46db8b7e546c34742b3adba1cd415941b584ea0c840da94a100391b36b328ea28d7b0e3c111836b0d791a76113835304f609348f9804300391a6e04585108cff59cc67546678a9215fc47040598b3a0162278c3c707921eda0f5c57d0af6023e3a0852081030f7c2ba81072a0607ac9d284f309e2023c05580810caa119232bc3872a6117ee182830905fe2afa2f7c36d23d658c22f5c06d23b1179602f840b261a4c1cac345dd8b5e06840c445db8e06487a2e0c36b074d16d62cd946b2951162e1c7836d2f7e166c1d487670eda5194bcd40eb81d6165a2a4c395098e1b4492344b78b3201621dbc3872ed50ec61b5979686eb088cb4f4361941e50321acc66b187d0cce00e80a902fd0c961ac91f885df209c42b881f232a0e3c2d2859b13522912175d1a90992483a166c6110ce60082007c00f111902060078080857b003c47c42b9801e23b2078c00f01e10ab600789368557003c4874011801e0042107c00f041d0a26007877c83df003cb8741ed801e1c9a0f1c00f0d3903fe00780fe8343003c34d4119801e04620cfc00f0cfd067600786568337003c2fd4169801e176a0b2c00f0b8105760078548820b003c25b40f7801e0eda047c00f06c1022e00782ea804b003c1564021801e0a2200ec00f0049005e02d9316801f007400b819f001e067407b81e9011e00840f68105011620a419d839f0d99041601081ed011e03dc0f483388043067407b819b050200842f281e90bba198c380808f033e057418c8313063a23bc08288fa82bb023c007801701ee07a40458984820b4634166408f833a03dc0cd8169050207a400780170bde078c8e496f7020a2614811904527e64fbc047845902ca41c420390770c5e561c416926b26de3e3c0ae8512820b041418c80f6820b067407b819b02d20a042f782ab03c6285c082838306fe0ae44aa410582d203dc0f4800f034207bc082819d01ee066c0b482810556078c50b81ef12aa17bc15cc9a52dee069415e903283df067407b819b02d20a040f7977e8557067407b819b02d20a0401082cd06ee22fc380977e83df008407b81e90bca1774aab4169a39205a40f6c02101ee07a42f282cd06ee25b40f64169804217742f7917d0e6e05a407b81e90bca067c0cd8a17134a07bcab382bd20660694951895483df05a48be8a170bba17bc39b82bd01ee06740cd903320a607bc85f41ed80420ec44b84169820e05a20f5c9790b225b0a0b4c19b033a05a407b802103d252544d18707039e17942ee86670bde07b4a7e8737133a15d496f81eb0b1616d42e5897e83db03dc0ce819b1f5a3edc0f68e6482d30aac1d1802101ee07a419987ab02c605a41d1802101ee07a42f2819d002e17bc0d087ad02f605f41a882f50ea253dc272955e855705a4a7e41eb81ee06740cd972e82cb03dc0ce819b204e41240f59072804303dc0ce819b2cfa247c47a9057206e07a42f285dd002e00843339323080e1164222909121764284ac3805f0c5e20b4935936f07e24c347cc851521a2058c99a40338066288a084c3692f2d03de07b81e302ca0ae42d9961f021206540b2410981ee05940f182b90b6604243d686e283ef0e548d841098b660e8415c800f033e005c00e87ad03ee042436692a11b1d07de50b85dd0bde1cdc15e90ce82cb078c07b819d001e005c0cd82ef0b5e07dc0b282ab02fe05f41ba92970b9e0c942f582190d7e55c235bc18f121517ae07b82b90cbe03ec8fa839f077719ac19a4375833a003c0cf80170336007427284e3011a02d410c870304990aae07b81e303ee05942d7800f033e008400e835106ea27c4155437583c603dc0fb81650b5e003c00b837502ee1afc0468e3a86eb17742f7837f0e6e05940bd894d06ea1644ba343758b5e173c94b8357033a003c00b819b0b2e1afc27b808d139612620b2c2b902ca0cbe1a883ae864b067400b819b042e085432f870726a24a5a0b2c5af033a066c0c489ed2c32059410a41f781ee16bc2f285dd033a066c192879312ba05f44a683512c322dac0fb89b0864b03dc0f182b9117e16bc3d585dd0bd61adc2e790c912be137c4db42ef857217742f782ef02121eb439b897f219d0bbe15c85dd0bde4a84335873712fe3f3a15ec72913490ae62ee82cd03c617bc45f82ef06521cdc191832f05720eec8678325057a0dd21ddc5dd0bde1cdc16687a7076229d46e1832506eb06444bf42ef859a0ddcbbf819d033659d215cc2cd06ee5dfc6b98fd312d625c211ac7451fa1057e2d795ab0ae60bba07bc15f0db624bc6b980f707120e2c53a83ba81ef078c4a386db125e03dc4928375230624e207bc6db125e057c0f1894706da0eac40f819b1f5a3f4c6b8800f033e008411880f7102e088c11a89271f960e844d5893c81ef057c07b892d033a1b6c7db8271057224a47df91c906711b6e1cd897102be35ca1ddc0f712590dd60af891d0cfa24420afc1e302be0eec49785af0bba17bc36d837f12521cdc1ba830f0e3e41fa36dc3bb125e063c1d788de8777057c2f585e5059a0ddc1cd897107761e9cb9e89430db6249c3638dc082bf24fc541893f059a0e6c1bb8971076a163c0c4819111be057c9d74a83832a) (ReplayFast.packedGroup 6 0x23c2d0851511a624dc08889d3073e06144358a190b36064421ac3c307920f141e393e11aee35ec6c184350ff121ae1c394fd10d6066a47dc59b13ce28ba47cc3c9078e120c1a493e091a74ebc08888d326a923961e183c70b3213442dd8d4308f5234e107886b80da01841e183c511a604e443548d387860f1475a85051d8d21ae7f085051fe11f9e2848fe48a47023c0c8808f078a0f242d085230f8a21f42dd85bf0b36234c47283870b420f141e485230f8a21f42dd85990b7e202c45a886b0fce23e44fd866b134e23ec50896950e42214e3a0885291f7131450048f9a9fa03cc0ab82f7012a1e8c475c4db098e296a472c4c714bd234e04785a1078a0f2429187c510fa563c2dd48a1811605ea260c7af018d023e21885a907920f142608a7914ae228446b87c5011d22862d4874108621e6c1c7839514162654b75920714e5218e49b8a0a898310c433589c510c622d43a084c090c716a41e483c510c5219e1bc839b0559218e405808e90a30684ac2484f878a0f1c26380bd2a7a213c25645a789c656522a1c851069224ba290c3c9078a0f1c2d384ab10ce1482260c31529c910c61558431098224741e483c513ee28142aa85a90e82148440588b50cd6269c2a1838907260a144e98a1928f61ca447e8853862a1dca2a1c4c10862281448e854313ed21461e483c5078e16a443144318aca10c235bc4e30b95132e16188a088630aac26584c113f624744fb85ad0b9612d41e386b710a2253450085ab11c21584218898290a3132c48e85ad29351ade26584c113f616b42e5891d11fa47244d384e90b9612d426083c3078e253450c8a010b3a584c51789571196460442580a308f5132e2d685cb099612d426082ab14021304a9489d3123a280c4fb44cb89c613041558a108983130426586e5074645f42c2c7ab2b55130647284cb10a6251c26588e50982247435b8a508997132c2c2831b061e19ac47844cb91ca234c3bf84cb123a0e3c2b98543252e21442718a3f03fe5454a848617115521461d187ab11d5161647284cb0b0a241448d84e3071e4e5c2a1890c8b0b234c3bf858511f11ade2b288508b0b251c47d88e5123a1adc079817d06a221440c785850b8a58da35bc38f11ca15841b686b691f7132ca2a8a3f09c6008a47cc3a30f56251c475d45514d1234e47288f92306234c53f896f071e53f41b580f311f60e9c41181070fc623acb1a891a91f70c6c187890b1235234e47284e311a61e841c78543272e29ba35bc07b0d6d234e27188e50b9e16b452c88d314dd23e647284cb123a0f0c1e28a47149a0e3c2a187a10ef21c54a7e94c7147e1a848c785ad0b2e440c295894c91cb24742658a1d0b5e0abc2a689370aca289a157c2af0b95234e2aa893690a72424260c4c110a522fe07d859690a716ac1e283c711f5214609788508fb70ff48ff85d500120f92278c3e5077d132e27887db0b5e253448e84cb146213c43ed917d123621462b088be8a87155449744f18b5e1f6c2e584b509e224744ad8561123a1f6c2d784f10b96150c25a890911ca24822a1c4b512b6150c2aa8b5312a9150ea92811d25fa13bc2a188458c7e0ad2278c5af0fb624742e584b512b61f6c2d785cb096a13c452f866b126e16744dc8a5111a654a43a189de89e31f6c1e385ab11c210c44cf89370b3a2644278952911aa2492218c5af07920f141d088f3031202dc08888f910a2214c42287c50862148c278859d1242548c53744f19b7213c24adc3c7146e2884b0988e112b626241c183a10559257e1c19181015205f405682bc917f0f0c1e2807b031e39bc7f288bf1fe1255653789672c2629424a6c7a10b9910c61e183c500f610c249fc729061e16744e047db8aca1f6a475c18f12351f6e2a687db0ae6063c48f48e58b5e0f1cb0988e111ca24fc47547db8a9a25542b2891f0fb60e7c4a647db928e0e3c142866b14de26fc2ce87db145d257615b823492ab15342b685af238625363aa8fd1126e1d0c4f247d380f60f0c1e280e3086221143e9491f926e243245fc03f027d1f9633e87211435161618d85850fca59a2265c4cb050a0e841c486e508e2247436f88bf09d2247c4c689398d8e42a2265c4cb1272297a265c91d07860f1c343859d06da5374465884b08f2132c25d8a20928f156449b4925a8b225f248ec3c7124a12d426f84e5123a291c52d894714fe0a141d088e11335251e2d783c711c2584c4cd896f127f0e84479892d9286062248ec92509be247449f8a3b125a297c14294fd073e0e844ef898d07220c1446e87c3075a063c083890892870e0c8c0800f02f924b61b6859d125924fe48e8939871e247a1f0c3e12a6524de1c7892e846b1d5411a492f87920f143a094930b525aaa48fd1a910aa247a496c3c3078e134c343949d29b924a625d91ba924f530c34884819196212c240491d923a24962b89296923f16ac1e283c70d8a5c8248ec4b509be139448e8907078a0f1c5008a110b561b1425587bf11b20a141c491a8923b0f0c1e283c7055628644fd8a011422167434386c50b5611e495984aa922319f450d490f8d8a13248dd490ba392272247dd6e90d8a51d247cc3c5078e12f425648f5a2fa23f2477c10f139123b626f8a3891bf1674343891c917f22fc25e84c9148d22fe51d84d314b5218e3db8863011d22362d8948c9053))) (q (ReplayFast.packedGroup 6 0x156c00180810a9a240407ac34329f90206040855f0aa245f448640818aa229ba02cc12902ba022c1f04003811e04742a88002800b13840404003800606440ca890d053e2812001c5a50b360f241e38003140a0164002858910f227fc52840058f6a0f0c6bb8493000901660018a050b4a166c1e483c7147e016443c858909720a7c4864003871e120425c8002800b23d46bf4003921a0f0c6bb8005000619ac5a98107137e259c9628d371ad626bc0d280f489730f0c6bb83c51af61574513843307be35fc2688a3e890316942cd83c9078e162440f9692823b0cbc08e434d812e05ccb0d803900390476047855f02390d0e2d884ef0202043414a953902ba007415fc3f711190a562d884ef030e062c441815d06ba4daa144c22303ed04762d8811d032a0d0a08ed52911ee16942cd87e5295a16f2047c08f0902047414a8289065e166c2d8952911ee0afc1a1c86711f90afe1c985a507920f141e3819527c2497c2918d831af60afc2998d52865f0cbca914289852a166c2d283c9078e0d0c0c893e1069a0a22259c4ef0b710d361e18d770a0a360a1a1c2950686064c33589a72a5216d44e943438b360a542d283c307920f141e393e10b760d0c43d887f0bee465c42387850e425efc1a689fb2d6a58a44fb434d8cfa166c34889570706239405191f31306213c50042958b36169414a8a3f0cd626fc1a6843594ce16ea1a6c34d032224321a6c59b16a65424051854312cd0a562cd8295121a06442dd887b232e28bc33589be852b166c3bf8434823b023c08e834d121a29bc2408295147e12cc53497b70d522814b6e8193137e0da447a97ae8967169425c8879110e294436284b289731b9447581912f8111e642b8178852b169429894fd01e6043c14a89be869b148408e84810b4a0d3450c8921032611e452685990c3911e60c9838f08f203cc08789cd079a0c3440f8823104e46543f188572f36055c2df873902225dc426b8567146d11e60c983c3078a583c51b8a5f097e16fc43f88472c510d3608e848129fa0d3423c87d309711f9626389088fa7131c47584d701ee288225cc19507860f1428885bf10f221fc4429195108e1f0cb9c88f113725ba4477962901ee26b223cc38f0b4a0f0c1e483c709721f4c2cc85b710f221ec2c4884908f219f450d85090a0e378a3e9c905032616fc44285110f860f344d944b9871e03cc25c8905032614444d9830d079a207c41191950fc65e6c0ab8739022228ec25f8a1d0ace5dc225cc599097224242d281930c3b0c6c291434d823a53f407984810b4a23f430e89fb069a14444d38295862a0a521a6c4b914010a562cc83c307920f1c2db887910f61624406884906860d3423c87e50529187638a811d11fa53f41c384810786064430e8a110a7e5a5230ec19101460f0c26d87d313ee14fcb5a411d8c3a1204047811d0fcd23d62638a50823b0f1c47a810301f2535408e886b1306280426388e091eb53f4a6a8a188c3b0e8c047861d0fce041ca7e84310ad259423f3d17d14dd18760ca84808a6312e45284481811e10c41e283c714ca14c430e89132a4654941d080b7132a295c2d584808e6b1efc46c946e8c3b10c40c78521141514c62188a650a62187421894d52a52244c18489ea8c3b10c45328531141616c430e866b13891876218830d05f2244c8e189ea8a7f141c3f3451189de187439a96dd021e574499485108a6310c42d888f90a621c541c783a311ea03cc2d8843114f20db41d4881f104646543f1810f020e271448981570222242c97d87390a7e1e6a485c43114f20f0c28385050f5a1ca48934531874623d41e195290a62242c08781070a0a0cd47ea490b88620e8cb28453f8b56295a298c43111ea54a44f583a307860f142988ff11fca403c3bc84312a5227ac2d887b10e863f4429b85090a7e123450d81870d560eda298c50507860f147f085312cf50a262d883c3078a4d0c1cd9339012e062414480451fca14cc7f048f58b6210c447a88f990ce282a47ac3a3086253f43d688f911ea244a47cc569201d23d61d1812f2b9e54a49f6833490c716c49a1839b0e2a53f400781888c3b13bc39a810f0b73159c28745218b62219a259c3c5078e131425544818da251bc42a84b282f3065430e408f811e14848be8179020e0a7c24085a110c60f0c1e385b913f613442db925110f6255c424838329ea11ea2dcc5a107920f140ca89d70a4621e443d880b232e585c3b089e089030a7c083817910c610c45208431141616e4240869116a625a2240c3c3078e1204bb145b98862028c0538181070625a20bcca4d020e10c453c85990b4213441e183c711ea4ce450c81950b7221ec424847b014e25d41c1817891eb10c453c85990b4213441e183c7014611ec424887b0b7206549d78a1890c710c42cd859d1481150e1e183c7124d14860478521053e218c2a18a19075e0654a62950906a602ac07e811914be21ac2638667133d150e431859b0a8510d614f843107860f141d794c52a120d4c1a880ab01fa046400e818500da01843d691031da210d424980d72261218e218829f10c5234eb0d818490d70e840ce81848a43023c14f808f025e24dc47a408f811e10c448985430b3224142cd89210a2a247c47e97b7123624244a787410d8a1482291c3c9078e16ec47c887906861622047c5230226) (q (ReplayFast.packedGroup 6 0x5c42341c0030d05206600188188fb3000c44445d38006174a3c2c003236d1c4e389818f0f0a30145da952119b51e162ce95bf16f20e343f3810b170d12e61c684b88e27063c3899231103e46543c2946f19b51e160c79231104a1f541c191810fa6028c3aa96811fa21d0c643471387061f4c3aa967b17c51ab605b8111273d1a6e67295bf178d19161c187d2837302f436481b88173001c05c82ab15c91526a378bbc86fb0e641bb8227265e4812196cc4f2b9a2e1a13cc6872ccd09de26c827283731a1c269919b0dde0d0419e91a081630e84356837d044e06e4a0782791b0202c40b28277127909ce03d864d0fb1077632a81dd0c8906d67f685c91fc902e600385af055602e41d088ff11e6062405f8caf128607b45d08c3304e616ac15585af2c26329c27186b70a9a06d4394947f18d21774057817b007638ea139c2ab19720aac65788f30b5e0e840c48943174202dc96040b9800e0aac5f882ab017208de5d09521195d06d61558309062a31a461980bb86fe1f4a05cc2ab014b460c6538735195d001e2a481b516121e1465b8cfb0982063c3358c57061a0db4676832d178a56fc1d68ce3103e20948ca87d5292e0e3c8f8879b0d821b2c3678007096a130c66991d30cfa582405196cb00f257145b340078d82063cadf8ce30cd6315c186836d14c61a6c2c088d10cfa1a34003807b00f2334c5b384e12b89001e00183ad104a1f5440f87c12d9602e405d80a5046e205c3898273000d234633591d318ad1a6e33587e718ad0cb60c78ced0cd6315c18683a106da0e0c113897b2ee6338c2ce84bd08d2525c1c7832d23e20f3433e86c1104247cc49e8849232e028c054801509e611ecb1883d30e421a6a3c2c8c9036b152448d81b515ca065458089ff110a1f0c1d6830f0cd62b1a0dac91b0b3606440da8785096a131c26884d719b6332c2d2838f2d26564c52288270e4219f442b89d70a9a57e23c2c59b03221bae1b69796836b246c2a48191195e131c49281b5174227fc43c91950dd632e411385a323520cf446897e70cfa570c65346eb832206d45d089ff10f6465c2cd837312411a3e36787970c5612aa1b9c22707060e840dc827902ca09a406080bf03d906d62cd819113fe21ec8cb89210b36168c0c8837313fe21ec8cb87850e4221fc3ea8879232a584c65384c7036a2d1434780a32ba106d62cd81b50642515c63441b5848624ac0ce96c9036a1bac634890103a52496657819111de2fc2490ca2f1865246e2a4891a8efb1b243be491b99762c34478890b831e12ca469c0af11411a9636f88c7203515262a4890b19f60e6c859891b292e0e6c859837916122f141b9866b18ae1a944698c8e8d4b1ca41c986a491a70c8c5b396d7239e234a485c54911933054464918319c623de67687358e6a0a1a464cbc52a4233b2407c5a3160115262a488f71216166c1cd8379216619ac56385b50e5228bc56b88c90646203c546891302fa2a8407994e2923b03040cd490b8a9223dc48e890a923f131c2688cda923b0e6c859891b8cd6244e1bc92a72ee60ccc486c19d29b63472485c3790322166c48584c709a2157c66d918b0f6a47dc4828c868a8706842a1490b86f206442cd855f0b7e21e443d9195232e28bc33588fd170e5164b098c25188e24263da91f7120b4a9c05581a110d5240636089c68a9323dc2a48ab50b3619ac5638a2f11864654a378b00909f131c427454983221524263855f0cd616942cd85bb10f6465c47e48479f1a211a2a4c1910a91211e8c58c7e8a93166c2d285bd10f6465c33588470a92166c47eca2f189d23e61b897e691ef2c340c8839b11e242cc2af85bf10f221f48ca87e32952324c1918b6911eb2924b4848f1898e33c2477c4c70ccd23ae8c18ca691cb0e646a648d380f2069473c484f89b633ba423ca2f17b1207605b811126a91f9e3948a4a8f2316bc3c8894c8fcb0e844798189022f045c0ce47d382fe05f402086e282170dfc0bf93ed02161b8caf88993273d1b8e1cf85dd012e0b5a352d4570e86274230ed4fd001e1c522dcc81d2a5916260b4869c8a874a9c4354531814634f2259c31b0dc503b607684b28a471b0432b44bfa9fa03e438a953710d602ac08c44b9a30e51ba259c06f0259120626286c52f1910c626297e087eb207c43c88c30752275c3b689e0878b0db4a2b91852fbd0d0e08096c285df0bbcb4942cd8c6a10dc1fe408f8ebe1e12001c0030862023c2a683c509020d0c3bc83872086531c35283af0e5a271448983150ab215845328a2b09de16c44318597059a0fd444690e102560cd21a1c003086229e4047854d068629943a085590b52244c1d7829f020e0d4c1a8838306fe542450580fd12d22714a5a83c90e52235452091970f110d0e00184310902023c2a685b10972219c505832f1226158418d8a2b065e16c443384ef0cd60d0ca9484b30a1a0cd495d90f4890310c4001848114f20e1c047854d075e244c2ac856114ca03d451544b9800610c4047854d0e721d0cbb8812b13d512060018431011e1dfc3d6829f122615642908a648793531405580810232234a1e3c177021a0a54007819b00da22321e1c5b102ba0632196c32d079907fe8ef8950823b0da4bef4081815602bc00e40038006023c2a68081023a157c49081ff2a2a13bc33592bb25c104768be808f0abe) (ReplayFast.packedGroup 6 0x1c65380a7096e21ec4248caf11de54b45f8867d0742286c396873102ca195a160c225058225ec08542c195ca0894003855f0d56286c1c28779194e16648c58c6902161bd411391f3073a475c021861928221c4c0b297448217042c5f84225800e0b043428cb719f21d245e28225097e23a667695211829089667182250d1652ec6764749a306028467188f718291a96056801c8d0b0b040038685032a32e426d86a517e2028425f88e9195e2e8465388d90d8a1a2c90546858d0a32e41c78749178e5aa44138857096e33944958007097e0b02342c0070f62250426d95d6847f1a140d4823e91d3067c474474992560284160c2c1196e1d24240866b18ae2f141b788f0925f13246764531816e030405f80df011614c2279c7b113150b064978481000e213c3d882c1298e19f425994bb16010d0e2798342925f001c2408cb909b62b943d8855f298e19f449f8d94924f1ec480248f199f2462467648e998d246e465747499a06213c4748481865a2c240c78cb6865b06540c88ae4859712cc56342c1997212cc58542a98e8631a2139c39d29a508de3a18b3a838316943a4410b91de32ba050c3a1044e0e0c497810b10d6067408c80a10315042e07c817c800f08dc155810b1976042c0e08bc906d608dc003947b19260e2c8e48c5b05fe1d0c1d3881f232a52d42d58cf0846f09cc0858cfb03822f240038cbb046e06541c796a9104e215c25b8ce711e216fc002971e846f042c0e08bc919760dac67d8195046e33f20e3c2cb11ad07060e0895f0216071c60c4237a31233c20e3d183065a339a0e0c10b000e33ec11b82a9038e0ddca70839911e25cac52793e319261d543a181c12159071e154810b19f6001c60c83770736293c9f1832b16d2324c62d85a5038d0aa60858cfb000e32ec0ca88f119e2168c1c7918319ce166492783690582316a11bd1830216339c11b948f0216339c1968c18846f33ec67e8cbb032a16642408cf0822f171c26f88be821708dc1558117000e08dc493810b0b5e0e840c58189017e531408c410b82160e3c15444c1860a469ca2c42a98b5e0e840c580bf0312046441584c1020605ec02280390ae6186c94b84e50e0e47fc1548cc52c26332a08bc007046e249c2d783a10316062449b8116927f1b14657410ba8f624fc6728c7f2392257c1c58c470216474a49fd47b127e584c260838b12be2e52260d1c912be13045c3493f99de321c34391c90716474c6274937995e257ca628ba12c26329a493c23711d6001a47ec5730b9523ae2d783af2a1223261a8960c8d4b32bca90873511d62e82260c93f176908de1398236838324bc0e042378d4a232411b800709820e3c67688fd178a584c671889fa98a0ebca848353015603f444f48fd92f60b04671893f18ad1a96464838f032a0db41d5866b0d49232611b8927000d1a962cd8821104e465c42b89ff11f908de4648237000e1a940ca859b06da5a4c413885713fe5e5c26884d719b6001466546a5846e0654352492f87063e52352c7af0d4909361bc824c924f32dc6578b531742584c65394c5239230cc2da8c69023621ac13d80fc849b57c4a93423797e208dc052c0a517e1070611386ff0e0a57d412685d5038124063da94c5275e02ac07c889f823221aa402c59b0b7a2014a6148198e862e52369c39b2165169e32783130eed15263a192e484ef1d0c63f4273853e001a112c4db2c49042e3438689176902e60d586df118e3ffa003c0b9161a152465d800704e608943698cfd071e042c2d383ab0636138c1d088230fc633c48df8c9304ee02bc37146d38172152465d8007161a042c1398cf12312169e1b59183179109de2d7929702f606242a680f32d0909ce0c782ab1975089611280b918322c3467880bd0da216ac0fb831b068247c2112c0b91976001c08580b9161a56b405b85a719fa16bc60c82250b9e33c425a84df0d9209cc66a4225ab5a02dc2d38cfd18321b1c13b822519e21b7c2648ffe821702e40038b0d19ce152465d832d1832063c4af88f31792042c67880b7014e316c25e830d0fad15261558006865b1cd467840b9800e0cb405c854915f2460c2d78aa1160254842d58ab5074223fc479866b017e02dc56392c116161adc2a68729061e51fc56b88d30bb915263698548878b0f1455a46d3ac262c022a4caa1078a257c55a43c58e6a2c02196c007065a0f1405c83a10b5e063c1d1866b105623cc0c49693016e02fc08888230fc6152435b831b0a9a055c079817b015e1b8c8f34549831e5a4c41287d50746152405188a08a93037c25a87ab00450cb62a483c501720cb4003469b8da6227c40c432d82160e842d781890222063cb498821104621248cb87e312021a6c493859d13aa0cb2493c18f063659a4662891b89ca1afa480c36d29ba462466d477b8b5647c2389c77b246506c60d8918c8a93001c4af83c58172001c38989271202152460685af09c6063cb4985ab104a1f5494b83c517c615c41cf8bfb031602dc490454989c6063c918881f104a208c8ca87d50fc6152494b8571125e02dc05e92b928be246a497d521031e246c66580f300f656cc0bd492b8dbe231c7e64927a3061c4a492ca7d2461248603d96329203240405c491b831e332c18d96349203231c36f818f1f991c4e00387130171000e0018e4e91a3000c9b048898006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53472446158baa4f52127d44d049d09462cd859915fd092e12886150495213e21784231d6d186630c90129063131c26b8c9c9033131c26d8cb28ccf116c01f84628a8f18d42a3425f89b6097a30cc40d1fed0f161e286670c3120262d2963e8ea3089c51e4749898e135c26d8cce8e6700fc939472f871a5c2238dc3350bf63f6a37ac38302f91a96316860710111a1633b809f08dd17ee35285fb0d091bae23397b28d4b17ec18d830f15791a165678315183d19ee26d84d119550c261848b368cdb0ee48c04659871e0f3232ac9310b7d18ee26d84c709a2337a30cd4a917b9179ea8889ef1ac643da25cc0a9097114c61d0875081c716fca8d80e289eb2fb44778ca4897f135c26384d1198512e6056815c8367089c0d94481807634f223dc01b09ea51420d9c38303650f16a548c66877302a4352432d84f62462156c0672e8508eea9485b123060e0c27792a72ee608ec156953902fa0ccc008835d00da165c2a5846f0bce177c3a942d5898e134457b42d18b361baa163d04314361aac3d842c18b620e840c581890246067214bc4c709a2329213fd30120f909a62d98d0884cb52a43a182ff28c5096e39a8b04849b2bfc39a8b0684871d6ca378b0484775dcc14a42378e864a7ca5442258da2096ca3741b791ae07141634161a48a5f02085c0e9288e286c2ec8a2c81730b54389816504c902c600380a506f60ebc05282ab000e1de41cd93af2a6e058405887b5017202ac0db837b0cd64a9c357808b0386042c0ce886b2a3e018c0378267242e511c31d8631076a086419b410b821606445508243156902e605c81b782c20294155918309d60aac33581b7122648120dbc237118e1b7c8544161800e02943da93af07360dec3bc97b70f4635646b483b72dc20ee404c935506ca0b4493f40b1814a08940588901125502c60528007044a0aac9d7823701621ed41db96e109d609349aa875502c249fc0db4225814a0aac11b82251f8908de427892f19f10896052866b000e54dc058822506f61abc0e187b501564ebc04592a70ef20e6c15584ed092a124c50d85070e5a24ac0ce886b2a3e018c038806f0eaa03a42308fd10c76196419b89b5046d089605880b9800e1de4052839b0f6a0dec1db95f326aa02644c9836505a20ed2058c0070ef202941cd93af0556460c27580b10142089c90282a1122502c605c8c1719de1cd467240a58162001c38a823b015636741128007016202940d483870fa61d5446386df2196152440c82a9031e45f4121d521160108ee00380b1044a02940d483870fa653f43c883b7118e1b7c9cf8f392b0a032c74e40a5800e02c41129183014a063c0d4917d078a2be2052c1a9014908e63d08a58844b001c0588791044908a61cf8284844b02c4003892b03530e8414240ed81da098a058c0b104fe1202085c8e9178902c60858cb7044a001c1148ced292e09a460a838f01622f14354866b18ae0da450d84bf0e422c24121830f237e207c410882523e2323c8ca87ff101a1f5436786cb296a1cec0d496cb047601d403d80790346334c5b3865f0e5d06a66478a1b0e4230540518d3d01e60a5ca71823903522d9c46881d120a109a63358c5706d212e2114c10b196e08940038ce319da1cd460a84bd0cd6315c1b4949704d22f14053830f2e7246fc8f88825191e1b043ea819f01be2c2405b95af045109a61d0838706d21aac37a82270f2a068c48c8721061e5ce413796f8845354345b3410b844a001c085832d032a08a48c184bf174232bca908bf08453001c1c394fd01f253fc38a8779194e32bc39a8bf101420e840cf95f301320d94a1f8203a086286c37b865682170894085820304520b0400384bf04d20e3c2d286a91436090c40f8825232a1f54bcd879d0d821a7ca54802508f612d426384d728ce332a23dc6a914361a7c01296dd097e12cc2df853115ae2bbc3b387632a1a138432a833b21c90b2e26385be8583001c10182250452042c1c3838f0d521de41d7826904860b0440f855f063612cc8ca959d098e135ca548581177a30346658c870d7a25e41cf826f045d08a68c18202816347b437a8619070a1aa48f98043044e02c41d094111232566c38d816504520082160cb0111de2ad2101c20304ff45f400342038406042c48f82c104d30e3c44287c304875aa41d6831b1541080e085838f0b4a0894003891f058221e48ca879d0d825e6c43f87d510f621243558a1b070a08c437287790efe090c37a822723e60e841b980432822186449e80a304d2566c1b282652e8a074c13f80b710d209dc01080db0e121664336867b09ce119c203847f08f65f6c2ff82031061090e48f82c1110a1f0c43f87d50486028c2598af9156a5a0458042c1896e16fc2af8af884875ce425983ad05960c64b158a8c8217090c00382c1097e042a160cca7000e0b0425b8879232a0e1caf89527295231a2160c0a10149090e1608ba115ca089400383870d0a5a542af8721195e131c47785bf17e221e443d887d232a20343f187bd295231a41d0824318660c543bb87730c8e1ce439980f31a7a028c05780ab0d5e1cb436d81a102ca2d140e981d1010209ec17a473386de0c54a71815b052e2d1403a81a30e5f074410c424387421c841c3877904861cbc39982752d3a18ec11581db034259ac17a82f72ebd1a161608ba1044a) (ReplayFast.packedGroup 6 0x56bc1db942b2d0a4d520d7d265105206ba288c0db0162064408285530f46260a082c191020911fe3a694b2820b036c058851109a216642d285530b7621e48ca945b10fa1f8c1bc8105251e0bdc0ad807900f611fca058f8d162e201459e447f89a216642d285530b7621e48ca945b10fa1ef443d91971092221c28e847f14c20f1223fc4d10aa616942cc897d16ca2c844a2874108d21a3c05387732c7211fc39286828a3b201428e8a6111f62dfa28ec8fb12f9056e524815a820b1344082866b0a39041626885990b4a154c2dd8879232a516c43f87d5020a2df4ad78b2d14c22fa2082c599020914762cc85a50aa616ec43c9195100a592c47d8b708a2313442d985110bd248141b989128a23036c05883c50b32169405885530b7621f43f18879232a2984288964b11ea2cb2288ca611f1a0e6c85982f70b32169405885530b7621f43de824b0e8223ec7e8963926f20b74323977326aa2c8cb469786897757c413343f590f24654b2543cfa9ba0cf4a49424186de524c1a38240869311a43629207235212ac28e83490f6d0f163aa8a6a84971564082c7412e75036e12580db020a08ec54e852115c20dac0ca838f0756207c8ca979b0e721de41e284ef29522b4c2d896890256165c05f80c1125607d42a541058496148406d8ae115fe06544b782d0811f0db41c785a52f7e162c1fa8821232a465c047979a81b712ec12580db020a0c6c11d83cf0a2219fa1e7c38f0326223c4a3881f232a52a42638c7c820b16cc29080db0326041425d8715079e576431d89268977148406d824b097504161e2839d0a42036c11d824b09760e1caf9822b0e26267436b86d5020a25aa33fc36b06d22e1225dc23b032616cc25d87ad071e157cbdf8947201e159c33f46b993f25f7a339c193128d036e0c880da87c301e432a40db84761484125855f078a036c63294a911b6215c14b85be81b7157cb448297016e02fc06085bf10f621fc8cb87d50ce232b40458d3d014602d406d83e100f6326a338d4f30cd630ba325c63b0bd118464ec887a8497134412545a38c222b8a17dc1951531092e2d883c505f654a411d824b032a0e840c585a3076e26144338611ac262baa2d1c86715310bee2cc82fb07620beca94823b049616644988a9685f754a4125859905f62b3c1c988e12b210bee125823b2a52184443189850b460bec402887929562b72308c599152e0e4c4a8424b89a2242c0c8824b0c76092c32588630ef208ec2d885b30f62410ca6386110d7219cc915464b849616cc2f4c7a92bb5092e2688599047654a41e285e910c6092c2d285bd10f621fc43e88490faa1ef4ad7859910c6029c3bc823b0b6213bc28885970bf60cd4233847f0cfa286c39087310e5a011c0b2855f127e1ddc3b98b37139e191c39f873b03a6087c34184812d5d17a611d85b10b3216942de887b232e219c49f8956849724fc5c74201a40a0ddc11389650496192c12783370d6a080433885e8933b0e7432b41d58dae07524cdc08b1a7926561ce92848e3f1c7c50d4991900a2e9447c8b80914b047c18892ce899f133c345949084d30e6413488a4931b1ca48104989adce52a24c2ca9f160e367c2c447978b4a24cc3cb4959822225624c1cd99201d0f162d88867078925fe4808ab892fb2c54a618b3492eb1a1c3458aa68d93157c2ad8aae89770dac1b68bba87f312ec3644237872608da0eec3f903b909e62ce827881eb159c07a436182c60d82159c38105650bee2cc8a7a80b7164417d400380b6000a218c5a3086117761cf85dc8bb718242ed495d8a2a257232cc1930cb125c611d80b092db0184b2d4969844e3a1a301c207145100d6301803492cb481411383772ce118161c986048dbb103436e42cf832a0b3a4a0c36b12c9000e31680028533360414c45878812161a1c2c3850d561e52488c38d07162f8225fc721122208f21e2c941097e0f124b3c59b12cd120e2cd836d0905259e1b68a809283259c0ca83c512d225bc11d85b112ce25c46018bb306360e34acf881f232a2504bcd856718fa1ce44b64971898e0f124b7c4c715ed25b609592fa92d7009450d496989a20f124b3c2970789078e0f180250dee286a4adc5bd110a1f0c397495798de530c5c7495580f619524a8c7432b21251e2af831b2f7124f605396808d931b244a343c5847624f4a9483c4928f1a2c3774941860a52a48c28940928705740c4494186d6231249ec19512791e761ca86d112661e7249fc55f038124f611d819115c22ab454c893786ea2b8a470c743159d1c9e5ba80a717d912ce3638cb2878b12cc2d283c511b6215c2df85bd096e1c9c2bf88e117d912ce49b857f0b3212cc47091bf17c112ce2598af6926f0e3c49b85a30796493c43c888506d646543e183ad28de2dca49bc3b1172624c63a188088387548457140478386011c0218d3c890300e4240492f985e1a445c0427d844e09f2495c56725f5150631a8540923f3b7c7d281331efd0fce31783f290d31d748b04589a9522b5213ec1d904fa0d92078cd1d03b203c20edc1db10d109f613e81db0b1124063628ab291ef176490e48f18ab6462a474d3630a1523462df951b01b521a63a782f082ab13bc0aa814d0119055601f803b0a19053603180672919049626384d11889006e0928a32801b006c00697510785052e7b7814b02aa)) (q (ReplayFast.packedGroup 6 0x19c20d1c2590d0e08041b694dd119622a440087d50d0e53c41bb88f309a602dc3798647014e22ecb4b894101ba0d1c0d181f905ee01d410f85e886ef1a1c291425984b22bf45528b13035219fc55c425986ee2b8454e8aff06d606a41428ab107120e7c12c83f915a50dde1bb8aeb12ea134ca5d8b0686ef0ddc54c81a9126e2ab21bbc1a906ee1af454943778d160dda1fcc81f060a17021bbc523071a0a1438a839f01460dac29194cb0ffe208445385c107f213d214dc77f0b450a662e4908884032a9454c9501153d06e657d81b905360e6c1008b110b3a1a741bb83b50d062adc1138b0308d212f40b48ad928b223544249197145e2b244b2893505311a761008b1115f61a74551429b83722bec1008b110b3a0a6c5738ad907162c443f3872685371a7414d8aa2840306e457d82010d5653f450d829b01d21d44353429b82d21a9a13cc5b112850806551877915f60e1c1db87152a6e5e4405a809916060dd455b83a1058221ac1b289e92bbd06e63778d0315f62c3c581829b162206e455b846906ee1cec547940b2e6e2b2410097350146232c42582788537340c3778afb16061cd455b8399044e246490294fd0536244a39dc64f23320dc4393c66b15911bbe5878afb15461a2c26980a716061b14a3e86ef068e0cf4b71471f95aa1d3458046d78e822ad2185c74116190c06185830124450c2e542830b15791b561aa822b2be51af639a8a9e8d4f1a0c55b469dac262c0a347c2f904e21af2341c735160519fe1ba8b0484b3200c8ca82230d8e0964a498a7715a65c3457c4671a8fa2bda325c469121d18ee883914b084a3b522f4d47d15150cb6113839d0659162ebbe8d151295148e5569501156513d656a830515c511fe19a908286671b1c480427d88d224a213bc5a315c10976bb9808b04b7526400e424192be096c55c41af8e8a287a0adc5530b4a0e4c3a6847f0afa497a05cc19102b602e40d785b30f62157c4c1415b8322036c08280b902b60f146728c7f19b6131436291b911ae205463f839304ee24fc2bf91bb0cd602dc623895926a9056e0c8827d0aa60e6c0d7837b01720414a9b863b0b7e21e443e91950fc609043ad866b254e056c3a0825c82b72984199815b0182547a120c553073618ec2df887d0fc653f4079837b19be1d044778c090cd64a9cb48825d03662d720d7c191035d074e3a08796835f02e42d9864a82b72f5459480790622056a05cc19103a6226c08280db035e02c42a980b9048219ac68d958f0226308a120c57d0af611fc63240b983a6036c0d780b12b4219ac44d8553020a30bc3a08315048213d43b987210172410a27ac8bd10ae0a5ca3c40b991362e743358c2f062a286c33e86a30dee1c0402384f501722fb227ac7410b020e54b25822311aa235c11e88b884bb0e1c3bc8715076e57cc7e8818501320972120c24109e912ee32387010e3d074e0c880db020a06bc2cd8ce703a612ec656447fa8b6044c23f44bb9a3619ac62641d3835e166c08280db19ce0de49d787b5254e0104670895d0e8232147e888ef18164a3c16e886a835f064425d81d3035e09f20e9c10501b6074c291851110f24654a2d889b045a31920e9c10501b6162c288887910fa46543de945b03a6226c63241d3820a036c2c58553113630bc3a083152c962204b1c877317da1b04323872102d2286c5ce86a3008e02e605c97cb2d762d0205cc169008e226c1cf83870ef20cec05c81d503a2074c115821901164bcc69e458b9136329a25dc4bb020a036c0c981af011e339a25dc1910976041406d85230a2221ec8cb858b0ce232b22c5c0db1f1a0f12291cca70abe211a25dc19101b60414291851110f24654a2d858b185e308c1bc87412c9622047e88bd50d8205a494782db0975162e06d81050a46144443c919528b6162c47d8c848b17041406d85230a2221f43f1855311f60c54656815b14c201e45af45238b4a339c62384358abe10d21d2c36b071a0e920b4c39f0706089c0b4451d834214c2288c5a112450ace190966a84fb036c058422d84ea043cae896a706420aca0abc0f3021a04040ab81110a61078e115899483ab07441c38e8704ce075411681e2836706cc0ce896884831aac13e4105820a064c1d1859901b613440528741101106be2a9874111cd041633581af0a3a036c08280a50aa616942d987b1048206444c142418aa6064426884b71322162c43c887b19822e9c8ca87ff014e1a2c12041af8cd6036c08280a5032212dc43c91950a3a06bc28883a10a462202288c191096e21e48ca8511032212dc43e87bd10f61ffc43c91950aa61d04b259493062a1c9c5ba8347067a1dcc3909627143506be0c884d10dca154c2d987ad035d162e5c09251187105a613e87130d4e05a40b2964084fb089c1cf838323e63604054827d06ca098c060869c8a3b04142d9851d0f62036c05281910aa6162c69982c68b1714742d984d1032217a228ec1050b66147416380db032202942a994fd0a0e3f1a28ec1050b661eb406d80a50aa613442d981910dca06ba288d64b17a106be80790050af210ec223845508a6101c7fb8fed1cee404c311807926a64c6a082c0db0b6602c42a981050322134425b887f10fa1f543f18511275e1c5407984eb1ff215e42838505080e19ac50d90011fc609248149587006e20dc3dc81af0462) (q (ReplayFast.packedGroup 6 0x3f4cb3e828f032a21644618b48835f1df4a90951d032a32d40d78c668efb14542a4819517ee06bc5ee419f8b661df48be829f0d761ebc27588e7033e2ee45d284d1032a40120cfc6bb11ce067c268900522b606543488cc0833f19ac625819f1955239e26d900522b606544738b9d0d0e2e9a473c4db22b61a2c26d900522b606543448cac8efb16cc8be83af2a12041c3d4835306a203f41e4857509da1df2470c369231108de17f8271046d080e101964a898b154426248cf8cd64b540ca89a0845754a4058420393b223520cfc1951a3503e644f83a10ef253f40cf838701f257cc1158365287e080c085411da8b6461408e41af8aa206ba3cbd5290149131626286c50f2d06be17f81ae91971a2c52a8996918b157c2a88ae48e7716dc43d919703821cea426c195167d071e0e3945a854b21e443d9195232e2134a2d82a515b9230e93697a6917701a4b5e48b9908e1d54b3d8ad6914f5ad4153960e913b211c058458baefa162c68a89fd1a19223e276930290c703b41b24851a36a4da2427c41522650d8e13382630c620d8a426d45b152d212e32b87ac908f14541e2435f896a495c3a440ed86be03b2415c5ff0cde227434948178b42136c499963a902b131c583480f95d22a644c08aea901302e457c480181722b923c8c5b32c591df63a490ae8e4f5edc05c45d38b321a72039c4c717dd007e00f80730ba6472414f8bd0813b5d4404e46db8aa207022e9c5d30cd601cc55481910a4202c43da8bd70aa6056c05184c7179e1b6c5308b228ba701cc00f866b17a1092e2f096fa80e7092c5a980728497092c14f8072849719ac00f8b812a4230c20b0c7fb0ba501ce335801f00e608ec058824b02c22b2c8c185510e82136c3638ac30b321e5a125c5a102c22afc44d91830aa2592c561825111b61344a404161a30602e2039c66b04960644039866b0e4e1df429080b10d7a0584b25477d8cd6007c61840738cd6007c039889b0ef901ce33580730322092e54a9521158901ce00f866b0efa1484058824b159a15443a080728497007c335877d0a4202c43c8859b04951df63be8abe8d7b136c35e47f1997a5f3a3f3c8510f733eac9aa47b789ae131c61e47918e4e31523bec72718611dde3488c9a813b027400e474b996632d44c08b9e89671b4425942a98e820aa239fc857109a464c2db473b92ae3192398c5a501b62b84052859909a21544499964a8e4f0644477422f8b2a08ba152c2a515b51bcea2d8ace83a715440e946ef8326259a358cc4d020a2b322a4c7550a923f4233fc55f0aa22ad22fec431152517de33e85f687970c144c4422d8b42203a00fc3cb045a06541c7801f2d522dc44b88a0711b6215c2fe9478803f0f2c11681950746207c413919510ae281cbcd94a9014a1ce45e785b102565dc4495854d003e2f4a116c3cb045a19fa353c4db0d6108b6a7f8195045a0c6c2af890b0d4e1fc4358c4c7182108b60ca8ab3237e08b455546a781721aa4b6e467f879647240ca869b15761a9c60943cb87960e1c1d7866b074619fc35880a48d7b131c62946b1832a5684358467f8cd60f2c06d867f032a1ac418d890b0fe2135c2638c5301ee30f2358c8ef158919fe2af855b158a2b043be80f715950f2e3358195079622143e192310cfd0f2e33581950796166c33f43cb832a0f2c0478c548d5b5eb443c9195140d1a9e263890a8d3b5eb4b9188788d37166c0474683898e566233fc8ef18a917f62638bd68bdf16941c5836d0b3654ecb7f85ef23e217f440f88270cde465442b979b07961c443a5869a8ce3157400f464b8e521dcc45a88b71016465c9e8429384e20dbc410864b101a0a4a325c81f1042205c8cb96c68c731b2c36787d8837b4b4c0de45e981e605ea27ac5a309e905ce28481728b833abc7ee81431ee5168e2d1884f0c75168e20e842908563aea291ced52e0e105c76244f5af523b4a25cc04907c90fe69d48216872318e401043898d621cc450d40ff81fe53f21bbc0252d290d1e3ae9034867f18ccab3427f84fe4202164c559048109f63aa966f1fa106f696281bd093d011e1c394cf008d09063a094632c9506e636390cc834706e415581a283f31d040fc41a38372068c1208ae104fa2a643c8827684fb2b8c39a895f155909060d181b904821e4457f836d071e09f457c952915a60c141d3881f232a516457b427d86da19aca148ac2848309f4335836d071e090446188cf232a1f0ca4980a52a5217ec1d3429b89de15942d7882b11e602fc160808b2c3a2282120c59d145e0904562895f0e6a2aa213ec66b0b5e09f4a9493970aca13bc2fd84e5129a2c1c07d8acd15ba16ac39a859704e22aec302882b11e602fc0fa427d814a1e444a48acc84831674a618a2f152907e63a18ad6834706e40d181f915fa2b844af83830fa62ac4488820115a507e60dc81f915d22b8c39a86c50b562ab447980b704fa5cc41c987bf159e2364a948881014907e60dc81a304820cfc16483a1073e1b7c55981f91556460436280b7273e12e414d80a4867f0e3410082c9073e1cd456a42c98b5e24b416b429b8a2a1d1412cc75521950806182839111ba1f0c46c91ab11ae20543a188c506820cfcb4586ad059107e6559838f0c95068e0dc825903462bf455296131609068e12c81a315320a6c57041a384b2068c54e8689071e) (ReplayFast.packedGroup 6 0x547c05b86a72a3901ce039822f003e036c1c78019047a09062638435182508f600f83690ce6036a117c073047a036a039c22f0f22036c05c812f0032007c3bc83872d2a02940398659104e215c16a80f70d920b2c5fc40738b621c842d280db0032007c0398bef062a157c13285bf17ba21e443e96890256221c3de80b70ee61ce4277922b0dd6152a117c0db0032007c2d08553045e0904186838f0cb2120c41386831825090606d822f047b007c00c843517ed08be3c880db0172007c1c396950e42346c00f801901b6154c03994cd0b7d036e00c823d0e4e2ad42908019047a1c9c1178ab9155a0e3c55a80db156625c42638a932d520b444138abb10ae03dc36485be845f007c00c823d0e4e08ba11ec515047a0b3c1208019003e226c2d142cf847a0de428a8019003e0a0c2d986df048225fc4a78fff09d613b48c187b523ee101c1ef93af254e2a4c2fe804701561f9c04095d91fd63ecc73a804d202a18040d2834484830064a738548847b145400c801f100215d2117cab311c22ab20dccbf50d8a2fba0c9c5a5059d00660dc81930736006405c801f0a42460c05896050aa60bac47780b9072a0fd416a85110b02166c5e18cd10446592c308897911aa19f411e41b98b6606e43d496d1032506e600c81930172148405885532306007cb2588db10ae16fc1208952832700642af88ef00320e542d2801f037215f405889710b6208bc32c8193119e207c4138bc30b02465442b868f0f360b54646873919a204ac495457d9a3608be4778435196906e60dc88ef003202e41ca85a5003e1de41c386a9122a5a54390822f016225c42d884ef01ee48ac235846d004a05742be83690cb2493440f88270b02465442b879b05aa16fc39c8ba9096a5dc42a5868f2a32141c1fd8c73003602022bec8ef0032007c64e883104ca01ec633970d0ca908be00c80b903720e1cb4a87210c22007a0dcc01f0b4a23bc00c857d05aa1b7c05c85b3045e154c0588971029a1ebc3a590cd06d219640dc88ad104233dcb5a91970b365842117c01f0b4a23bc00c857d017216ec2df85810b36136c40c8cf70cb21de41c393a710422f04117868f073e322a2bec879110a46543e1875b0cb232ca1d8c3150591006600f88ef0afa148405885d3076216e41d8852101625edc00c82428ba715f429080b111de0e5414f85d315ed15f647783950b4a007c2be83b115c61cbc40f91950f361ce4350869b160d1a861d8801f0ef2162468d80b10b6248acb44812b08da030c03695348afb23bc2d2801f100215f41478af70b32256a00cc94f003105362d885b30ef248ac3d8846d2086531c35084871a7a5d04283814d01151a0e42b8682886b166c2d28434897f00dc41542418446154c1ca964b062a1a7446a82410b0212fa167c38f059d13ce2d984f2859f0da416746ef8dde3152400cb5300091ffe0c88aea8f3b0d549cd467581722b8447c8aea86bf03044cd422f92a61d241ef84b50d4e0e34bae826f06ca08bc1af86750931013e1a68ae10aa2013a2d3c7210b4d1df606d823b000914762638672886300143358acd152a2b2c2188ac484f709ec28e473f8b36041a39dcaa706f20a0c8e7976f15211c9e4b88004899f168426745fd800a2ae455d85fd15651ab6040817e8d1713842bc41bba5a606ec0bd4671a3fe395403681848afb2b8c0828ca483270c340c9838d0905131628a84c48a4b15f446b88db0f8a1cfc40e85248c230c5412045b78b6e2a622dcc8fb160d0b8606d80b916160b8447c8b0c8b6f346c55045a3956a23ec55d4575956a346c55644cf89522c4a1e4c0b92596036c9e783c8898b2acc36b84c488fb1ec419a85fb0e825b7a1e4c39501b602e411685b710f246543ce93db0f350ec68c18004838f1d340e3434d81b62002175c12f0e4d0b8606d880885ab064433842978a9a168a147c2d50345094612881a2847f007c5ed410588e2041205cc12f017107fe36282ea81c706941899038809f13442df887f115221ec42487ff014e1a2c267847d2a3a038c11f95d5009e0d120dec2e104d906be1828c2a833f07fc1c597b480fb0694189807c82e3074413541258cd64b545c58b8d0b360b3a08ecd1b0149046e61688f1183d041e30885bc81fb1a442dc94c2800b0a7c002832f0149001608e9509000a5b841d7835301fa0d44083829f22fa14542d981250f5a067c0d7811b2a4e5974435817125e601142ba84e723fe40146d08195173506be8be829f000a0474092819f0b661eb428a87550aa21d048b891630aea139a092c29f0cd62e145c08599032a1ab208ec29f22fa16cc00287ad2a125b841d7835301fa0d4408385150cd604940cf811d0236549cb2e886b02e24bccba68045008615d427391ff200a40a46d081a51099067e26384d1052e15443a0830f143e338208ec66b024a168408e967f0aa21cea08ec19507620474168859919090496092819f185e30c4b098c38833f06541d882d10b3231320b8c34d030900161d7835301fa54240518351020e0a7c8be819f0cd616cca62889f000a02ac04083c90f5a581408c801f0a9a061405b806100d605c417b81af051e0c9c0de8fd32cfa065458c428f8a2a1d543a08a1f1fa206545d341af8b661eb4147877d035e548426b883119a20654bdf428f82e20bdc33582f5064e1ce40de8f71206e)))) (q (q (ReplayFast.packedGroup 6 0x14542bc83e91dd24e7489e4105809e5b6405c408f811e10d4027408f8032013c05c808f021228542d285b30f5a0c542af83a1196a131c2df887910fa465444387e3295231bc0828cbb2d1216c405b80c102ae0f84b07801b169203ec04081d12456060423383552e2e12ba082c04f0abe131c2df887d0f7a1f8c43c9195062a1b9405c812f020a14543a0885311021dd4392872b0d821b2c36786470c721e1444988970d2605c40d985e9062a58d44148652836712543854171817204bc2d9915b0d1645a2084c019009e02e4047897b0dca19ac0978105070e1aa4b4a80470d5e1cb40b2855f29fa141c29f8fb1201212fc80541078abe1d043b988b5117a46544058857110214442df84a303d5023e2d2804f011e01cc6608c6f09b6056c17e8271016213bc65a86c52372271c46c88db0b6215fc3df8857095616fc1f3854d0c09023e02780b90032023c058881900e65a2405b80c1017e022cb078ca30aba2552047c04f0aa601f466084db0b7e21e48ca8741240e32d203ec04f0aa616cc3d8898280e7013c05c85b30f6220644c5404f809e0904335807d159a166c039808f157d01ce03e82410cd601cc2638ac480e7090403e866b00e62af41c9804f159a166c4a84073848219ac03e801900e6036c561407380e6006402782410cd601f456685a509a2201454a810902d22af203ec1070d36041c03e8241009e2b741b486b8820f01f408384c702e209042da8ad4820f041c0b8c04f04822bac027807d108e0772084c39300e6013c120801912e225ec3a682512b2101f603e81090d360e3c02785a504822a9cb54881f104e465442b94b5102a013c39c85bf0a9a05c44f9800682e3013c1208515061504260278171000e14841208109098e2b8a084c109020f166c2d2810682e323ec084c07d009e090457581dd0482013c40a8241009e0de42a887410cd616fc43e87bd0da629847e882f7239e2a4416d87750c8e49a203ec01902d201ce02782410032095403e8073021206cc17c81711626245c2f741b395ba0bbc56d4073809e01cc21882410366253c02782411626166c03985a5101e01f42de82a503b906ce039807d0b4a090426d81b30b36260454b89c70d8a2a7a0d9c241009e01f426d81b30b4a01cc4078aa715ba0dbc13881bd03bb148400341bd80fa09040278add07261694039880f06f200641cc866b054a1d34a2d854f0b7a16fc46a8af50b0215341a7886706863f44110858f0eb106ce2d282e10b4a09442de8879232a516c56e88f915a501f6027824100fa04240b8869b162505c61208369009e46241778b06821319ac56682ef159501f60278073086209044a7807c81b70de4484407d848216940278073101e16cc3d4873f06f25c4c39d4073a306013c2d282410cd6094496585bd10f6465c03e810900e501f6027824104a2169496585bd10f6465c43c91950efa02c4335807d0d622b2c1e78ac280fb16cc02787a90efa02c412092cb04a2169426796d10ce901ce3588acb1afa2b0a027c5a5048219ac00c804f00e61acc03e80db103e209c8ca8857296a1ce43a080b1122a162426385bf0a9a5dc42a2819d2d92057203ec01900e61acc02782410cd601f406d881f02e2465426384d70366281c05841b381ee2bb206dc38f01b505c61c3807300fa5a5400c86af0e5a059434f80250d52013c2d28241103e209c8ca8857296a16fc39c854d02e227cc5774171ac1207741a1808081b75aa406d83aa80fb09044a7804f074613cc039c04f04821df4058838f0cd6346c34e85991585013e1c382410cd6013c03997b72d2a2afc390807d159e09942a8855b036602c203ec04f00e65edc1208ae3098e0e1cb4a80190d6605c4058807d0ab606ce07b8ade80fb0064120804f00e61accbdb83872d2a2b8c263817101625a2405f812b0b6219ac55f8a99008e29642df887f10fa1ff43de81b3150e069403e902909c22b7a0d9c721008e07440d987390ee61dc417b864704d506ce0e8839d05ea0bc413d82f7090212ec10c41718e4219ac55f80190aa21d04a3c887d0f7a1dcc3b882f70626191c0b88a8680e7013c03996eb003101ce1208ae109a216643be80b1036619ac02783870032074c3608073133a0062027c241009e06f4574822f048208ca117c38700321ed4a9b8904837b06f426d8019009e1acc120866b045e08ce29088b8845f011c2d285b3157e2b3c54c87b10bf60cd41b794c71bb640e4877881b092a08cc78841bd8032013c0de93af0f6a54dc05581a1020221aa0dec04f09b613ca027c5a5048219ac3be92cb0162013c5658ac30b3212dc43c887b232a221c1a48ac483671bcc1178ae0809f1df4058824125960e1c3bc801903660e740278afd15d21d042cc81d305d61b0436a83b7037a3f420d9c77d048222e2027c77d0162090496583870ef200641ce81b3009e1b541db836526aa0b8c535404f8efa090402785b68367090400c832d03660bac16794af28f10bae19687792a6e0df443542cf8b662a1c2a885a7058d090600c823d81420012117d245096d036e1b48a9480e71aac1c282272e8a5bca00cc22f01b6006400f824101b602e400f807306f24a9c3da80810a4200642a4951f016e08bc05885530146234403c8a61086a2cb2117c0db00e61484058855301720de495387b50102028c00c82eb0a92) (ReplayFast.packedGroup 6 0x1407e410192920a7c06dc00501b503f664487351901036eb5280052306036a076c0051a05036e6548735196101fe203807e818f0014b37408f84425d6203ec7bb1fa1007e00280c6803332c4002c019032a20040028019003e01f40c8859b0efe023c33580ed0a42001c5628551098e070406d8abc81db0de494782f70efe148400387410aa2287a047c2690b361dfc3be800701da0a3c047837302d21b6c55e408f8cd62a545618ac5014e03f203ec01903222004002866b157e01f405895290b6a2b3a03ec8010cd62afc57184c70b4a1354002401f9002001404780190322166c3bf801f0a42001c116810100fa2aca080c01f0efe1484101800681db166c3bf877d000e08b414784a8811f2004047801903222ab203ec4c7095100160028019032203b440087ff06f201f455d928f0cd64a9c43393af159a163c086886b033a044411b8add02d2036c36a899881db226c4008387003254dc0c8808f155a0b04058866b157e03b4b4a89030aa21c842a18265159d03b600c94fd100206440478aad01d22b8c2639537058202c41d083870e2a1de457085992be21b540c2836513260b7cb8e81d281d30e140b480e90ea1023e400801903221cc400c88010322460c0e182fa800b001400c819110021ffc1bc807d157616cc472407d8032064403e9183154e5484583407d803206441264005800a0a7c00c807d0a4202c438a808f01560e64a9b94fd06f616cc95386af0116036c0ce886b01721d543a0958500de1eec27695d90926286c283872d06c61182047c07d0732023c33580192a6e53f438a837b0ef216cc3be95f12dc25e4436a80b106ca042cb8c966110d613ac17187410f7501f604780192a6e53f438a81910b4a01f4055839b0a421f9caf280b1129e022c05c80ed157225fc55986d7098a481c33f852481db00640c880ed160a548455240ed8032064412188d91152253ca7e85b30d8e097c378867d0c8e286c283850908c2223a05cc06d00e24d5203ec0190322007c047871506f61de42d9877d259657ccaf8809907364d541b286df09d6577c171826f00fa25fc36b915c80fb16cc275801903224b2c12188d500fa0e5436392b11c125d7454f408faa6e53f438a837b0ef2023c1cc8227240a4834150890d0771023e11d80b10032460c0c886df011e2ae455885990989023e2d984eb00320644965893900fb2bf42cc83c8800b00640c885a50e2a54dc0028ae900fa02c41a6823b0b620b0405582fb155a05743638223030e02dc0fb407d803206440028ae909b61c5405183872a6e16cc28a807d0cd60bec0478aad15c61b1405c8ae10156150c23e40b98b32232a047c0190322001457485b30dc2097a03ec51500320e1ca9b94fd0e2a1de40c8918315c2166403e8aad0742089c3a8920d07720674435951f01d901f628a88c5102d00162d98005230619ec11e86df09d642a4039c4b3037101661a88188809f214c45a88b7232a2034a60879a803301f4027866b003202e4039897b011e013c2af8387009e02e403996950e42245403e838f003225ec48180590cd60f2c08280b10b6203dc0ae85310f6e0404339801b06d62dfa082c04f2b4201f2047d2d5071e169402c851d0ddd01f6027855f009e02e400c807312f60164335807d016214845c08c31098e16fc43c887b10fe46548cb87d5011e30e42cd97a70e425ad46168921016e5a2408d408f8b621484481891502ba52a42988c1f0202006a03ec04f0172006428a807d01b60f1203ec04f0cd60164039807d1862131c09785b30f5a0414616807b021101f6027815b0a2a02e400c807312f6240c02c866b025e0e1cbdb9695008e24546188c1f0e42068408382f7063a047c0e883f92a0901ce027855f00e60e8c02780b9011e049403e814d016101f6039808f00fa04961c785a500b219ac09296a92f7e209c23c8c6080fb01cc1d1807c811f01cc1c78059009e19ac05c801912e21acc0ad808f18520bbc615408faee6006402780b92b6a04040ce89030116089c1d080590cd6076435e826d0b7e1b044de887880e7013c2af85a500b219ac04789710162148461b8b81130201cc61c408f80b2013c33580b90032023c35e85bf10fa1f8c0ab408f809e056c2d280590cd630dc60f808f1702260403e8c38811f013c3358059186e136c2df8879232a006405c89030b661acc05995b52ee630e408081a1186214c48d4858d067a17dc24e4059809e02e400c808f061a240c2d2838f0cb2207c4108827232a465c42b94b50e7201642cd84832c6214442a6872101625dc427781290116143a02cc08f009e1964413885705aa169440f9195296a1ce400c80b9120605e468d80b100b233442af82ca82f3013c2af808f009e196441388570b7e12d40bc80b90b4a208c3de830d06d247c436086a914b212ec3844179811e013c05c80190302169432c881f104e465442b94b50e7206cc481817905aa01643a482d119b101662d88059125505e600c804f0172240c04785a50cb2207c8ca94b50e72209c42b96e902f20b540c9854d0b365dc402c8cd08367060404783a3009e02e400c85b30ef224541d085b124561ec423694c70786123c1af4181811e346c0584171870e0dda0abc379275e1b4c8fb92a701e60bdcb42886a811f055c04785211139055e00c804f0172036c04741098b66)) (q (ReplayFast.packedGroup 6 0x3cc078834f05b60d3406f827a81e303c411f8349068a0dbc2ac8741062a1ca402740f1aa42074c11b81c301bf1ca41d840ad855602b48c180f101be08cc0f9952104d1037e15580b101f203f49aa80b7073606242cf80ad230603c400281490f6a025c061806b0782028c9d780f3056e057c16d8277069a0604264839503ee089446a88d9291207fc1a0834b101a1f542fa862501be03740a788cd0521057e07e9355073606243da809701e2030c03583c10f720aac00280ad2306167c05b80b1051207ac95f84c9068a011c3a092110c8e193c1268323043505261a48289069d03c607e935506f22472056c0fd26aa1ed404b93af00820de4af880ad033a089c07840ad85560de49aa95f10f6a5d4405640fd816203e41cd8379024e03f49a0858f0f6a4ebc02081a101320d949e283b4820717040818e73028a392a081c149029e3d9207ec127041d00469d782ab0da6040c38380e72b0a5a843da815f2bbe283c93f806f2b0a0aac1bc80b12be603f400887b50b1e0bdc088839b06f25c0c1378365048a08640d5c66b066d057e8c1849309c215e42c581af036654840de41038f521b7c00294fd0c3a54dc27580e702be547c12c407dab0a0aac06387b5001e1d5403e839b06f20ed40378d1d07360aac19b88bb04c61bfc33c81030db2011cbf2401187364d04008818881e30e6c0789341031200449d740f187360de42c7920d275d02b605980a9073602b413c80b101f20de41dc96630b1e13ac0d583cb044e0304078886310d50f2e36f8005215106ae0d58233097a0762187c3db07960534187866b05a10f6e1e582ef07b62d4c0ee826b2a4200621edc3cb05de34b407c82f0879f088c310801887970c6c18a83c98cd60b2a1a9c3532ca50f16103941e8787108c1ed8649065d0df650d838727a61c52152c2a506fa31841e18907186d0f0e1d1837d18c20a940a68acb031e0f1462c83c30ac203d462043c5829a2b2c0c782a506fa31844ae822918510f0ea9485650e350df60a68acb054a0aac61b831b06da0df462c838f297223740c795c6875f1f1446b945a86fb0a94a2a877f054a0aac3d54005800a591a0d1c005034509f6002827c86b300141ac437b800a216a1bbc00527410d8e00288ae86bf0014647434f800a2a8a1a6c00516f50d260028ab6868b001460e4343800a33aa19ec00519b90cbe0028562865b00145f2432b800a309a189c00519010c2e0028c7685ff001463542fb800a325a17ac00519a50bc60028cb685df001457342eb800a32fa171c00519510b860028c9e85b700145c442d5800a3122168c00515910b3e0028c568597001461a42a5800a3172150c00518bd0a7e0028b08852f001456c4293800a2c42147c00515e10a1e0028b9684f700145e64277800a2efa136c005176d09ae0028ba284d300145e54265800a2a3a12fc00516cd09460028b32849b00145954243800a2d1a120c00516d908f60028b5a8477001426e4237800a33d2119c00519e508be0028c88845b00145b14221800a301a101c005182907ce0028c1a83d7001460741dd800a2fca0ecc00519d1074e0028b028387001462841c1800a335a0dec005199906e60028c3e836700145fe41af800a2eb20cfc0f90161065622f85c908c1064e05f85dc823304cc7b34107800a32fc94b81190012064c0bd80ad015e00e40828ba7020e09dc14d8005196a32b425e8cbf197615c465191ff07d201ec7624193821a04660028cbf02324e5c65d4119800a046465f92970b5e23f433584fb15d630e40c8839f13ba31ba0c8c5af05ae54e415c4119800a32fc2d7817b27da05f43718c3906a24ae46378189012e04640ae8aeb13ba32ea07ec00501fa2f920c0c005178a58ec5bd417980da4f0a083c0f901625494083952282bf020400e879d02fd056e04d80b482af00145d196bf197d053607c832f016104a627a8297025218ec2109112825310b4bc24125800a2e8c4038c3482170014bb34103800a07ca080c369033d03e68e480f90556040444f810b01f2040428a812502ae056c09492d70b5205e41d088f3029a1d0408194b502f623549798045232e0604338857302be144c2c5872117061e2461d41818aee1b0a0bcd47b035e535a0adc157021604a461c8c2f1862584c5c0415781f2257c080414d8b5e1f92085c10b055603e2085c949020203e4092810b0e8214543aa814d113e0ebc1a885732a122d4c08085152f2216bc47981892b56057c94b819d12364bcc72a8705008a162c86387771735053608080f9021604a4637827105fe16bc1d088e3031104a608081a901f1049607c81010352161208fc38b0235042ea3d80f98216040400280a1113e03e45c48c4918a2584c62f410b853e042a08dc371074e27042c0829282172524002810b020202845d1811b113e32a208dc0052b95007e3d9801e8217001408080a101f2252465f410191d6040408591c9047d042e14f85150202046c3aa80c702161dfc092410b8202046c28a8395018e047c1cd832b000a16a462880bd0215047e28a810102361d54063811f29fe04963d690d0823f00148be8c5e82370014a9391c3016e167c8e48c510e820e54085c6d10f3e23648d587bf258e0a1cbbb8b88820323ac0804109a73e0624083c3512be104162d7817b119205f2080c00502020a7c4a48bf281fb) (q (ReplayFast.packedGroup 6 0xc3c8e580bb1ab5046e08d80d92a520e3c1d1866b014a0534a4991cb04ee23743e987c306ce0e9a13ec18f0345046e335814d0236063c5604277831e0a3a08dc38b060a063c0d18af523061ca408d8a9a84a32e6c5c18d1b175508bea4288ac810b021483a907320e2102406c420f841e0c5c18882ca841f090c1868250838f1d0c06c41638b521d0418d80f081b303640088c6281b30e3c0b18c7b038e083c18585af06da0e8c06c8d5b0752207c8ca949318ea159415740d98b5e036410141c782c631ec10783a318e20e3c0e3859d06da0ea4410866b232e28bc610416382c6083e0c7814d15a1058e18581631722521463c838f041e0eb440f9195235231ca107c3a3038f05346ad41639fa60c2c3d08c7923fa31ca037c14d247e058c10781c705b201bc1178ca105821d1c71d420f82c648fc10791a303ed09c6bf483e4841f0b640e2811100224a5c14782e10cd6063c107422f838e190c32085b12721058e10381630126058c91c923f0cce0f12107c30b05c20b140dc41c79162071a101c75529163f420e3d23f041e118c10182d9038a044417b929705ea071c185420f85b2058c10396f50c79080e91f82d9080e07dc103836083ff07fc0a6834883ff0dc418a801103ba063cb9c8d1b103e20841018887232e16c42778a2f03d615fc2bd96c501e20cb439c9689025602dc495854b03660f9c26184ac836f05ec0be964f00c24ae206cc56d055d023e10d808f01b205340d197b705de460c1b19537069e0daca6b829f058202e2080c1a32f6e0bbc16882970d52286c390969b0201042e0de82e12d8a0c2a06cc08f029a0a4a047c2770022086c15080d9011e063c13e408f825e0d8c1c286ab070e0bfc3a1808f044e0e8433596f3066a566c3c3408f85fe1d0c0ee8019041e188404782e281b3086c06c83c90506011c17f82fd04d60e1c0978335021607740db812f024a090c79680790182598473d410b85fe1d0c1e740d983fe0c340c7866b025e086c19a810b01b20edc79340d9831e0e3c1e688250faa207c40883872d2a1c8408080f31a7a028c06c81330e8621d2085c18f071e0f3441287d5061a19ac085821b050e535c1af822f12420c2cae480f7062507fe0c7866b05b60cac1819705103e4654a9b81fe836f09c417e866b008e04bc00c89dd0b56029414480c107261d0c19a879b036e09e2178c0e929f90b4e39a801884fb0e14a7e871504fa141c1e342a184ee004415042ab803202f40ee41ff84fa0b040ff81c285430a8413e80a5031e0bfc33589dd05950a8605b953705290a46135801905c60dd40ee42898b62341213cc215042e1204521427780220bec1758303031e19ac1508369046e16ac175874301e1096e04f935e8437004407640e3829a007c177821b2a520bc400c83a102d215640ab80e304b60b842bc867107d21eb489e425b83a2240c270865f0106086471d82490e19020e04180870116068412d40e3843605a4165826b0376090c19d87ad01c5086e165821b05de0bfc4ee82f084370b04005800911425dcc0578156841f006439a81dc83ff51bc8df832c83ef07dc10781ff04363b1a137d1b523b509a609c8e4a84c74f7c816424b84964c52120c24104c65f0c5af42638d121a1c58e424182be2c7c3488b6e83830bac0a68293031e19ac150830d06d2007c1208269075a09bc11b8263104a02dc3ea89210382197c3d6870a848319ac0a682eb0526063c13b827b05420c34120833b00f2069473393f91f5d09de15082eb05260c341b4881305d609a4ba2426faa1a09a6360877b046d098e25a866b05420c34ba2950d04f602dc3e087d700f6029c0e084e10685012602484f084b318a49ba424d828604e47b042479c9a04c472f4049877e01248ce4245a1aa43742078ea8847b0c0c186832a84670e3c1ca81dc845b0a3c0dc830d05c108967d48eef02663e0a10dc20f08263b82107c1f703fe10a42088ec883ff10b4215884e83ef148cb83842f083244b20f9c4432739076618d8308839f0c049688abe830306042f389ef131d06be7c38e7302663d920cec571244d06062f381810842102476441819d76105487d415f82be0044655415f82be33940a681a3031e56820afc14d0346063c0ec838f0cd60a6c1528c09079a207c8ca946f19bd03f63f98a0881e30e3c3f640b3862a02ca06fc6df115a3f32063c38d040102ce2d487410ab2192a056c5d52d650046290801080fb3ff40688f1680230aac05880f900fa004405c80ad016608bc1969521050d02e61a481d32a420d3a059c0b30162004415589dd0cd6070ca9082da816702c403e82ab13ba19ac11f401186f2568c05880f92306068c03e80ad05560de40bf80110f72031c3aa80f080230de40bf8011001e4eba008c379015a05fc05480b101f201f415593af0fce5b4413e80c70eaa00443dd407d86f205fc33593af2da2010405680b101f20de4953886b00fa04b2056c37901fa4d5448e80ad016203e407e9355073606243da80970b1e4ebc155837901861ee405c806b01be02cc53097290da605240d187410ab201e437280f105a6091412394952e5e1bec3838e791d363a4c74e85790a0a073c251840706ee3a420a4c23d045a1cd412640f19fa23a8409c8f9681bf0aac05880f901fa02b444d9355073606243da8097018601ac1e093af0b3e) (ReplayFast.packedGroup 6 0x2e2183c60d27550c0e26f925686031c5c1c842fb90be08ea17cc2f91fe6401c1158fe685f30be412282891fc10be67f8822d1fc90bd68459097045642c2172d089048a4212170c73516850b7e2038652858f101c19742c5880e0f5215fc40726e50abe20383d68543101c1ec429f880e0fc214dc40707dd0a5620383ea8527101c1f6423b880e08ea02dc42500b50a3e213805a8513108c02d407780ee016a143c4cd00b509f6261805a84f3136402d42778842016a13ac41f00b50976215805a84b3155c02d42518aaa016a126c41b00b5091e20c805a848b105c02d423d882a016a11cc41300b508ce208805a845f103c02d422d881a016a115c40b00b508a6204805a840710bc02d4201885a016a0ffc42900b507de328805a823b104c08e41ed86d6535a0f1c24d048d0646086819083b7089c36a41d9825e2292083c011020d05c622b817080af015c12c41cf8602073c54341c7a73a5ec409441bd8c1a12e20dcc41d00b503ce11e80f28367460c0d141a18ae6068a0cdc18f00e5064e284846080f701ec02d418d8962016a0c5c489245506160a98e9681ff016c452833b012603fa0bad33f2c89052e0ba814b03450606326805a825304a4232805a8097012c9138485245505c6109878282cb016c30c8fec824f0fa402d411d84760dec42e80012aed046e0ff83448217062c0c489c3001e2582080c101063a0c641838ace82030764b6640ff848a543c752841521a503ce14b82f905a1036623181f700b5026600d877f011e036438a809901e602a412e40f38036036438a8099008a1dfc047839f2556061204cc0450efe023c1cf8387013a1de4090812b03420ee404b8099008e0d9417293c525361dfc0478a1b20861a8c38085f104f20a040a440df8b2e027c0c640d9803603641c3817f0efe023c09380092dc205a416383890a060f9415f82c70e420306119830f01be02c205cc45f0302016a00dc3870efe023c00d812702421ab200dc01b070e1aa406c80b901e6066c060806101fe25e402d95830af2582a07fc77f011e0e7cb0240f78b16016a079c77f275a023a00dc3872d2a1dfc04787792d1204ac2d884ef245603dc04d846b0a0e05c469e801b0e9e542c04040d9813a0b44177821b0202252411540b981b203cc0d19183017103ce0c780d901d208cc3bf808f2a5202c42d4874105560064368879f11b246ac3df92c7141a09ac8c182e281d307740c7834881b353f40798387013a1de43bf80d9074202c407f818f059603b4074808f04d60dbc08586a90d461b541db871306ca06140b282df0649042e50d8721009d03fe06c80b1013a0b444a482ee813b1dfc047827507021de404e81e302164adc07f410b8ef202748eb83812d3a0c7ca7e80ed2eca1b5204ec39f04ea1de404e94fd054e0df204ed5370ef20e04b4e839f013a06140d0809902fd0276b56809c81e314a42c1852681bf16a43a0855928c10366a9b82c0816f158402d40b589ee56e204dc12b2d1222344229770809f0c542ac87410b52013a02dc01100b6053456f809b016202d433580d913ba30b205ac05b05c216bc04d80b1029a2b7c3e980bb073e0e1c616818919460444059409b80b6026c05a805b05c23274a90829b17d502d68c18b9a8137016c0088c9b0136327402d873517d5026e008809b00b602d44af8b9a816b004402d8c9b193a026c0d496131945026e02d801105c1016e06f809b00b602dc08d80f1074602d45d48ccf2b7e330ca7c84e3272e029205ac09b00b6046c2d58925016a042c5bb40df8136016c08d80df175224945bb83a101e216bc1d181890e861d0406c812b0149042e02d80f102360e8c47f88f3017e07b414d825081bf0e8c05a85a9014a54a40e340b58236026c1c796a90746053440f9195016a0a1c05240b5aa52515c06c409b8136016c8f2838f02360e8c1d5881f232a524c0528cd1237e54a406c405b8136016c07891831992257c600873519a1016e8c1866b16a6068c1b6805b023602d406c83032d8a30f205ac64501e1016e08d83a3023a03ec07885af09de165c2b283832ee6016c08582948137026c078814d06d20dac1b380b7023602d43e980d9237e333a05ac11b01e252143d08b8315360c6cb77409b871e046c07881a90e2a54dc37180d904065f7c3a1881f1fa246543cc809b047222b204dc1a9045e54dc38a85af0ef20edc05a939f0136492205bc0b70372037c8c181b319a1037e07881bd01b2037c47f88f30326240c46941bd82365a4c40f91950746516c05280f10536037e372811b01bd02de08d81b9016e33241b69189198502de078814d03460e3c08d88df09a606f406c839f01761f4c16b8c43070602dc1868bb1014e1f5a0dec38f023645ec40f9195235233420dcc1b901e203641c7811b035208048df8bf8837308a407841b3a3ca462408dc0f1036606a408d41b3829a06cc0c78aaf15da548454d41b3a30609f2085c5af09de15940c882af078e0d448c095f081e303c40a6827681e30e3c1d1866b029a08b4147835906d20f3440f91951a3603c417a85b1037a042ca3785ab02565a240d9879b03b60ad439c953481e30bdc1d1866b0372053419d833506d209dc68d973905ea207c8ca839f025606f42d5877b28de03c436081b30e7207449ca428786da1dfc1c783a3292623743e1811b0752))))) (q (q (q (ReplayFast.packedGroup 6 0x79e0329025000240ac81a8763205a047622481ea80cb04bc000902b023a00041f3807507a61184319845d00ca13940168055025e40ac0b381e90cba20bc03f90330f961c5c43882c7000240ac28a85190eae3e2419382e90f25059e00083e700ea0f4c230863320564cf43319033263220cc43881e680cb00041f3807507a611840168055025e40ac032882d106620dc93588710f9e0b9c03f903503d218cc0b38663247640cc0f3c2c70eda145428c90232bce072e16e8f8882cf00041f3807507a61184815926b05ce40d431981e908ba015437e8703206240bc31385ff0cde0a7c28a85191f1242d480f819903e20814811870f2469047681a851705ce024641f808790e20b1a032c00107ce01d41e9846108ba00b403284eb08e20aba032c703205e17fc15f4001812240b4032800108aa10ec2238e79204e409402a85f9005a021c0b3812f0aee352c3e48865054211c42fc86230f9a225408e4167812240b4032800108aa39e422390250876409c02a808702ce05ae01685f91a96068c3e484710631059e032800108aa39e406ac0d51f59047649d82de81df4c4c80f40d581a2032c0a181391e0a0c2c7954087a06e019400084551cf201e4048902d03fa408ca4a81e90876409c2e4821b09c2068c2b7816701623eb47c480cb0a3e3cac98e9034800300040fb4031818601a4bee4001806201940b5857720520244816844f08863c8c812902700c217e431180d5010e4f9416f8f05112622444b6809710ca2f7c103901f00024cb2043c0d500ca05ac2b58f2300c2110c813844f204a00c42bb9029012240b441c86e504c61bb481b902f0b8a047404382070162407c0e58f05012e00748e690350a3e3e240778597091e1a120e5d299105a1b745ef957920690476814896d24a63c1480f92990dba0a7414640d580ca05ac7918577205207a44b68f0501aa3eb2018c06502d615dc8148091205a07dc22784431e464094813803103d20a044b692531e0a4f7c8188475023900c6048902d00ca07dc22190270c46113c812816b1e46408c2bb9029039625b4782803127ca161c131876b2781072e048902d00ca07dc22790250bf2110c813816b0ad6408c81482170eca1dac81a9033247a4eec7c485ed206105be9ef903109460dea0b5c06502d6409c22181f682d70b3c812902901220f9c05c8f230396079c12f8f0512da05bc0b59023275e0c3a12fc1cb012240b423a825f24a64f7c818811d8946047212fc091205a4a644168bdf0396188c80f828100be05349be866b04aa5dd419b41e7a0520b3c812809107ce02e41798f23039640b4311825f03ce3c1494c93e5105a1b941318bdf24a6407c98986dd0e8a40d20f3c2f320520b3c812809107ce02e479181cb04be03e44b641cb80c2024481686230bf201940f48089010e0bdc0f38893112221945ef92991e0a025c00e800125fe40c4ba888b304aa072c80f4001a5323c14000805d00be49747c4901f08e2003c10381a31ed20cac81141e783d2024481686230bf2019416f826309920a6c02e805f1f12407c10382612046079c9eb42f78c4617e441d884110ca225416f84d305890bce2b38064859f019422781f79cf207ae18b9028812b124c0bd406580ca025473c816f012240b40f59025045a409c17993d883d7019404a8e7902de408c048902d0a061dac8194095812240b4126828f204e40942819033012240b43ae831c80cb024481680651cf2093481381eb00ca02448168e79040240a41479025012a124c78280d11f590256048902d00ca39e414790250346141418a4065812240b4032902303ee407c3018095204907de048902d062607dc7c485330a6a409c81a822d204a140c3ae903283ef07dc812850320660b3c18988390a0a3da418f90350a5e0bda18fc0910eba40b20fbc313012240b4167822d204e0bcc03390352c9e3c142b29037006217e40fb821b002e1c143fa902f10ca11dc1ee4313859e0c7c2bc42f794263eb409881a2859f0244816902904ea08e481290270a060bcc146c347206507aec0b8f8880cb0bdc0488064812b08b48d1902680cb40b4049821700ca468c0469027007e08b481240918626409c1928e7908b2024404a90290452409401f85732f9e3c8a04ac31f01230c9473c80911182408c0f58707012a0c3a0f5c3251cf2505c048c3251cf211641899027205208a481281eb029a02420f5c3251cf211641899027205208a48128503206614147b481eb20460ac414682d10ad20b3c09381c283d70c9473c88c1025e408c1958f6903d64ee47c441eb864a39e422c850703d640ca195c1451f5907ae3b08973206902461928e79266e407c01f84590626409c109844d012218c4030903104ce3cac797825703d50c9618b90290626409c229822f204a0c8ea19850502f50c7e2e490368633219415040d381a63c1218bc0d71f590c560998f68862711049a48e79062a40a413b8313264a409218ad349063239e2189c1e925da3e242209349062e082480f8315206a005c3fb87df058639e413b8313204a3cac28285eb144a3da218ed2dd20690c66a118f2b01963eb218bd1a304290c5622092dc8627084c0668e78861b1c1c81b430b9ed2003c7c4430983460cec0ec9022842304e480940dd840e082406c40a3814603740f0c2110fa1077ea1081e103be) (ReplayFast.packedGroup 6 0x1d8c811903501220224000902b0ed240cc3b190350ede408c04882531f1240dc069805d1cf200a42199025026e352c7b487c9054e21940df8fad205e009c78280410162032c1fb813d1e5500a6000902b0ed240cc3b190350ede408c04882531f1218fc32380d300ba39e409485091ed200a4072807f0f8e1f749a6811481230004815876920661dbc8118647206e034c02e902701ba1182044c1e901a901be202903480bb01bc000902b02d603bc02e8451205a000481587690a1240ca037c0ef00ba11448168001205607dc0448f8901de017421c902708a240b40269029000240ac0a6806f0346407c238805f02de1da48198763206a0b7494a408981de017421c902708a240b431180d3009a40a4000902b0122501202ec0d3009a40a40778001205640940448445205a40dc3b785f90ed21d8c8119033206a094c9c48f89203e189409b8f69054e06fc81784730dda05040f482df00ba224a0a0c001205603bc0448445205a1da48198763206a1dbc81180d3204a094c7c481371ed205340339344826f04dc1e14089a04a034c026902901de0004815902708b6051c044903109460a5441d886502a60504819875f13c640d481b833f205d05060a99027000203bc026845b028e034c81480892062128c14a883f10e220f442f8fad204a182c0a09023029a05c437286e9247640dc81785e10bbe1e2c35a96f7114e001a0b8c04d205203bc11d847523c625b4782414181a603bc00081412055054e813800101de013422d814701a640a4044903109460a5441f88711f5a40ac4dd90230283054c1634089800203bc026845b1f5a40ac0a080891376197481181530ece1db40d19035206640dc180829d0cee574a0a0d027000203bc026845b028e4094069902920564f2c817814120661db43af89e3204640d4416938924d6407c02f829e8283013400080ef0282116a0a3c001205618ac313862f206a40c480f820b2712408c3b69033028349c481b413d812e0b04061404d800240ac0778457205a07dc07780012056053402684df0346051c7b4803b078a407c0a0817103d20a8c09e4141828e3da40778457205a000481581410ed21d8c81b9033206a4a541539031037e1b9c817414781de053402684df034600040a3902a828303bc0a6804d09be068c000902b028205ae7b48147828e3eb20a0c0ef087e409c0b582b7029a115c816862300760f1480f805f053e210c3fd864f262501360a6804d034605040f48207203e24ec0b8c0ef087e409c02f8457205a112c81285f90c46000481582df2ae622447b48bdf24d64c4c14f82b702261454ac28f88828303bc0a6804d0346115c8168001205605043b1903505ba04f67c4813d1f5905060a681aa809b03bc2388457205a112c812843f204e0134103901f01a617e402f8623053e20ec02ec8650589013623880ef08ae40b421f90270c460504416926b009a05ac14f805d00be3e2416c901e82d7000481585170a32072c81a404d81de10fc81380012056013428a851914e23e22026c0ef08ae40b421f90270c4602c414f804d268a583a0a0c0ef08ae40b422590250bf20b12077c001205603bc8138245205a08cc814830d000240ac0779027046640a4122902d206e05040b890228283000481580ef204e0914816822b204a183490f8767206903e62d6922a81df1004000902b0c6a18fc81687632069034e28a800101a640ac8168763206a1dbc81180ef0ab209440a681a307be03e47c48519204e18fc21f92ea81f3018c16e812d24fe261a069c0012056156412885150282111422890270a2e146481a8f890c6603e40c190230eda40cc9dd80d2828303bc000902b0ab2094428a814103460f7c0b5863303263e240c190230eda4ea4819419381de000481582511cf21464813843d03d5060e91b82dd2e92142a0b5c0012056145481a93b70a2e3e2451a9026828303bc73c8515032503be73c8001205615641288515205a1d8c3b4876f206a40cc8119377203e5254029814d034605ac1ef902481ab2184a4a40d3800240ac28c8f890a2a034c816800120561da43b79033246e408a069c1a32062000422884572052128c0e982ed2746126438090310c66000481593c701a639e422284571e46022410990272052408c28c84a31f12060c7d6815303462ebc0e940d383d218cc28a800120560504813851900ca3e2406a81a301de4094224849701a640a20b9c1511f5903be0168055000240ac417807f20661f1c38b8bdf01de1d5a0a0c075206218cc000902b086e10f4458936913ea10148129029203e08547958267009a3e24253817304ae0504559419380ca409c7d68193059a40920c9c065204e0004815805b087a07f20b9c12f000240ac0f48327105e48948194065800240ac123819303d2079c032902500ea00048158217205a52543b490b502e640ca10bc065023a40920c9c065204a00048158193206607ac2248769205907f606b902883270194812850900025d3c0f38065204a01541f38075025e00040f58449205a188c0fe81931ed200a403f87c717be49ac0779309053d07f60f58065204a11248168001279a40aa077c2b705d203ba0fbc76f204507c614f82930c4e18bc2529031203e3cac37d939281bb0f9c000902b058e21b4935829f0c46189c317902d2062407c22480dd24e1)) (q (ReplayFast.packedGroup 6 0x9147354137a2ce08048a8411f9fda40141148ff6823b3fb480982752009035606a811d1fce08a47f9411d84ea08e47f0411b80f6056208ac729023d03ce0598131009d03a639482c8812303cc04882ee81c323a4007851281bf4244850822f1d4503567f78fe3045a3fea060cedf045e44c205ec6d1017a5adc42a818c814f068c0088ae9071e460c552836b014e2c2ca948adb09822c12053c1a323062a9410d894903da0a9418280bb15b500b6049802c8147121496140899d2e08bc844408785ea0b9411682892129006617184bd0031015600684e6808f0694000400d8022003427284e1008e01540c7814d0345015600684e50cd613840a681a3041e204a023c4b504860b8c00c8047029a068c03c8055055607740f080e080ab19ac04383a1048601e41658311029a36c47478089070605a411381e506ca0154b4640898596090c13593f92f95021e0a6833a808f0534335808701c6039402381250611021e0a681a3096a090c03c801d85560534074801905c60a440519180801b0044272801d029a0c3c335847f09ca138406a8011003a0c3c335865f014e05340d1818f001a022412a81e90dca0adc0e881c1075a0304410826d010e0b6a060c3ad2186415cadf88210c4a072416a919717be1c64448868d05bd022604480c1044256fc1a240c1874a20943ea80c1068624f411b40c1874a207c40182232b7e53ec19e408984da0b6c13d834d0b3a29b2006c14d0cd61dfc3bc9043011e1c84006877f0112023a053c4b504d60b8c00c82cb014e11a44c6808f05d60a44044c39d298e1be432b401d8022035427284e1061e0074047877f02ae19ac0a681a3066a25da00ec6ff0022035427084e5003a0e74425401d89ca0044954870501aa197c270808906420c9c3d68a1b0e4200360d180c1073e011cb44812b0b62003465e95a5003a13bc06f40898022139418787050dfe035432f81e909c21b9483c907d20f6187c33785f505be224c44c8865061e41e42fa84b50f5a1dfc04e80470d2a0224000821f034e112c15f907081ab004433584e509c22d4c0d180d5031e0394077c0d301d1039617880e281ab197c27286e51fa61bfc38280d481bb034c0ee4089811208fa06acfc91f9617d47e6866f046207a430f82df11262264b10869481a70b4c171409181e60bfc17e82ca8113070c4b182d4810f465cbad407f9dde0a24761402d8cd200b2037cee91dde091476840659cd608ac734405d9ff60a3c7f1402d805a39a4738822d1cd5015601c803d06a5014613e81271fdd00be08d823e805b00b47f3822f1fe500b6126828f1fc100a67678ee704563b02013c02704ba06e474840279d2a016c84340218002065c010802703d2084c104802d00a20154123805b213e00a482490850c1618b4a19944121423c2484d87072382177c02e90991a421804017866f119a1fa439e878480ab00b47428e931d4217943af8e911d463a7c306943328821c1c8e08e391d3a177c02a8e9b00bb12449b240558c5e017c0cb8601005e19bc3f48bdf040a1cf40e64051805a00040cb86330bb601447428e931d36017c317822b0c023a44a1994411c723a74017866f0fd22f7c10281cd0e1e0adc3a940518c66091c02d908525b21c1c850402d805a3a541239092805b08cc12e8e92804f009c0a68092804f009c12e824721261e0c85040279d2608cc0134029a13a1d7c84f40218c6a008499284010052097402d90870f064242014ce910372009e74a87831d45008631a800103d2084c10480211d0a009c74881b9006e181c74a94231c7e00a433085d70c12182c74d8e9f00564a2474e402b832e18a402b866f0fea1fec44493f48053084c3838ea2804f4c7c37280271d2a00a49948e9b27e238fc0158e9d060e3a8a015c4a70c52015c12b88a28053009c31a82b51df5009e98f9433284651043818e391c7e3a7474d802f237a015a010c20904ba016c0108027208e412c383931e804f07a4010805b04ba009c84394231e6600a40628f06805318d438391c1211a1d7c84780b70a7a18d438386610bb2470407d97c90052068c19385370ead00a607d818b2f61009e000802b0c6a065c98f860d060e1b9438387012152429c314866f0c02009c02283e508e24fc479a80570fea22643f587d90d2606b4387877f0e460a0c39b90aa804f3c2c06282b51e69008602d825d212242bca1994231e1a031479e4001800240ac02e8e790042080c12e824700b640b48149027204a18d418692d88043009c02e8e79000240ac0b98020804f017473c80012056014402980551f12407c8138027204648fc816876300dd009e02e8e7900a6407c02a90270c8601447c4800120561db43b39033248640d2010c0012056008481a8027205a034c02e8e79058e21b493582e7204e10f4814805d062e39e2010c05d1cf2009c816811d00ba39e401080d3000240ac812802d00fe021c3e5402183d240dc02e8e790042409c03281a308e2009c81680d300521834224933b20521b9437d81f1206220f425182fa8053409c02e8e790002409422e870702cd0086013902d01a6017473c8001205610dc812802120664c6404388328043009c816933d004e40b431987170c16008402e8e79086e409401680d3000240ac163886f10ca0afc2ff902f0cd61a643c0402780ba000481586470ede) (q (ReplayFast.packedGroup 6 0x7a400190e722124564832803728561fa45ef804d08020ad47a5921500ad013600280cf0056182400190e70c164564307902903d21834884803728561fa45ef865d00bd000e32d92150c1e033c0159029000a1834305865d0baa17cc0f4804d08020ad490d81530006030406580571e7e3d346948f208197416c8338e8900b6418c96e80e080af015c76c90e92642016c8ae92dd229d030682e910b00ae3d0a001c7f50fd606b406087f50fd606b406590eb20b63aa48748f3f1f36016c33782570006438c96e90ec81970a2c76d8f4f01964002026c60f019e40a4002860d0c1607a40b087f50fd601348434161800a033c306865d03d2017e83a90872096424c115805f11164c4c85192911f260adc85685352bcd03863b090688183443486a407783d6421a032c0c12221013601b9075285642aa01ad091214208ac85d4031842a3bda015c60d0cba00ac0188035009a01948d180de80cb3a3479880cb1f79013601a802b00c900d6018865d0cb613b4304860b032d00c632d865d09da175415a8031006a01342e48077040a3a5a03bc65b0cba13b402685c9006200ac105904c809b00ac02680658416415a026c65d0c1a175415a80de806b175432e82b50056183401a905f0416037a01ac0310cb61974276860d053100c62ea865d056a183401890850cba182c306854d0baa0ad40188005006a05841238076806b00ac306820b208d00c62ea865d056a00ac32d84e908e20014307860d0c1617cc0f4822b0062082c82c876d20c100c602d854d00ca0582015c65b0cba13b4002860d0c1617540f4802b0b9200c402682b5006a42dc84e822b211900d6304860d09d2014c0e2860b006a01840b680c2806b175415a84e90c1e183401a80e100b6091c3b690d281c3175415a84710be6019403bc76d1d4901961158e7d2f8a3a9a01ac60d09da17242ea82b500ca182427480530c1e082401a8eb91cfe3b1c01b942b0fd22f7c44594491cb20954af140358baa0ad427685c909d211c4307860d0c12182c03b80d1006a40ec87c942b0fd22f7c44580e11f3900d62ea82b50c1e08bc81f8f1328561fa43f78bdf106a13e401a91371ef218a400794131f4101960328e6f036a08bc7f8406580ca016c1238fe082c3081c0fe404d8cb6182c304865d09da065c01540318cb61974276802b038a13a4002860d0c12182c0b0819700a600c2015c1c50cb6197427684e9000a183430484f900560134029957b0061014e04f8097093d01362ea865d00560ad432d86090c161e3c2748471000a183c30685f303d2014c867804d1d663b0cbe28e82809b013403090a12122420c145822b006e06b40f887ef2eae20d401a8f7080a701dc0298215a24e08bc8a3405380a617cc10a90db207a440ca1587e917be4a449899129056e23da10ac22f21c21a5c820402b8cba196c27c86090c160014307860d0be607a410b822100563bd477b8ef31d860854741402b80ee032c80e901b202e00ac7da42219c8a3d048d68f471eb608bc3b08f4925ba3d7210bc4f90c12182c307860d0be6013479e90c92122433c8668215806e00aa104ceab21ae08bc86f4207840e3afc1158ecc840f091c02d90fe83fb445c89c822f1dc907968389073045641da0cbd5ad25721e543d5416d89f21eac3ca835123dd05861cc83b509f247ba019c05f07e5009e0f29108804314b41fe40058412084c067860f0c1a1824305865b0cba17cc0f48001000a421c85580272146412c74a81eb25da3e4c0108f6d02da00cc09c8fc480674bb47c990a7210e065c05392dd215a1c4431686a5002e1a040b04021826600ca002c0050c1e197430682130042081ca1183bc800b196c32e82210cb6197410a8217256a508c0fe8005219908862e484ec842f508c10484f904cd0856109860d0cba08542e480de842b196c32e84ec840f0084044c08921290816117909483fb4bb49cf41f78a6e51da0f8c7ab217507ae74a822f21250796897822f1dad0786736822f1fdd033e32d865d03c2033c0afc28702bd033e0f286090c1a12d432d81e104361974981860f0c163f0406785cb000207ac109908d1e6641c4439828b05620a920f5c60d03ca3f0406b8e9083cf39a411e8fe083cb197411482770372182430684b50cb6078413e84a10c1e182c2ea81e703ca00020f3c27708020ad471f80cf1cc9079684e8e93212a084c1058039283241cc8248f9105160aec1528c8b2f320aca0f0c65d04f1074e0e98229047a3af20e9d0fd04ee3b2a0e6c0d50b920be20e5c4b92586051e2ea81470026476a0e4ce6904ea39c20e1c1c9038609dc13a8eac83934354754828f21c9070673381c11fb1070e752820121b1070613b8fd4837f09dc7f341af9dc608f489a41aba2be3bd48ba823d2f6245120d3d477273239548fd41a5834a08a411e8ec2834b3b4413b91028327454c13b8eea831b09d41478ed683071e2ca25417382e6060c122824d1dc5060e7658203226905ce7759165048e44fa0b8ce771fda08bc7fb416f9de6450c117912282d7059c7718ebd05123baa0b3c167222a080c88e4167851e016c8b2415982b23b2c771822b1d7905660ac9115048e43f20acc05b045e44d20abc27704ba44520a9d0292f5600dc75b41478bae0f8c2374141835e05040a181311cb905061348f5e80bb0174736413d9cde) (ReplayFast.packedGroup 6 0x6207cc0f9003105a6322801882c3068400c415f82ea00620aec2710031054ea7b80188093012400c4151836e00620a7c19d003102ee05d801882934ecc00c4145a80e0062082c105003104ce48d8018818f031c00c412d83520062095c1b50031049635b801882471f4c00c40238046006208bcbaf00310456a5e801882170a1400c410991e60062080c61b003103fe1df801881ef0b5c00c40eda8aa0062075d2c9003103a69cf801881cf4e5c00c40e5a5b60062071d2970031038635f801881bf16b400c40dd8b8a006206dc5c30031034e2b28018819f15cc00c40cb8ae20062061c56d003102fe3d08018815f16bc00c40ad8f4e0062055c4e3003102a626f80188143174400c409f8b9e006204ec5cb003102662e48018812f171c00c402d8e8200b2048c3332151022604480911dba09d47764091851e09dc8aa4089a23e3b04100910e804f00642c9835d0b1e165404485cd022e009caf882d6804f00640be817f008202a4013408f86521eaa044c0190ae203ea042c46101ed020e779915b047a450a00cc011003101fe005800900722282017c21f04320cd40e881d72559006600c808f0efe0534335833500fe0c3cb17818f01c6036c017407f80220064047829705de06cc1a7866b05a2024408a40799cbe39dc09d8eb280ab1e9402a40718406016c890406580fe3ba2001c6690006487a02ac7a30435014e0d28064809f3e8c28d9148808f053c0a2813b1da23df42f18fa28037468c00d402ba14208b4848401ba44e03da00cc01100a60004023812f01da013c00c802b00360b8c143807100aa3a52038c01b09025f3c0ea80dc8057011c0298019016e19ac16587ad05d61ca4a9480a500561d048b8824b22dd0066027866b05960004076865f00e21eb4175872900f2020c77b801904965b4c052407981da00340008047061e01e41cf9689014a03a40ee81d126b101e604b80bf013e077492b80d280e30004023812f01da006c038808301ba02fc0ea407181da011c097801b0132000432f800d00e1013e3358001008e04bc076807500f6003432f804f00360264038c1290172159c06e801b073e05a40ea81790cad013e00080ed008e01ec32f807505960bac03c8729003202940598133009d00663d680ed001a16c40958567125604a495d83df00324582029c047031e56843cb4047808e0bbca94819e808f0c3ca9480a5029a068c8c181ed069d00b62d4838f230e52d200ed6e90d8a483a000c66b003a0044016814d0002086c187833b003658ba016c14d0cd600748c18011005a05f48fb817f0156009c3e980470b5e0cc4029924b09be125424980eb0b2e0204277850126be02c43ca85cd010a4e7c038808903ca09640e7408580da562407b4053805a05f494b8505003a4a5c01687d300220cc40be91f702fe02ac15e81df00a64e7c061806d0aca15c408087550109014e19880e702ba15c4b50810101fe1d540fc9080805b007402385af00220d441bf9663031200b405780df0dc60cc408090751f7e035c747402d8b5e0d441c392b906ae00748c1817b01c2027426f84e3005a002c04f8053024a48ac056866501c900b600e835106aa4ae41bf817b0b5e0624070809d09be138cb3180c3019616bcb31826f005902761bf801d02f60d44070838725720d5402391830022008c050952911da0cc404e8101038100760a6866b003901e61b4837105d5007600e81a3002201e419881d91f7d01e60d1801d019e042403d80470b5e0e7c3228285123601e2084c0471cc901e635d8e651f9601e412040cf8022068c107801d1025009e1ae8357057205f200fc1d3004d007600e800101de033c03480cb2be205dc02381a300220cec00f40cf803a000407780470b5e068c00892b911061f4cb709791066204b42b280ce81df16bc08440df8b5e02bc04084890dc6039c09183d10215032e06580ef002200042d785cd029205ec0bf835101c2011c1ff80de8293137c19d81a303b2420a092c17f06ae0d442d7888302f6096c15c40ef800205ec0bf835101c21c5400e81bb00221724ac4800102fe0d442d7888302f61c54023801d00220644045859109de02fc07281950606246c0bc88b103461aec0cd949504824312072c671010d038627f8190819f033c83b81511d1d033e0a78184819700040bd817f06aa0d442d788830e2a011c00e8011252e008c282809d2a5202840d1833b03b233fa050c4a1093611ac106960510a202e204ec3310bf633fa023c04700c60a8cb2d817a808f16bc9cf818900c20d44b30401f803e053c0a28e48803f3a3c0a18f6a8003000400e818f0cd605341a782650376011c1684001803a004400f817f06fe06ec0928000803f19ac008801d024a4b4c000401d8022460c06580a116a6068c0c7801d01de460c0d1818f00220394076401d8022460c0d18079031e027400f83730039028606591830022090c0c781a301420522065c0cf23062d4c0d1807923020e0c0be801116a616bc06587d30672040474740cf80222d4c8c181a312be063c5a082e11649032e4b682a3030d007600c801c81831bf4274405f8cd2000c330405784f2057a026d125228a08bc77a403780ce4d3a015c19f0af1000e067860d0cba00ac001820b234601da002c1e11fc5000e30780cf005640a4002860d0c12182c32d865d0baa)))) (q (q (ReplayFast.packedGroup 6 0x76c9558043005e030413980cc801f03240a6800d0186009c00880af0156003c02a8a5303120064ba8835b073e46041dc806b00d20cd42fd80d31ca202943aa808280d300040a6800d018606c438195ee801f01a400780588193053400680c30022042407b8105073e032404c810f019b0cd42fd8eb2819303dc1cf814d001a030c00880010156040438383bb0037087c00d821c8187054401d85e3011b5f3c0744015815e5f3c0468187002a057a013c357004d00ae01590c28177034c0aa402589de0644012401f829a068c0658124800b007c00240b5a292458c11e8ef8812f346c4ae8c550176323203ec279014d017602e807d0391025676182012241022e52987f101d1011e02390e0811302bc6d240839d4e147c758402581a604a4054808501fe13bc06f88bf08d611b4244808307f600943da80d3025202ac3d580ec8107034c045818480fb017410081be80ef026473b40719cd2034c06580ab1cda007c13a97b11ce101160bd86f50b2e01140ad404b81b6284a024c04b01b2012411e8eee8097455c898824d1dbd012611c80d8803f079c11482771cd5002e1148275212d002602580490012002c00f8077047a091c703914d01060374038807c8107002c004808280ef012c004800b225e035c7fa4071808a4ed405a932680970024005801f1d963b5c11981af0a0a34640258ef301ba0e5c0bd404b8012002c00f80491d963b5c11981af0a0a05849da80d3016204bc0a08103141e0b745ac4049801600240248ecb1dae08e477540498092080411e913e8093454c126912e80170024005804902e601dc02581610a0a0252025c0710286141402540719fea0934808404b9f0209347bd40498012012404481588093002c0048049064603447fa824720110126a198f15048e3c6c04c8f1e8017002c004815902e650cc68c817b0092025c7794049814606f2005c0991de5002600483d3001605ac02480991de60a3c04c91728093002c004818d0325002e31a921b056a03a2004c04b217a002c004804b01925ec407c848501cd002e025911d0c6a0024077804b223a18d415a8f4500e203348844009809603240388009223a5ec490d800b2212030c0ab400b89d21c1c89140098fb6037c0e5815d001600248ed81f50baa13f402440c99c3a37a430681ee8187030c08681a280e3012c75e8eeb0c1a18d4038957507c901c631a8d192f620ad472080f9090a123476b80c91c79012e32380711d7a34640a28ee303fe3b5c0a38ef10a12392c0b38485029e468c8638e8b0296145406f804b0b2e07ec29c84cb1cb9059e30b83e5001600243ed81f502ed054e29e814f0c7e51dc0e591db001205720a7c48503ed052e0588e550a3639720a3c1450ed23b8a0a2c50302963bc2038c14500f608041018071229a051c3ed87f909263d4c0628f1a828f080c1008071229a384c06f84ef0b2e12140a383e5001600240fa407184020584038850322b2052e96e980080e3121403841458402191c0b391090132448a03bc077223a3af412690fc80ef01dc147822d1d9504367cf8fe902723af2077c0ab00bd03ae8949149045e3be2036c06d214903668a082011da1035606a80d91da208cc76f40d984ba091c89840d5a2a23ba411e913c811302640b7407580ea432203bd13f045e3baa03ad0c30dce4332038c0db09ee22fa032c63500bd018e032807122ce0a3c88d404180824504881828f1da10106020822d049a3b0a020ceef045e448201ec075123e08041124013802600f4c0b8041002600f4a0c806300ae49cc04c8076808301fc0318013007a0264044918f0082605c05c918128d90226044806380261c04075803d0132036405c806301aa178cb27817a81d7004cc0b803c81ab033c01e4013807a026400981a302a6067a030d087211608e4842405982f6096c450401381f600f404c80dd00c21c0406c801300aa0352009c0610e02036401e809901f60374056812f00b2004c05c80eb08060434335807b01de04ec0e1833b043209248c0916c81df395c72982751cb503ae069803c80274d44009944f26bd016602c817c81b300f4282932902f501b6849822d210d0186036803d01ba026407d805701d6018406c946d00be18543c68077029e49cc9949229197901860758061076e1aea030c0eb007a01849a886f481d700f406e818681131bd404440d9817249cc27b800b02fd0226a7e86ba80db00f496e809900da02c43ed939d2f621d04044406d81f600f40368013289e50da036c03d01ba03ec8ed85df0e3a11ec336405581d2062403687f907424dfca1b403d807a13a4071403d80aa1c1438080bf0dee0364077803d02a6071a01ec0ef00ce0234b27803d0802468caa081950fe2490202ad2270c264ca4399814b01b203ac02a83b3049e1aea075c73301b213a439980d901d605140c140d98e0a1c0406c414ba31e1ccc0a540d9832e036209ec13d040609347f84195a4520d44910415581be0552077c19501dd065e07387db038d042e080839f02161eaa0cac19703fe06520cbc197046606e487d4197a20e08ac896419581de091414490f68323037c02f80030a810616277850c82ff513c2cb417980be000c2a3417781be13f2077c0ef220a43e411c911281df03bc895822d229503be114827522650066077801882eb073400c416dab56) (q (ReplayFast.packedGroup 6 0x121419a8339022a5b7401c402581a60092006c0fb1cde0114006402980b6440401482472231001600280428033001400c403d800a13e201dc005021500e6002808e806f001402b4035800a029a018c00500e500be002827e805b001436f4015829a01fc9304009815e027408b802f0012121401f85972f9e005429d8186804f02bc013400d80ee0032015c1110001009600280248007001400140278ff239540c3402581760092010c085013202e200fc0af0316039a00dc0050f55004e05780e4801b0014041400982ea0592003c0d301350016057800d000e00240708004801302bc006801f01f600d400d814d00622b3c0d180330139001e057800d007602bc013802b000e006c018800d029a027c083802103460384335801301860024016816901120444059892e805b01ac60f4021815e006c0108031029a00b4567801f01f600ce0578036805b0034015801b0042009c0038031015e041c03580e101f602bc3358037183d00860578020803700cca9480af029a006c0c781a3024a153400f80330056001c066802c806f0e7cb31808901ee04840408058805b010401c401b815e0034070802d000b01ec057800d01c20274069802b000e03ec022803d000a006c0a687f9006e00347924005801a053437a817b2dc25d8400291d900b9011605784f70a0a0112016c0af001a0274069802b000e05340d1866b23064b5401640418222022201ec02b000e00f40f98070807b003400dc051003500ce057800d013a0e8c0a680e101a619ac06685fb066a00cc0c7807b1fae399c03f813e806705340fc838f006500d60578034807702b404f403981fa52e2018c0af006200d6056800d013d00c615b802b006200d40c78027046a001a01ac031060a0e2c3a18027006702bc0a6802b034604942a680070b5207b4a3091830cd62a9c3948a94806302bc15b802b029a00c40d1801f024a1d0c2a68027000e033437988d70f8a03c40888a53155a02f400d4031815e04cc0158027000e044c2ac8743019a0ebc078402b815e003405f809e8043003404e4017815e0182000c0330062008400680170002053405381a321864244015828913b64e7485d80750a5601a2019c0310042005c0008f99025e00cc7e981311ee100ce01d82ad001500c600093490042005c000814d006a036c0454021802e00040a4814d0042068c24d811500720052010c001029a024c05080171f3200c4098813b0066084c005806726a20082019cf7521b643bc9a7822900ce011a018c0a1023e047403388c126a23f7c09a8f6680433ddc7bf82751f05005e0b68001007e0232000c04f000200f42ea80170a0a22ac0bd40178002013c06d80fb002e015402040178002013c0678017001a029c06d806509f201345298332802f00f40278001001a3e6436680210092019400184f90cd218dc0b880eb009a07a409c8ec300f23b4474695550a0e147c0cc82c3002e3a0c01880330fea181c38886388043013c00086cd007a15347cc864700a6010431f850700423be201ec04f0002003402f803d0082034c1fe4053851e04e4095404984223bba01ec001009e036c06780fb0a0a1b3403081a28003000401e8647009204541fe403d8002191c024804f0c7e00f414782012222458c2818868807b191c024863f1dbe3be413a8ec30a0600863ae8ef680033e6401e8eef000200f4777804f1dbe00840d280631da10086010804e80033b7c31b86310c6a18cc0008e8d1dea3b4405a82c30946147c019403d809e3e6401e915700a614147bf8087226201b48b180630c6e0004973906a80c7018c43b406d810e44c40018063822a0332029c08700a500f601e80630182014a031c04f019e018c055807c8043008404f40639f32013c28281e3023100f613b80950092013c067811508061414837803d0ff251dc9cc8f5722ee06ac25382570e3e069c36b404f809e0354043806300da455c12e8eee80db080c0ff8ede80c7035404381371dd1013e07d804f00c601b47749167049a44f4007848509263c740628f5501f21fe2036c04f00da028c0378203048e4502051c06301f6054a036c04f1f3201b428d9771016101b677c820322ed013e027800d0146035c058806d000645c206bc00d02f1028e027800d1f3214640bc80b0809f003403281790006013c0584087822a5ec2036c51f0a2e3e9a030c493014605ea022c17b264e0112005c00b010e0264015400b80c2002c0364033a6264c1401940cd8036049c058400183d2000202dc02900b608bc89d40c9815e122a060c065015709f400d4097816e046a027c04f2279020e002806500b901a606d8487117d010e3a088c6805f04f47389007048e3fca00dc01b001a008a00dc01b005e010c056806900d619ac0c78c3080d71ca41b880f280d30534571866b12922b12021c0ad001a039c052402f803602fc056814d160e063c65a401b817e006c013802f012e33c2017c01b06da053401781631a3619ac562402f8162009e00680e6803719ac056814d15c602fc65a800d1862039c3948caf01660ec4057811114a62fba00cc04100063be2007c4e9001b00340a680ab034601ec055800d029a000400880c3001e0404383801b0776006c057839f2a52062472a82d9010a489c10c400f8192053400680c3002200040558099001e041437a817b27da) (ReplayFast.packedGroup 3 0x38c0028007019e00d40c082792149001e00280cf000e00f401a82790121001e0088023025a006a002c011000e001401b807b016e04bc061800d0036003c011400d8cd60e1c09185fb066a3aa475580991b31001609780cb0cd6040401d801b0bf60cd407a812d014a1d54016855921e600148784007802604bc03d80fb001a001c06180ed00460404013801700660aa400c4007801a01ec05b812f031e0c6c00380a500560092006c07b016e04bc00f818f0186003200fc01b01f604bc3358387025a1c540918031003e17ec19a82a9005d00ae52e87e0804b00ac04b400781f602ec06984ef000e03e40128eab0192))) (q (ReplayFast.packedGroup 2 0x29412880270202003c07d800300120084249800c801700440028007015200d40c0800b096a54a40098ae315aa031c0968ab2802700440028035003a5b6c567400f800e02a40a680c2801b3c640688ee08017004400380a901f6006c080800181da000402580a5004e1d040058003002a03aa003c0e30196) (q (ReplayFast.packedGroup 1 0x140d140018022001c05480fb000602640004003829a004400380a9001e03ec00580a50e82009c00180170051000e0088005000e02a400580350302) (ReplayFast.packedGroup 0 0x14d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35483 : (runProg 6 (evenMask 217) (s35483,get4 s35483 0) p35483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h63 h64 h78 h79 h80 h88 h103 h106 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R Z7465 u80 80),(R u1 Z3 1)⟩,⟨Z1017,(R Z4523 u103 103),Z1017,Z1017⟩,⟨(R Z1814 u103 103),Z5549,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2529 49),(R Z6600 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z176,Z3762,(R (R Z7641 u24 24) u88 88),Z176⟩,⟨Z1304,Z4716,Z1304,Z1304⟩,⟨Z1949,Z5675,Z1949,Z1949⟩,⟨Z2738,Z6801,Z2738,Z2738⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4083,Z7739,(R u106 (R u78 Z492 78) 106)⟩,⟨Z1418,(R Z5030 u103 103),Z1418,Z1418⟩,⟨(R u106 Z2172 106),(R (R Z5906 u24 24) u88 88),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2877,(R (R (R Z6934 u24 24) u80 80) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4378,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1533 93),Z5432,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2301 45),(R Z6320 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7278,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,Z7496,(R u65 Z31 65)⟩,⟨Z1042,(R Z4559 u103 103),Z1042,Z1042⟩,⟨Z1831,Z5588,Z1831,Z1831⟩,⟨(R u49 Z2577 49),Z6664,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3823,(R (R (R Z7659 u24 24) u64 64) u88 88),(R Z244 u77 77)⟩,⟨Z1345,Z4960,Z1345,Z1345⟩,⟨(R Z1976 u110 110),Z5713,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2770,(R (R Z6827 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u79 Z550 79),Z4115,(R Z7758 u64 64),(R u79 Z550 79)⟩,⟨Z1441,Z5325,Z1441,Z1441⟩,⟨Z2210,(R Z6028 u64 64),Z2210,Z2210⟩,⟨Z2946,Z7060,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4416,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5458,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2383 45),Z6416,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3304,Z7363,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R Z7538 u64 64),(R u65 Z66 65)⟩,⟨(R Z1119 u24 24),Z4603,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1852,Z5613,Z1852,Z1852⟩,⟨(R u113 Z2616 113),Z6743,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,(R (R Z7676 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1375,Z4981,Z1375,Z1375⟩,⟨Z2036,Z5748,Z2036,Z2036⟩,⟨Z2787,Z6846,Z2787,Z2787⟩⟩,⟨⟨Z574,Z4296,(R Z7786 u64 64),Z574⟩,⟨(R u29 Z1470 29),Z5364,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2236,Z6192,Z2236,Z2236⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7127 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z933,Z4448,Z933,Z933⟩,⟨Z1659,(R Z5484 u103 103),Z1659,Z1659⟩,⟨(R Z2461 u64 64),(R (R Z6480 u24 24) u88 88),(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3337,(R (R (R Z7424 u24 24) u80 80) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,Z7602,(R u65 Z115 65)⟩,⟨Z1193,(R Z4644 u103 103),Z1193,Z1193⟩,⟨Z1868,Z5648,Z1868,Z1868⟩,⟨(R Z2675 u124 124),(R Z6779 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R u8 Z378 8) u24 24),Z4060,(R Z7704 u64 64),(R (R u8 Z378 8) u24 24)⟩,⟨Z1401,Z5003,Z1401,Z1401⟩,⟨Z2068,(R Z5794 u103 103),Z2068,Z2068⟩,⟨(R (R Z2838 u103 103) u127 127),Z6863,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z595,Z4336,(R Z7816 u64 64),Z595⟩,⟨(R u93 Z1495 93),(R Z5391 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2262 60),Z6272,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3056 60),(R Z7187 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z984,(R Z4484 u103 103),Z984,Z984⟩,⟨(R u106 Z1753 106),Z5523,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2512 113),Z6540,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3432,(R Z7444 u80 80),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R Z7469 u80 80),(R u65 Z19 65)⟩,⟨Z1024,Z4534,Z1024,Z1024⟩,⟨Z1819,Z5555,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z6613,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z187,Z3767,(R (R Z7645 u24 24) u88 88),Z187⟩,⟨Z1321,Z4942,Z1321,Z1321⟩,⟨Z1954,(R Z5682 u103 103),Z1954,Z1954⟩,⟨Z2749,Z6810,Z2749,Z2749⟩⟩,⟨⟨(R u106 Z501 106),(R Z4091 u103 103),Z7743,(R u106 Z501 106)⟩,⟨(R u60 Z1423 60),Z5042,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2182 106),Z5980,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2889 u88 88),(R (R Z6973 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4383,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6336 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3183 u61 61),(R (R Z7308 u24 24) u88 88),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R (R Z7504 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),Z4568,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,Z5594,Z1835,Z1835⟩,⟨(R u49 Z2588 49),Z6680,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3829,(R (R Z7663 u24 24) u88 88),(R u78 Z281 78)⟩,⟨Z1353,Z4966,Z1353,Z1353⟩,⟨Z1996,Z5720,Z1996,Z1996⟩,⟨Z2774,Z6831,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z556 79),Z4262,(R Z7768 u64 64),(R u79 Z556 79)⟩,⟨Z1450,Z5331,Z1450,Z1450⟩,⟨Z2214,Z6080,Z2214,Z2214⟩,⟨(R u60 Z2959 60),(R Z7080 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z901,Z4428,Z901,Z901⟩,⟨(R Z1629 u64 64),(R Z5465 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6436,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7387 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R (R Z7569 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1140,Z4608,Z1140,Z1140⟩,⟨Z1856,Z5620,Z1856,Z1856⟩,⟨(R u60 Z2633 60),(R (R Z6752 u24 24) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u8 Z357 8),Z3876,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u8 Z357 8)⟩,⟨Z1383,Z4986,Z1383,Z1383⟩,⟨(R u8 Z2040 8),Z5759,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2797,Z6850,Z2797,Z2797⟩⟩,⟨⟨Z579,Z4308,(R Z7796 u64 64),Z579⟩,⟨(R u29 Z1475 29),Z5371,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2240,Z6212,Z2240,Z2240⟩,⟨(R u63 Z3012 63),(R Z7144 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z958,Z4455,Z958,Z958⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5497,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z6496,Z2478,Z2478⟩,⟨Z3352,(R (R (R Z7428 u24 24) u80 80) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,Z7610,(R u65 Z125 65)⟩,⟨(R Z1198 u88 88),Z4679,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z1873 45),Z5657,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2679 u124 124),(R Z6783 u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4066,Z7708,(R u65 Z440 65)⟩,⟨Z1406,Z5008,Z1406,Z1406⟩,⟨(R (R Z2079 u72 72) u103 103),Z5807,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2843,(R Z6868 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z605,Z4351,(R Z7826 u64 64),Z605⟩,⟨(R u29 Z1501 29),Z5406,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u106 Z2272 106),(R Z6292 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u60 Z3066 60),(R (R Z7203 u24 24) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z989,Z4494,Z989,Z989⟩,⟨Z1770,Z5530,Z1770,Z1770⟩,⟨(R u113 Z2516 113),Z6552,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,(R Z7448 u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7474 u80 80),(R u65 Z23 65)⟩,⟨Z1031,Z4539,Z1031,Z1031⟩,⟨Z1823,(R Z5562 u103 103),Z1823,Z1823⟩,⟨(R u113 Z2553 113),Z6632,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z191,Z3793,(R (R (R Z7651 u24 24) u64 64) u88 88),Z191⟩,⟨Z1328,Z4950,Z1328,Z1328⟩,⟨Z1962,Z5694,Z1962,Z1962⟩,⟨Z2754,(R (R Z6819 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z512,Z4102,(R Z7747 u64 64),Z512⟩,⟨Z1427,Z5049,Z1427,Z1427⟩,⟨(R (R u106 Z2187 106) u110 110),Z5996,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u49 Z2895 49),(R Z6991 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u8 Z795 8),Z4399,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u29 Z1564 29),Z5444,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3207 u110 110),(R (R Z7334 u24 24) u88 88),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R (R Z7508 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1095,Z4575,Z1095,Z1095⟩,⟨Z1840,(R Z5600 u103 103),Z1840,Z1840⟩,⟨(R u113 Z2602 113),(R Z6700 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3835,(R (R Z7667 u24 24) u88 88),Z292⟩,⟨Z1357,Z4970,Z1357,Z1357⟩,⟨Z2002,(R Z5727 u103 103),Z2002,Z2002⟩,⟨Z2778,Z6837,Z2778,Z2778⟩⟩,⟨⟨Z566,Z4272,(R Z7775 u64 64),Z566⟩,⟨Z1460,Z5342,Z1460,Z1460⟩,⟨Z2223,(R (R Z6124 u24 24) u88 88),Z2223,Z2223⟩,⟨(R u106 Z2989 106),(R Z7106 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z920,Z4434,Z920,Z920⟩,⟨Z1639,Z5471,Z1639,Z1639⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z6452 u24 24) u88 88),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7404 u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3682,(R (R Z7573 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R Z1145 u88 88),(R Z4627 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1860,(R Z5627 u103 103),Z1860,Z1860⟩,⟨(R u60 Z2648 60),Z6768,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u8 Z364 8),Z3880,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u8 Z364 8)⟩,⟨Z1389,Z4992,Z1389,Z1389⟩,⟨(R u8 Z2045 8),(R Z5766 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u63 Z2807 63),(R Z6855 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z583,Z4322,(R Z7802 u64 64),Z583⟩,⟨(R u93 Z1484 93),Z5377,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2248 60),(R Z6232 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7150,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z967,Z4470,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5510,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6512,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,⟨Z3392,(R (R (R Z7432 u24 24) u80 80) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3729,(R (R Z7633 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),Z4694,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1924,Z5663,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6787 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z455 u77 77),Z4071,Z7714,(R Z455 u77 77)⟩,⟨Z1410,Z5016,Z1410,Z1410⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5826 u103 103),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6875,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4356,(R Z7832 u64 64),(R Z612 u80 80)⟩,⟨(R u29 Z1507 29),Z5418,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u106 Z2279 106),(R (R (R Z6301 u24 24) u80 80) u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7237 u24 24) u64 64) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z997,Z4506,Z997,Z997⟩,⟨Z1789,Z5536,Z1789,Z1789⟩,⟨(R u113 Z2521 113),(R Z6568 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3496,(R Z7454 u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R Z7484 u80 80),(R u65 Z27 65)⟩,⟨(R Z1038 u88 88),Z4547,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1827,Z5575,Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z6648,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R (R Z7655 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1335,Z4955,Z1335,Z1335⟩,⟨(R Z1971 u110 110),Z5703,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2762,(R (R Z6823 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u79 Z543 79),Z4106,Z7752,(R u79 Z543 79)⟩,⟨(R u60 Z1431 60),Z5316,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2198,Z6012,Z2198,Z2198⟩,⟨(R u113 Z2927 113),Z7016,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4406,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z5450,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2331 45),(R Z6400 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7342 u24 24) u64 64) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R Z7521 u64 64),(R u65 Z62 65)⟩,⟨Z1114,Z4584,Z1114,Z1114⟩,⟨Z1848,Z5606,Z1848,Z1848⟩,⟨(R u113 Z2612 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3860,(R (R Z7671 u24 24) u88 88),(R u8 Z304 8)⟩,⟨Z1362,Z4975,Z1362,Z1362⟩,⟨Z2032,Z5739,Z2032,Z2032⟩,⟨Z2783,Z6841,Z2783,Z2783⟩⟩,⟨⟨Z570,Z4278,Z7779,Z570⟩,⟨(R Z1464 u124 124),Z5353,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2230,(R Z6176 u80 80),Z2230,Z2230⟩,⟨Z2999,(R (R Z7114 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z927,(R Z4439 u103 103),Z927,Z927⟩,⟨(R Z1655 u80 80),Z5477,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2457,(R (R Z6465 u24 24) u88 88),Z2457,Z2457⟩,⟨Z3328,(R Z7412 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,Z7579,(R u1 Z101 1)⟩,⟨(R Z1170 u24 24),(R Z4632 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1864,Z5639,Z1864,Z1864⟩,⟨Z2664,Z6772,Z2664,Z2664⟩⟩,⟨⟨(R (R u8 Z374 8) u24 24),Z3884,Z7691,(R (R u8 Z374 8) u24 24)⟩,⟨Z1394,Z4997,Z1394,Z1394⟩,⟨(R u8 Z2049 8),Z5784,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6859,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z590,Z4328,Z7809,Z590⟩,⟨(R u93 Z1489 93),Z5384,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2252 60),Z6252,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7169 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z979,Z4476,Z979,Z979⟩,⟨Z1735,Z5515,Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6528,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3399,(R Z7436 u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3758,(R (R Z7637 u24 24) u88 88),(R u8 Z158 8)⟩,⟨(R u93 Z1287 93),Z4703,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1945,Z5668,Z1945,Z1945⟩,⟨(R u113 Z2720 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z486 78),Z4076,Z7734,(R u78 Z486 78)⟩,⟨Z1414,Z5023,Z1414,Z1414⟩,⟨(R u106 Z2165 106),Z5853,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2869,(R Z6883 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4370,(R Z7845 u64 64),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5425,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R Z2293 u124 124),(R Z6312 u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7258,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1004,Z4516,Z1004,Z1004⟩,⟨Z1801,(R Z5543 u103 103),Z1801,Z1801⟩,⟨(R u49 Z2525 49),Z6584,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,(R Z7461 u80 80),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,(R Z7466 u80 80),(R u1 Z7 1)⟩,⟨Z1018,(R Z4524 u103 103),Z1018,Z1018⟩,⟨Z1815,(R Z5551 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2530 49),Z6604,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z177,Z3763,(R (R (R Z7642 u24 24) u64 64) u88 88),Z177⟩,⟨Z1307,Z4939,Z1307,Z1307⟩,⟨Z1950,Z5676,Z1950,Z1950⟩,⟨Z2744,(R Z6805 u64 64),Z2744,Z2744⟩⟩,⟨⟨(R u78 Z496 78),Z4084,(R Z7740 u64 64),(R u78 Z496 78)⟩,⟨Z1419,(R Z5031 u103 103),Z1419,Z1419⟩,⟨(R u106 Z2176 106),Z5964,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2878,(R Z6935 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z768 79),Z4379,(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5433,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2302 45),(R Z6321 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7282 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R (R Z7501 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),(R Z4560 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z5589,Z1832,Z1832⟩,⟨(R u49 Z2578 49),Z6668,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3825,(R (R Z7660 u24 24) u88 88),Z247⟩,⟨Z1347,Z4961,Z1347,Z1347⟩,⟨Z1983,Z5715,Z1983,Z1983⟩,⟨Z2771,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u79 Z551 79),Z4116,(R Z7762 u64 64),(R u79 Z551 79)⟩,⟨Z1444,Z5327,Z1444,Z1444⟩,⟨Z2211,(R (R Z6056 u24 24) u88 88),Z2211,Z2211⟩,⟨(R u60 Z2947 60),(R Z7068 u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z883,Z4424,Z883,Z883⟩,⟨Z1606,Z5459,Z1606,Z1606⟩,⟨(R u45 Z2384 45),Z6424,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3305,(R Z7369 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7552,(R u65 Z67 65)⟩,⟨(R Z1121 u24 24),Z4604,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1853,Z5615,Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6746,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3873,(R (R (R Z7677 u24 24) u64 64) u88 88),(R (R Z349 u72 72) u103 103)⟩,⟨Z1380,Z4982,Z1380,Z1380⟩,⟨(R u8 Z2037 8),(R Z5753 u103 103),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u63 Z2792 63),(R Z6847 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z576,Z4298,(R Z7790 u64 64),Z576⟩,⟨(R u29 Z1471 29),(R Z5365 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2237,Z6196,Z2237,Z2237⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7129,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z934,Z4450,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5486 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2466,(R (R Z6484 u24 24) u88 88),Z2466,Z2466⟩,⟨Z3339,(R (R (R Z7425 u24 24) u80 80) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,Z7605,(R u65 Z116 65)⟩,⟨(R Z1195 u88 88),Z4673,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1869,Z5653,Z1869,Z1869⟩,⟨(R Z2676 u124 124),(R Z6780 u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R u8 Z379 8) u24 24),Z4062,Z7705,(R (R u8 Z379 8) u24 24)⟩,⟨Z1402,(R Z5004 u103 103),Z1402,Z1402⟩,⟨Z2070,Z5802,Z2070,Z2070⟩,⟨(R (R Z2839 u103 103) u127 127),Z6864,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z599,(R Z4340 u103 103),(R Z7817 u64 64),Z599⟩,⟨(R u93 Z1497 93),(R Z5392 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2264 u42 42),Z6280,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u60 Z3060 60),(R (R (R Z7190 u24 24) u80 80) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z985,Z4490,Z985,Z985⟩,⟨(R u106 Z1755 106),Z5526,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2513 113),Z6541,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3434,(R Z7445 u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7470 u80 80),(R u65 Z20 65)⟩,⟨Z1025,Z4535,Z1025,Z1025⟩,⟨Z1820,Z5557,Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z6620,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3769,(R (R Z7646 u24 24) u88 88),(R Z188 u72 72)⟩,⟨Z1322,(R Z4944 u103 103),Z1322,Z1322⟩,⟨Z1956,(R Z5683 u103 103),Z1956,Z1956⟩,⟨Z2750,Z6813,Z2750,Z2750⟩⟩,⟨⟨(R u78 Z502 78),(R Z4092 u103 103),Z7744,(R u78 Z502 78)⟩,⟨Z1424,Z5043,Z1424,Z1424⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R Z5984 u24 24) u88 88),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z2891 u88 88),(R (R Z6974 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4390 u103 103),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1554 29),Z5439,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),(R Z6340 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3195,(R (R Z7320 u24 24) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R (R Z7505 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z4571,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,Z5596,Z1836,Z1836⟩,⟨(R u49 Z2589 49),(R Z6688 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3830,(R (R Z7664 u24 24) u88 88),(R u78 Z282 78)⟩,⟨Z1354,Z4967,Z1354,Z1354⟩,⟨Z1998,Z5721,Z1998,Z1998⟩,⟨Z2775,Z6832,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z557 79),Z4264,Z7769,(R u79 Z557 79)⟩,⟨Z1451,Z5335,Z1451,Z1451⟩,⟨Z2217,Z6084,Z2217,Z2217⟩,⟨(R u60 Z2961 60),(R (R Z7083 u24 24) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z906,Z4430,Z906,Z906⟩,⟨(R (R Z1630 u24 24) u64 64),Z5467,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6440,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7398 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R (R Z7570 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),Z4614,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1857,Z5621,Z1857,Z1857⟩,⟨(R u60 Z2639 60),Z6759,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u8 Z358 8),Z3877,(R (R Z7683 u24 24) u88 88),(R u8 Z358 8)⟩,⟨Z1384,Z4987,Z1384,Z1384⟩,⟨Z2042,(R Z5762 u103 103),Z2042,Z2042⟩,⟨(R u63 Z2801 63),Z6851,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z580,Z4316,Z7797,Z580⟩,⟨(R u29 Z1477 29),Z5373,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,Z6220,Z2241,Z2241⟩,⟨(R u63 Z3017 63),Z7147,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z959,Z4462,Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5499,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6500,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3355,(R (R (R Z7429 u24 24) u80 80) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R Z7611 u64 64),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),Z4680,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1905 109),Z5658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2680 u124 124),(R Z6784 u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4067,Z7709,(R u65 Z441 65)⟩,⟨Z1407,Z5010,Z1407,Z1407⟩,⟨(R (R Z2080 u72 72) u103 103),Z5809,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2846,Z6869,Z2846,Z2846⟩⟩,⟨⟨Z606,Z4352,Z7828,Z606⟩,⟨(R u29 Z1502 29),Z5408,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2273,(R Z6293 u80 80),Z2273,Z2273⟩,⟨(R u60 Z3067 60),(R (R Z7227 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z991,Z4495,Z991,Z991⟩,⟨Z1786,Z5532,Z1786,Z1786⟩,⟨(R u113 Z2517 113),Z6556,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,(R Z7449 u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R (R Z7478 u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z1035,Z4540,Z1035,Z1035⟩,⟨Z1824,(R Z5564 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2554 113),Z6636,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3794,(R (R Z7652 u24 24) u88 88),(R Z192 u72 72)⟩,⟨Z1329,Z4952,Z1329,Z1329⟩,⟨Z1963,Z5696,Z1963,Z1963⟩,⟨Z2755,(R (R Z6820 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z522,Z4103,Z7748,Z522⟩,⟨(R u60 Z1428 60),Z5052,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6000,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u49 Z2908 49),Z7002,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z796,Z4402,Z796,Z796⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5446 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2323 109),Z6360,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3208 u110 110),(R (R Z7335 u24 24) u88 88),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R (R Z7509 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1101,Z4576,Z1101,Z1101⟩,⟨Z1845,Z5602,Z1845,Z1845⟩,⟨(R u113 Z2603 113),Z6704,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3854,(R (R Z7668 u24 24) u88 88),(R u78 Z293 78)⟩,⟨Z1358,(R Z4971 u103 103),Z1358,Z1358⟩,⟨Z2003,(R Z5728 u103 103),Z2003,Z2003⟩,⟨Z2780,(R Z6838 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z567,Z4273,Z7776,Z567⟩,⟨(R Z1461 u124 124),Z5347,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2224,Z6148,Z2224,Z2224⟩,⟨Z2990,(R (R Z7108 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z921,Z4435,Z921,Z921⟩,⟨Z1645,(R Z5473 u103 103),Z1645,Z1645⟩,⟨Z2435,(R (R Z6456 u24 24) u88 88),Z2435,Z2435⟩,⟨(R Z3316 u124 124),(R Z7407 u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R (R Z7575 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),(R Z4628 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1861,(R Z5628 u103 103),Z1861,Z1861⟩,⟨Z2651,Z6769,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z366 8),Z3881,Z7688,(R u8 Z366 8)⟩,⟨Z1390,Z4993,Z1390,Z1390⟩,⟨(R u8 Z2046 8),Z5774,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2810,Z6856,Z2810,Z2810⟩⟩,⟨⟨Z584,Z4324,Z7803,Z584⟩,⟨(R u93 Z1485 93),Z5378,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2249,(R Z6233 u80 80),Z2249,Z2249⟩,⟨(R (R Z3047 u124 124) u127 127),Z7153,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z968,Z4471,Z968,Z968⟩,⟨Z1712,Z5511,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6516,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3394,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R (R Z7634 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u29 Z1260 29),Z4695,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1936,(R Z5664 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2713 113),(R Z6788 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z4072,Z7716,Z459⟩,⟨Z1411,Z5017,Z1411,Z1411⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5828 u103 103),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6877 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4362,(R Z7836 u64 64),(R Z613 u80 80)⟩,⟨(R u29 Z1509 29),Z5419,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u106 Z2281 106),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7243,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z998,Z4508,Z998,Z998⟩,⟨Z1791,Z5537,Z1791,Z1791⟩,⟨Z2522,Z6572,Z2522,Z2522⟩,⟨Z3498,(R Z7455 u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R (R Z7485 u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z1039,Z4548,Z1039,Z1039⟩,⟨Z1828,Z5577,Z1828,Z1828⟩,⟨(R u113 Z2558 113),(R Z6652 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R (R Z7656 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1336,Z4956,Z1336,Z1336⟩,⟨(R Z1972 u110 110),Z5708,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2763,(R (R Z6824 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u79 Z544 79),Z4107,(R Z7753 u64 64),(R u79 Z544 79)⟩,⟨(R u60 Z1432 60),Z5317,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2199,Z6016,Z2199,Z2199⟩,⟨(R u113 Z2928 113),Z7017,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4407,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5454,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2332 45),(R (R Z6404 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7345,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,Z7524,(R u65 Z63 65)⟩,⟨(R Z1116 u24 24),(R Z4591 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1849,Z5608,Z1849,Z1849⟩,⟨(R u113 Z2613 113),Z6720,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3861,(R (R (R Z7672 u24 24) u64 64) u88 88),(R u8 Z307 8)⟩,⟨Z1368,Z4977,Z1368,Z1368⟩,⟨Z2033,Z5741,Z2033,Z2033⟩,⟨Z2784,Z6842,Z2784,Z2784⟩⟩,⟨⟨Z571,Z4280,Z7780,Z571⟩,⟨(R Z1465 u124 124),Z5357,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2231,Z6180,Z2231,Z2231⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7116 u24 24) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z930,(R Z4440 u103 103),Z930,Z930⟩,⟨(R (R Z1656 u80 80) u88 88),Z5479,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2458 u64 64),(R (R Z6468 u24 24) u88 88),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3331,(R Z7421 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3689,Z7580,(R u1 Z102 1)⟩,⟨(R Z1171 u24 24),(R Z4635 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1865,Z5641,Z1865,Z1865⟩,⟨Z2667,Z6773,Z2667,Z2667⟩⟩,⟨⟨(R u8 Z375 8),Z3885,(R Z7696 u64 64),(R u8 Z375 8)⟩,⟨Z1395,Z4998,Z1395,Z1395⟩,⟨(R u8 Z2050 8),(R Z5790 u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2835 u127 127),Z6860,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z591,Z4331,(R Z7811 u64 64),Z591⟩,⟨(R u93 Z1490 93),Z5385,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2259 60),Z6256,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3051 u127 127),(R Z7171 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z980,Z4480,Z980,Z980⟩,⟨(R Z1736 u42 42),Z5516,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2509 113),(R Z6529 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3417,(R Z7437 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3759,(R (R Z7638 u24 24) u88 88),(R u8 Z159 8)⟩,⟨(R u93 Z1292 93),Z4704,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1946,Z5670,Z1946,Z1946⟩,⟨Z2731,Z6795,Z2731,Z2731⟩⟩,⟨⟨Z488,Z4078,Z7735,Z488⟩,⟨Z1415,Z5024,Z1415,Z1415⟩,⟨(R u106 Z2166 106),Z5855,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2871,(R (R Z6889 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4374,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1530 93),Z5426,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2297 45),(R Z6313 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7260,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1005,Z4519,Z1005,Z1005⟩,⟨Z1811,Z5545,Z1811,Z1811⟩,⟨(R u49 Z2526 49),Z6588,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,(R Z7462 u80 80),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3540,(R (R Z7467 u64 64) u80 80),(R u1 Z16 1)⟩,⟨Z1019,Z4531,Z1019,Z1019⟩,⟨(R Z1817 u103 103),Z5553,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),Z6608,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z182,Z3764,(R (R Z7643 u24 24) u88 88),Z182⟩,⟨Z1315,Z4940,Z1315,Z1315⟩,⟨Z1951,Z5678,Z1951,Z1951⟩,⟨Z2747,(R (R Z6806 u24 24) u88 88),Z2747,Z2747⟩⟩,⟨⟨(R u78 Z497 78),Z4087,Z7741,(R u78 Z497 78)⟩,⟨(R u60 Z1420 60),(R Z5032 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2177 106),Z5968,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2880,(R (R Z6947 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4380,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1535 93),Z5434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2305 45),(R Z6328 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7295 u24 24) u80 80) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R (R Z7502 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u29 Z1057 29),Z4566,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,Z5592,Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R Z6672 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3826,(R (R Z7661 u24 24) u88 88),(R u8 Z259 8)⟩,⟨Z1348,Z4962,Z1348,Z1348⟩,⟨Z1984,(R Z5717 u103 103),Z1984,Z1984⟩,⟨Z2772,Z6829,Z2772,Z2772⟩⟩,⟨⟨Z554,Z4254,(R Z7765 u64 64),Z554⟩,⟨Z1445,Z5329,Z1445,Z1445⟩,⟨Z2212,Z6060,Z2212,Z2212⟩,⟨(R u60 Z2950 60),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z894,Z4426,Z894,Z894⟩,⟨(R Z1627 u24 24),Z5460,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6428,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3306,(R Z7376 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R (R Z7567 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1127,Z4606,Z1127,Z1127⟩,⟨Z1854,(R Z5617 u103 103),Z1854,Z1854⟩,⟨Z2626,(R Z6747 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z354 8),Z3874,(R (R Z7678 u24 24) u88 88),(R u8 Z354 8)⟩,⟨Z1381,(R Z4983 u103 103),Z1381,Z1381⟩,⟨Z2038,Z5755,Z2038,Z2038⟩,⟨(R u63 Z2795 63),Z6848,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z577,Z4305,(R Z7793 u64 64),Z577⟩,⟨(R u29 Z1473 29),Z5367,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2238,Z6200,Z2238,Z2238⟩,⟨(R u60 Z3009 60),Z7132,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z936,Z4451,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5494,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2467,(R (R Z6488 u24 24) u88 88),Z2467,Z2467⟩,⟨Z3341,(R (R (R Z7426 u24 24) u80 80) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7607,(R u65 Z117 65)⟩,⟨(R Z1196 u88 88),Z4675,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1870,Z5654,Z1870,Z1870⟩,⟨Z2677,(R (R (R Z6781 u24 24) u80 80) u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z408 1),Z4063,Z7706,(R u1 Z408 1)⟩,⟨Z1403,Z5006,Z1403,Z1403⟩,⟨Z2073,Z5803,Z2073,Z2073⟩,⟨Z2840,Z6866,Z2840,Z2840⟩⟩,⟨⟨Z600,Z4346,Z7818,Z600⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5395 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u106 Z2269 106),Z6284,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3061 60),(R Z7197 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z986,Z4491,Z986,Z986⟩,⟨Z1761,Z5527,Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z6544,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3437,(R Z7446 u80 80),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R Z7472 u80 80),(R u65 Z21 65)⟩,⟨Z1029,Z4536,Z1029,Z1029⟩,⟨Z1821,(R Z5560 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6624,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3773,(R (R Z7649 u24 24) u88 88),(R Z189 u72 72)⟩,⟨Z1323,Z4946,Z1323,Z1323⟩,⟨Z1957,(R Z5685 u103 103),Z1957,Z1957⟩,⟨Z2752,(R Z6817 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4099,Z7745,(R u106 (R u78 Z503 78) 106)⟩,⟨Z1425,Z5045,Z1425,Z1425⟩,⟨(R (R u106 Z2184 106) u110 110),Z5988,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z2892 u88 88),(R (R (R Z6981 u24 24) u64 64) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4391 u103 103),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1555 29),Z5441,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),(R Z6344 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3199,Z7323,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R (R Z7506 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),Z4572,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5598,Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z6692,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3831,(R (R Z7665 u24 24) u88 88),(R u78 Z290 78)⟩,⟨Z1355,Z4968,Z1355,Z1355⟩,⟨Z1999,Z5723,Z1999,Z1999⟩,⟨Z2776,Z6833,Z2776,Z2776⟩⟩,⟨⟨Z562,Z4266,Z7770,Z562⟩,⟨Z1453,Z5338,Z1453,Z1453⟩,⟨Z2220,Z6092,Z2220,Z2220⟩,⟨(R u106 Z2978 106),Z7084,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z907,Z4431,Z907,Z907⟩,⟨(R (R Z1631 u24 24) u64 64),Z5468,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u109 Z2409 109),Z6444,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7399 u24 24) u80 80) u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R (R Z7571 u24 24) u88 88),Z88⟩,⟨(R Z1143 u88 88),Z4615,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1858,Z5623,Z1858,Z1858⟩,⟨(R u60 Z2645 60),(R Z6763 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u8 Z360 8),Z3878,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u8 Z360 8)⟩,⟨Z1385,Z4989,Z1385,Z1385⟩,⟨(R u8 Z2043 8),(R Z5763 u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2803,Z6853,Z2803,Z2803⟩⟩,⟨⟨Z581,Z4318,Z7798,Z581⟩,⟨(R u29 Z1478 29),(R Z5374 u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2242,Z6224,Z2242,Z2242⟩,⟨(R u63 Z3018 63),Z7148,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z960,Z4463,Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5501,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6504,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3357,(R (R (R Z7430 u24 24) u80 80) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,Z7618,(R u65 Z127 65)⟩,⟨Z1200,Z4686,Z1200,Z1200⟩,⟨(R u109 Z1906 109),Z5659,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,(R Z6785 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),Z4068,Z7710,(R u65 Z446 65)⟩,⟨Z1408,(R Z5013 u103 103),Z1408,Z1408⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5823 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2852,Z6872,Z2852,Z2852⟩⟩,⟨⟨Z607,Z4354,(R Z7829 u64 64),Z607⟩,⟨(R u29 Z1504 29),Z5410,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2275,(R Z6296 u80 80),Z2275,Z2275⟩,⟨(R u60 Z3068 60),(R (R Z7230 u24 24) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z992,Z4496,Z992,Z992⟩,⟨Z1787,Z5533,Z1787,Z1787⟩,⟨(R u113 Z2518 113),Z6560,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3493,(R (R Z7452 u64 64) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7479 u80 80),(R u65 Z25 65)⟩,⟨(R Z1036 u88 88),Z4545,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1825,Z5572,Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z6640,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3799,(R (R Z7653 u24 24) u88 88),(R Z193 u72 72)⟩,⟨Z1330,Z4953,Z1330,Z1330⟩,⟨Z1966,Z5698,Z1966,Z1966⟩,⟨Z2756,(R (R Z6821 u24 24) u88 88),Z2756,Z2756⟩⟩,⟨⟨Z536,Z4104,Z7749,Z536⟩,⟨(R u60 Z1429 60),Z5314,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2189,Z6004,Z2189,Z2189⟩,⟨(R Z2916 u61 61),Z7004,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u8 Z797 8),Z4403,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5448,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2325 109),Z6384,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3209 u110 110),(R (R Z7339 u24 24) u88 88),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R (R Z7510 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1102,Z4582,Z1102,Z1102⟩,⟨Z1846,Z5603,Z1846,Z1846⟩,⟨(R u113 Z2604 113),(R Z6708 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3858,(R (R Z7669 u24 24) u88 88),(R Z296 u72 72)⟩,⟨Z1359,Z4973,Z1359,Z1359⟩,⟨Z2030,(R Z5730 u103 103),Z2030,Z2030⟩,⟨Z2781,Z6839,Z2781,Z2781⟩⟩,⟨⟨Z568,Z4276,Z7777,Z568⟩,⟨(R Z1462 u124 124),Z5350,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2225,Z6172,Z2225,Z2225⟩,⟨(R u106 Z2991 106),(R (R Z7110 u24 24) u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z923,Z4436,Z923,Z923⟩,⟨(R (R Z1653 u80 80) u88 88),Z5475,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2453,(R (R Z6460 u24 24) u88 88),Z2453,Z2453⟩,⟨Z3318,(R (R Z7410 u64 64) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R (R Z7576 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1148,(R Z4630 u103 103),Z1148,Z1148⟩,⟨Z1862,(R Z5630 u103 103),Z1862,Z1862⟩,⟨Z2660,Z6770,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z368 8),Z3882,Z7689,(R u8 Z368 8)⟩,⟨Z1391,(R Z4994 u103 103),Z1391,Z1391⟩,⟨Z2047,Z5777,Z2047,Z2047⟩,⟨Z2817,Z6857,Z2817,Z2817⟩⟩,⟨⟨Z585,Z4326,Z7806,Z585⟩,⟨(R u93 Z1486 93),Z5380,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2250 60),Z6244,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7157 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z969,Z4472,Z969,Z969⟩,⟨(R Z1733 u42 42),Z5512,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2506 113),Z6520,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3395,(R Z7434 u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3735,(R (R Z7635 u24 24) u88 88),Z141⟩,⟨(R u93 Z1281 93),Z4696,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1937,Z5666,Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R Z6789 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4074,(R Z7732 u64 64),(R Z483 u42 42)⟩,⟨Z1412,Z5019,Z1412,Z1412⟩,⟨(R u109 Z2122 109),(R Z5830 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,(R Z6880 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z617 u80 80),Z4363,(R Z7839 u64 64),(R Z617 u80 80)⟩,⟨(R u93 Z1527 93),Z5420,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u106 Z2283 106),(R Z6308 u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7247 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z999,Z4513,Z999,Z999⟩,⟨Z1799,Z5538,Z1799,Z1799⟩,⟨(R u49 Z2523 49),Z6576,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,(R Z7456 u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R (R Z7487 u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R Z1040 u88 88),Z4555,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1829,Z5579,Z1829,Z1829⟩,⟨Z2575,Z6656,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R (R Z7657 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1337,Z4957,Z1337,Z1337⟩,⟨(R Z1974 u110 110),(R Z5709 u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2764,(R (R Z6825 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z545 79),Z4108,Z7754,(R u79 Z545 79)⟩,⟨(R u60 Z1433 60),Z5318,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2203,Z6020,Z2203,Z2203⟩,⟨(R u113 Z2933 113),(R Z7021 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4408,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5455,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2337 45),Z6408,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7355,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R Z7530 u64 64),(R u65 Z64 65)⟩,⟨(R Z1117 u24 24),(R Z4592 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1850,(R Z5609 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z6726,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3863,(R (R Z7673 u24 24) u88 88),(R u8 Z310 8)⟩,⟨Z1369,Z4979,Z1369,Z1369⟩,⟨(R u8 Z2034 8),Z5743,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2785,Z6843,Z2785,Z2785⟩⟩,⟨⟨Z572,(R Z4284 u103 103),(R Z7781 u64 64),Z572⟩,⟨(R u29 Z1468 29),Z5361,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2232,Z6184,Z2232,Z2232⟩,⟨(R u60 Z3003 60),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z931,Z4446,Z931,Z931⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5482 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2459 u64 64),(R (R Z6472 u24 24) u88 88),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3333,(R (R Z7422 u64 64) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,Z7589,(R u1 Z103 1)⟩,⟨(R Z1172 u24 24),(R Z4636 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1866,Z5643,Z1866,Z1866⟩,⟨Z2670,Z6774,Z2670,Z2670⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3886,Z7697,(R (R u8 Z376 8) u24 24)⟩,⟨Z1396,Z5000,Z1396,Z1396⟩,⟨Z2051,(R Z5791 u103 103),Z2051,Z2051⟩,⟨(R Z2836 u103 103),Z6861,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z593,Z4332,Z7813,Z593⟩,⟨(R u93 Z1492 93),Z5386,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2260,Z6260,Z2260,Z2260⟩,⟨(R u60 Z3054 60),(R Z7172 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z982,(R Z4482 u103 103),Z982,Z982⟩,⟨(R Z1737 u42 42),Z5521,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2510 113),(R Z6532 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3422,(R Z7439 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3760,(R (R Z7639 u24 24) u88 88),(R u8 Z160 8)⟩,⟨(R u93 Z1293 93),Z4714,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1947,(R Z5672 u103 103),Z1947,Z1947⟩,⟨Z2734,Z6797,Z2734,Z2734⟩⟩,⟨⟨(R u106 Z489 106),Z4079,Z7736,(R u106 Z489 106)⟩,⟨Z1416,Z5025,Z1416,Z1416⟩,⟨(R u106 Z2170 106),Z5858,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2872,(R Z6932 u80 80),Z2872,Z2872⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4375,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1531 93),Z5429,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2298 45),(R Z6316 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7264 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1009,Z4520,Z1009,Z1009⟩,⟨(R Z1812 u103 103),Z5546,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2527 49),Z6592,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3512,(R Z7463 u80 80),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R Z7468 u80 80),(R u1 Z18 1)⟩,⟨Z1023,Z4532,Z1023,Z1023⟩,⟨Z1818,Z5554,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6612,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z183,Z3765,(R (R Z7644 u24 24) u88 88),Z183⟩,⟨Z1316,Z4941,Z1316,Z1316⟩,⟨Z1953,(R Z5681 u103 103),Z1953,Z1953⟩,⟨Z2748,Z6809,Z2748,Z2748⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4088,Z7742,(R u106 (R u78 Z498 78) 106)⟩,⟨(R u60 Z1422 60),(R Z5034 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2178 106),(R Z5972 u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2883,(R (R Z6972 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4382,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5437,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u45 Z2306 45),(R Z6332 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7302 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R (R Z7503 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z4567,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z5593,Z1834,Z1834⟩,⟨(R u49 Z2587 49),Z6676,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3827,(R (R Z7662 u24 24) u88 88),(R u8 Z263 8)⟩,⟨Z1349,Z4964,Z1349,Z1349⟩,⟨Z1987,Z5719,Z1987,Z1987⟩,⟨Z2773,Z6830,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z555 79),Z4258,(R Z7767 u64 64),(R u79 Z555 79)⟩,⟨Z1447,Z5330,Z1447,Z1447⟩,⟨Z2213,Z6072,Z2213,Z2213⟩,⟨Z2953,(R Z7071 u80 80),Z2953,Z2953⟩⟩,⟨⟨Z900,Z4427,Z900,Z900⟩,⟨(R (R Z1628 u24 24) u64 64),Z5462,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2393 45),Z6432,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3310,(R Z7382 u64 64),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R (R Z7568 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1131,Z4607,Z1131,Z1131⟩,⟨Z1855,Z5619,Z1855,Z1855⟩,⟨Z2628,(R Z6749 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z355 8),Z3875,(R (R Z7680 u24 24) u88 88),(R u8 Z355 8)⟩,⟨Z1382,Z4985,Z1382,Z1382⟩,⟨(R u8 Z2039 8),Z5757,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u63 Z2796 63),Z6849,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z578,Z4306,(R Z7795 u64 64),Z578⟩,⟨(R u29 Z1474 29),Z5368,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2239,Z6208,Z2239,Z2239⟩,⟨(R u63 Z3011 63),(R Z7136 u64 64),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z941,Z4452,Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5495,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2469,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2469,Z2469⟩,⟨Z3351,(R (R (R Z7427 u24 24) u80 80) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,Z7609,(R u65 Z118 65)⟩,⟨(R Z1197 u88 88),Z4676,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1871,(R Z5655 u103 103),Z1871,Z1871⟩,⟨(R Z2678 u124 124),(R Z6782 u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4064,Z7707,(R u65 Z434 65)⟩,⟨Z1404,Z5007,Z1404,Z1404⟩,⟨(R (R Z2078 u72 72) u103 103),Z5805,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2841,Z6867,Z2841,Z2841⟩⟩,⟨⟨Z601,Z4347,(R Z7822 u64 64),Z601⟩,⟨Z1500,Z5403,Z1500,Z1500⟩,⟨(R u106 Z2270 106),Z6288,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3062 60),(R (R Z7201 u64 64) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z988,Z4492,Z988,Z988⟩,⟨Z1765,Z5528,Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6548,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3439,(R Z7447 u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R (R Z7473 u64 64) u80 80),(R u65 Z22 65)⟩,⟨Z1030,Z4538,Z1030,Z1030⟩,⟨Z1822,(R Z5561 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R Z6628 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3774,(R (R Z7650 u24 24) u88 88),(R Z190 u72 72)⟩,⟨Z1327,Z4947,Z1327,Z1327⟩,⟨Z1960,Z5693,Z1960,Z1960⟩,⟨Z2753,(R (R Z6818 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4100,Z7746,(R u106 (R u78 Z504 78) 106)⟩,⟨(R u60 Z1426 60),Z5047,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u106 Z2185 106) u110 110),Z5992,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z2893,Z6984,Z2893,Z2893⟩⟩,⟨⟨(R u8 Z794 8),(R Z4392 u103 103),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5443,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2320 109),(R (R Z6348 u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3205 u110 110),(R (R Z7332 u24 24) u88 88),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R (R Z7507 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1091,Z4574,Z1091,Z1091⟩,⟨Z1838,Z5599,Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z6696,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3832,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u78 Z291 78)⟩,⟨Z1356,Z4969,Z1356,Z1356⟩,⟨Z2001,(R Z5726 u103 103),Z2001,Z2001⟩,⟨Z2777,Z6834,Z2777,Z2777⟩⟩,⟨⟨Z565,Z4270,Z7771,Z565⟩,⟨Z1456,Z5341,Z1456,Z1456⟩,⟨Z2221,(R Z6100 u64 64),Z2221,Z2221⟩,⟨Z2979,Z7091,Z2979,Z2979⟩⟩,⟨⟨Z908,Z4432,Z908,Z908⟩,⟨(R (R Z1632 u24 24) u64 64),Z5469,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6448 u64 64),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨(R Z3314 u127 127),(R Z7400 u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3680,(R (R Z7572 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R Z1144 u88 88),Z4616,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1859,(R Z5626 u103 103),Z1859,Z1859⟩,⟨(R u60 Z2646 60),Z6766,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u8 Z362 8),Z3879,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u8 Z362 8)⟩,⟨Z1388,Z4991,Z1388,Z1388⟩,⟨Z2044,(R Z5764 u103 103),Z2044,Z2044⟩,⟨(R u63 Z2804 63),Z6854,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z582,Z4320,Z7799,Z582⟩,⟨(R (R u29 Z1483 29) u61 61),Z5376,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2247,Z6228,Z2247,Z2247⟩,⟨Z3045,Z7149,Z3045,Z3045⟩⟩,⟨⟨Z962,Z4469,Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5509,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6508,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3359,(R (R (R Z7431 u24 24) u80 80) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3726,(R Z7622 u64 64),(R u65 Z128 65)⟩,⟨Z1254,Z4687,Z1254,Z1254⟩,⟨(R Z1920 u103 103),Z5661,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),(R Z6786 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4070,(R Z7711 u64 64),(R u65 Z447 65)⟩,⟨Z1409,Z5015,Z1409,Z1409⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5824 u103 103),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6873 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z611,Z4355,(R Z7831 u64 64),Z611⟩,⟨(R u29 Z1505 29),Z5413,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2277,(R Z6300 u80 80),Z2277,Z2277⟩,⟨(R u60 Z3072 60),(R (R Z7231 u24 24) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z993,Z4498,Z993,Z993⟩,⟨Z1788,(R Z5534 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2519 113),Z6564,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,(R Z7453 u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R (R Z7482 u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R Z1037 u88 88),Z4546,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1826,Z5573,Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z6644,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R (R Z7654 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1333,Z4954,Z1333,Z1333⟩,⟨Z1969,Z5700,Z1969,Z1969⟩,⟨Z2759,(R (R Z6822 u24 24) u88 88),Z2759,Z2759⟩⟩,⟨⟨(R u79 Z539 79),Z4105,Z7751,(R u79 Z539 79)⟩,⟨Z1430,Z5315,Z1430,Z1430⟩,⟨Z2197,Z6008,Z2197,Z2197⟩,⟨(R u113 Z2921 113),Z7011,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4404,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),Z5449,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6392,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7341 u24 24) u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R (R (R Z7511 u24 24) u64 64) u88 88),(R u1 Z45 1)⟩,⟨Z1105,Z4583,Z1105,Z1105⟩,⟨Z1847,Z5604,Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R Z6712 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3859,(R (R Z7670 u24 24) u88 88),Z300⟩,⟨Z1360,Z4974,Z1360,Z1360⟩,⟨Z2031,Z5738,Z2031,Z2031⟩,⟨Z2782,Z6840,Z2782,Z2782⟩⟩,⟨⟨Z569,Z4277,Z7778,Z569⟩,⟨(R Z1463 u124 124),Z5352,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2229,(R Z6173 u80 80),Z2229,Z2229⟩,⟨(R Z2994 u124 124),(R (R Z7111 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z924,(R Z4438 u103 103),Z924,Z924⟩,⟨(R Z1654 u88 88),Z5476,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2456 u64 64),(R (R Z6464 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3325,(R (R (R Z7411 u24 24) u80 80) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,(R (R (R Z7577 u24 24) u64 64) u88 88),(R u1 Z100 1)⟩,⟨Z1167,(R Z4631 u103 103),Z1167,Z1167⟩,⟨Z1863,Z5638,Z1863,Z1863⟩,⟨Z2661,Z6771,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z371 8),Z3883,Z7690,(R u8 Z371 8)⟩,⟨Z1393,Z4996,Z1393,Z1393⟩,⟨(R u8 Z2048 8),Z5781,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2820,Z6858,Z2820,Z2820⟩⟩,⟨⟨Z588,Z4327,(R Z7807 u64 64),Z588⟩,⟨(R u93 Z1488 93),(R Z5382 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2251,(R (R Z6248 u24 24) u88 88),Z2251,Z2251⟩,⟨(R Z3049 u124 124),(R Z7162 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z970,Z4475,Z970,Z970⟩,⟨(R Z1734 u42 42),(R Z5513 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2507 113),Z6524,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3397,(R Z7435 u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3756,(R (R Z7636 u24 24) u88 88),(R u8 Z154 8)⟩,⟨(R u93 Z1286 93),Z4702,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1943,Z5667,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4075,Z7733,(R (R Z484 u14 14) u42 42)⟩,⟨Z1413,(R Z5021 u103 103),Z1413,Z1413⟩,⟨(R u106 Z2164 106),(R Z5833 u103 103),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2868,(R Z6882 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z714 78),Z4364,(R Z7842 u64 64),(R u78 Z714 78)⟩,⟨(R u93 Z1528 93),Z5421,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2286,(R Z6309 u80 80),Z2286,Z2286⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7256 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z1003,Z4515,Z1003,Z1003⟩,⟨Z1800,Z5540,Z1800,Z1800⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3503,(R (R Z7460 u64 64) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3614,(R (R Z7489 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R Z1041 u88 88),(R Z4558 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1830,Z5587,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z6660,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3821,(R (R Z7658 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1343,(R Z4958 u103 103),Z1343,Z1343⟩,⟨(R Z1975 u110 110),Z5712,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2768,(R (R Z6826 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z548,Z4114,Z7757,Z548⟩,⟨Z1440,Z5323,Z1440,Z1440⟩,⟨Z2209,Z6024,Z2209,Z2209⟩,⟨(R u113 Z2934 113),(R Z7030 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4415,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5456 u103 103),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2382,Z6412,Z2382,Z2382⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7357,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,Z7532,(R u65 Z65 65)⟩,⟨(R Z1118 u24 24),Z4599,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1851,Z5612,Z1851,Z1851⟩,⟨(R u113 Z2615 113),(R (R Z6736 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3866,(R (R Z7675 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1370,Z4980,Z1370,Z1370⟩,⟨Z2035,Z5745,Z2035,Z2035⟩,⟨Z2786,Z6845,Z2786,Z2786⟩⟩,⟨⟨Z573,Z4294,Z7782,Z573⟩,⟨(R u29 Z1469 29),Z5363,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,(R (R Z6188 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7120,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z932,Z4447,Z932,Z932⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5483 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2460 u64 64),(R (R Z6476 u24 24) u88 88),(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3335,(R (R (R Z7423 u24 24) u80 80) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R Z7596 u64 64),(R u1 Z104 1)⟩,⟨(R Z1173 u24 24),(R Z4643 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1867,Z5645,Z1867,Z1867⟩,⟨Z2673,(R Z6778 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R (R u8 Z377 8) u24 24),Z4058,Z7698,(R (R u8 Z377 8) u24 24)⟩,⟨Z1400,Z5002,Z1400,Z1400⟩,⟨Z2067,(R Z5792 u103 103),Z2067,Z2067⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6862 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z594,Z4334,(R Z7814 u64 64),Z594⟩,⟨(R u93 Z1493 93),Z5388,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2261 60),Z6264,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3055 60),Z7183,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z983,(R Z4483 u103 103),Z983,Z983⟩,⟨(R u106 Z1749 106),Z5522,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2511 113),Z6536,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3427,(R (R Z7443 u64 64) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z165,Z3761,(R (R Z7640 u24 24) u88 88),Z165⟩,⟨(R u93 Z1299 93),Z4715,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1948,Z5674,Z1948,Z1948⟩,⟨Z2736,Z6799,Z2736,Z2736⟩⟩,⟨⟨(R u78 Z491 78),Z4080,Z7738,(R u78 Z491 78)⟩,⟨(R u60 Z1417 60),Z5027,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2171 106),Z5864,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2874,(R Z6933 u80 80),Z2874,Z2874⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4376,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5431,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2299 45),(R Z6317 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,(R Z7271 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4522 u103 103),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1813 u103 103),Z5547,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),Z6596,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3528,(R Z7464 u80 80),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35483 ok35483)
