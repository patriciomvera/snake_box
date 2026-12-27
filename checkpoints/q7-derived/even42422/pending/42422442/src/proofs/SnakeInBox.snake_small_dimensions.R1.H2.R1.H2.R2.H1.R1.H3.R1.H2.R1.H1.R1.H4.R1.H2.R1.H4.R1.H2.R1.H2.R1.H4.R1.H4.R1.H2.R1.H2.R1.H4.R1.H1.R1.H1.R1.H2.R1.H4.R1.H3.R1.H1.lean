import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s42137 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099197104318) (lf 8707908128071660404772) (lf 57349)) (node (lf 810742502202319010) (lf 1008893184392585246) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8523341871) (lf 6641539521041959993372) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 90170356006948) (lf 14967038111) (lf 14967038111))) (node (node (lf 2885787659) (lf 3260709) (lf 1099008059235991632) (lf 2885787659)) (node (lf 1400875) (lf 1135023662652096579) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039078920) (lf 9371729708147047514152) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7047274535) (lf 140754334285892) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745353871) (lf 3391835) (lf 11745353871) (lf 11745353871)) (node (lf 368657) (lf 9297942718657935556624) (lf 368657) (lf 368657)) (node (lf 16309182611) (lf 8265105214304626065460) (lf 16309182611) (lf 16309182611)) (node (lf 140203773452463) (lf 1153011673687425032) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870385950048390) (lf 864770297789153296) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015642742935) (lf 105564659515436) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 1044920335097200652) (lf 14564384981) (lf 14564384981)) (node (lf 140204310421719) (lf 9003056021156922195982) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1335443) (lf 3219847) (lf 140748629082150) (lf 1335443)) (node (lf 100617059377319) (lf 900814494413422636) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575609) (lf 7084369465202851627036) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 1130511269750145062) (lf 843877) (lf 843877))) (node (node (lf 42334217674757) (lf 3391797) (lf 8781713156148537688168) (lf 42334217674757)) (node (lf 7315234829) (lf 105562780467216) (lf 7315234829) (lf 7315234829)) (node (lf 13758980235) (lf 7527172394363048755240) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 1130531064315183192) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79724123619464) (lf 3260771) (lf 79724123619464) (lf 79724123619464)) (node (lf 1482805) (lf 9371846788543219826704) (lf 1482805) (lf 1482805)) (node (lf 134704470319253) (lf 9371900864724097204300) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662515) (lf 1071931485487497224) (lf 16443662515) (lf 16443662515))) (node (node (lf 14832345237) (lf 11544059948) (lf 14832345237) (lf 14832345237)) (node (lf 1405158271937331240) (lf 138550143057966) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1810635) (lf 137998239399950) (lf 1810635) (lf 1810635)) (node (lf 16577798329) (lf 9076626827968315326484) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2617319431) (lf 3260681) (lf 1153049060304551992) (lf 2617319431)) (node (lf 57727112241189) (lf 963865983540813870) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 8264898036627138740254) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 882806692436803640) (lf 1990887) (lf 1990887))) (node (node (lf 774704907479523466) (lf 3506497) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449468967) (lf 9297861653864642740240) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871693) (lf 7527136367765052981292) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389501035) (lf 1130538761970434152) (lf 8389501035) (lf 8389501035))) (node (node (lf 29139004465157) (lf 3162487) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322573477) (lf 117658213859356) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 747682759421771784) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 6051198665889813790732) (lf 16443662549) (lf 16443662549))) (node (node (lf 12953313425) (lf 13690830883) (lf 12953313425) (lf 12953313425)) (node (lf 417835) (lf 123157516910646) (lf 417835) (lf 417835)) (node (lf 8389402717) (lf 1130504671472320532) (lf 8389402717) (lf 8389402717)) (node (lf 1153056760108089528) (lf 972859988790345750) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 9740061023700435124228) (lf 3293463) (lf 9076843027138708570180) (lf 9740061023700435124228)) (node (lf 57728185999369) (lf 963875879145463872) (lf 57728185999369) (lf 57728185999369)) (node (lf 1761415) (lf 6420241649148895789096) (lf 1761415) (lf 1761415)) (node (lf 6778560549) (lf 107762542051396) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448981879698046982) (lf 3490125) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8781505959233624260750) (lf 9297915697060171284496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448841) (lf 8265006131814288850990) (lf 5436448841) (lf 5436448841)) (node (lf 1135037413930598604) (lf 140754334695542) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47830836371475) (lf 3359103) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508503) (lf 139648580960286) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577716439) (lf 1130537656016338952) (lf 16577716439) (lf 16577716439)) (node (lf 69826975260759) (lf 6789068429939049660430) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1351843) (lf 711654507528044572) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 116561923440716) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 1044920335768289302) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131228) (lf 9076626836764408348708) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 90119) (lf 141304359002305) (lf 1153049058962374692) (lf 90119)) (node (lf 1026919682631049378) (lf 774711505823563816) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575583) (lf 6641584557038233780252) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1044925283906158628) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3211559) (lf 140753863868496) (lf 13624254603)) (node (lf 11611234443) (lf 1144031961552699459) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 7822230227550390878248) (lf 15638143177) (lf 15638143177)) (node (lf 13208400242012188368934) (lf 138004279394384) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 1140973581) (lf 3539291) (lf 1140973581) (lf 1140973581)) (node (lf 532497) (lf 7527082309176361648144) (lf 532497) (lf 532497)) (node (lf 64327403610181) (lf 7896107283534492270646) (lf 64327403610181) (lf 64327403610181)) (node (lf 7449976913) (lf 8560036922513145774088) (lf 7449976913) (lf 7449976913))) (node (node (lf 253979) (lf 954842291477438480) (lf 253979) (lf 253979)) (node (lf 7010591510958326464662) (lf 117659287601196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 1071941932861472780) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310323383) (lf 6124994653782087483412) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483101701) (lf 3293443) (lf 9076861025044543668262) (lf 2483101701)) (node (lf 127005875314855) (lf 954857684640227372) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 7896071240443822080028) (lf 565315) (lf 565315)) (node (lf 942183) (lf 1130522264866586662) (lf 942183) (lf 942183))) (node (node (lf 81000834017446539126980612) (lf 3178809) (lf 9076897092324469669996) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 117657408552976) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 9298167911833444024360) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 1130534362850115672) (lf 15638241481) (lf 15638241481))) (node (node (lf 5570224147) (lf 3424615) (lf 5570224147) (lf 5570224147)) (node (lf 64324987412501) (lf 9371900831738748370960) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307415701) (lf 9298167936022699835476) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 9076770936559321677832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 52228882882575) (lf 11677491246) (lf 52228882882575) (lf 52228882882575)) (node (lf 12416639157) (lf 109963242962996) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 1062934733740933134) (lf 1827019) (lf 1827019)) (node (lf 17248985273) (lf 1153040261795479572) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 9597689991) (lf 3195149) (lf 9076897063737167347768) (lf 9597689991)) (node (lf 31338833174537) (lf 954862082686738484) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377247941) (lf 8264916051025648255006) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 1130522266074546232) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453732493) (lf 3195205) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 61026049777679) (lf 6715326490739862650896) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 9298059827641410191404) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389500973) (lf 1099008061853302892) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182836931262867980292) (lf 3309943) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702591025301) (lf 92369580261406) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856315822162) (lf 882790748243132424) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16980549861) (lf 1153022669072302092) (lf 16980549861) (lf 16980549861))) (node (node (lf 15100780689) (lf 14227767363) (lf 15100780689) (lf 15100780689)) (node (lf 1564827) (lf 112163071557696) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 1130538756333289492) (lf 6241820701) (lf 6241820701)) (node (lf 1040507) (lf 9076861016248450646038) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9740205152083120300038) (lf 3440925) (lf 1153052359644790852) (lf 9740205152083120300038)) (node (lf 101716168335497) (lf 963880277192015939) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 7527046293573482151976) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1130522266879852612) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 3424597) (lf 87420906365063) (lf 87420906365063)) (node (lf 385069) (lf 6715389541134645952528) (lf 385069) (lf 385069)) (node (lf 5436448785) (lf 9371864819434403758126) (lf 5436448785) (lf 5436448785)) (node (lf 9298226494919463764140) (lf 1152998479547695112) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10256777044238822162438) (lf 3506559) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93694038668630720082395158) (lf 100066832859176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 140754333794312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798732086116386258998) (lf 6789149494732342476814) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1351717) (lf 918820090991370268) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 139651667968076) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 1071941933532561430) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054703836) (lf 8560172045895129923620) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 286739) (lf 17249050849) (lf 8560118003799113007142) (lf 286739)) (node (lf 30239321546759) (lf 900812295390167080) (lf 30239321546759) (lf 30239321546759)) (node (lf 17114325175) (lf 9371702679952213475356) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348688) (lf 1071946881670430756) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1155085) (lf 3326247) (lf 9076843038133824847960) (lf 1155085)) (node (lf 15771984011) (lf 1144052852273938499) (lf 15771984011) (lf 15771984011)) (node (lf 119310502109321) (lf 7084369471799921393704) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 138004682096720) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435957263) (lf 3440993) (lf 5435957263) (lf 5435957263)) (node (lf 92487031301390908245950482) (lf 9297978747454954586128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632900) (lf 9298167919530025418806) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7315726417) (lf 882780299124572168) (lf 7315726417) (lf 7315726417))) (node (node (lf 1269899) (lf 1143993478645571600) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651826838) (lf 98967723868206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905638600) (lf 738675560569667598) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17249001717) (lf 6125057704176870785044) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 7969876246530466807864) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 864786796906020910) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 46734412161093) (lf 9298077833243826683932) (lf 46734412161093) (lf 46734412161093)) (node (lf 942115) (lf 1130533259983028262) (lf 942115) (lf 942115))) (node (node (lf 112709673787531) (lf 3359035) (lf 112709673787531) (lf 112709673787531)) (node (lf 129753983303820) (lf 5829873768000938803216) (lf 129753983303820) (lf 129753983303820)) (node (lf 59928551661581) (lf 7379481350381815316524) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 140751984877656) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 3309929) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 94568469331996) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206549) (lf 9372081014206750490710) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329300533) (lf 9076842994153359736840) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671546511) (lf 12214255651) (lf 10671546511) (lf 10671546511)) (node (lf 106115288703145) (lf 123157382692916) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056403) (lf 1130537656418992142) (lf 2056403) (lf 2056403)) (node (lf 17248887001) (lf 738672807629848598) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 10134610055) (lf 3211535) (lf 1062957271447371844) (lf 10134610055)) (node (lf 2751766537) (lf 864791194952532022) (lf 2751766537) (lf 2751766537)) (node (lf 125358554284229) (lf 8264952079822667284510) (lf 125358554284229) (lf 125358554284229)) (node (lf 7852597349) (lf 1130534360702631992) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603766799) (lf 3342661) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015105872015) (lf 7822131135164449013776) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 9298167914032467279916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 140753327317100) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319124) (lf 100066161770526) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564384979) (lf 1130522262853320712) (lf 14564384979) (lf 14564384979)) (node (lf 16443547829) (lf 1062926485121794060) (lf 16443547829) (lf 16443547829))) (node (node (lf 123155906789520) (lf 15033172003) (lf 123155906789520) (lf 123155906789520)) (node (lf 2056371) (lf 138551351017536) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 1130494776001740822) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 747687703466000420) (lf 2056427) (lf 2056427)))) (node (node (node (lf 110512261111943) (lf 3359007) (lf 1071975465952673872) (lf 110512261111943)) (node (lf 128105521160357) (lf 963882476215304259) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 9297933724652820332584) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 1062957274601717828) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671497359) (lf 3424599) (lf 10671497359) (lf 10671497359)) (node (lf 4362461201) (lf 8264916043329066860560) (lf 4362461201) (lf 4362461201)) (node (lf 6510223377) (lf 7822239241346715402292) (lf 6510223377) (lf 6510223377)) (node (lf 8523735143) (lf 6051207670890045292552) (lf 8523735143) (lf 8523735143))) (node (node (lf 118209782145171) (lf 702640711203520528) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 116559507521576) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 738675560435449868) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880279) (lf 1153022669206519822) (lf 16577880279) (lf 16577880279))) (node (node (lf 88255274414894044227608610) (lf 756694358199435294) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592311) (lf 139652204838996) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 140747891458070) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902398014) (lf 1044925280483409956) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204359) (lf 1157564759124213952) (lf 9002893904764476096550) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 783720904101576748) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 9371810785588483047582) (lf 9371720694350722990108) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17248821471) (lf 140754334023716) (lf 17248821471) (lf 17248821471))) (node (node (lf 42333143965709) (lf 3244337) (lf 1153051261475323992) (lf 42333143965709)) (node (lf 3020251149) (lf 94567664025616) (lf 3020251149) (lf 3020251149)) (node (lf 5167996939) (lf 9297978760649094119464) (lf 5167996939) (lf 5167996939)) (node (lf 2023655) (lf 17181139024) (lf 2023655) (lf 2023655))) (node (node (lf 79724190736521) (lf 3539297) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 9298023783451228373008) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 9298077853035035983936) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913395) (lf 1153029265873731592) (lf 7986913395) (lf 7986913395))) (node (node (lf 10478164998020038606868) (lf 10603749406) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 31339772813353) (lf 112161863598126) (lf 31339772813353) (lf 31339772813353)) (node (lf 680011) (lf 1130504671069667342) (lf 680011) (lf 680011)) (node (lf 17249001705) (lf 1153011674492731412) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 78582687194285503361908741) (lf 3383707) (lf 1044936275599687736) (lf 78582687194285503361908741)) (node (lf 1384489) (lf 918829992434565166) (lf 1384489) (lf 1384489)) (node (lf 97926681115943860034904130) (lf 9298122869240100470812) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 1130537658029604902) (lf 1925349) (lf 1925349))) (node (node (lf 95118293082253) (lf 3350935) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 6641530507245635469328) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939109294114947084) (lf 7379508371979579588652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 1071984265065775208) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3178869) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 105563585773596) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 698139315229851656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724936101522781667380) (lf 1153052355618258952) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 8191210140077751713934) (lf 12886237248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 499739) (lf 109963377180726) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 1130493676355878932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153056760913527000) (lf 1153011674626949142) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1237127) (lf 3277077) (lf 8560262135479863541828) (lf 1237127)) (node (lf 57727112224777) (lf 963870381587324982) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646727) (lf 8265105202209998159902) (lf 1646727) (lf 1646727)) (node (lf 7315693637) (lf 1130538758749208632) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961376916589078724614) (lf 3342667) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1071961176664260774) (lf 6715371526736136437776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1958111) (lf 7084369475098456277038) (lf 1958111) (lf 1958111)) (node (lf 139104127590605) (lf 140754334629998) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 116560313360530) (lf 3441021) (lf 116560313360530) (lf 116560313360530)) (node (lf 65424767508531) (lf 116558836432926) (lf 65424767508531) (lf 65424767508531)) (node (lf 14564384919) (lf 1130533257969762312) (lf 14564384919) (lf 14564384919)) (node (lf 139104664330421) (lf 1153040261258608652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 303139) (lf 16912449603) (lf 303139) (lf 303139)) (node (lf 1126004372394033306) (lf 117661166649416) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 14832804045) (lf 1130511268676403222) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050138345532) (lf 9076545771971115532324) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 109962438189190) (lf 3522847) (lf 1071984262045827152) (lf 109962438189190)) (node (lf 1044928033423917192) (lf 1144026466477916236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852041) (lf 7379481348182792060968) (lf 48933703852041) (lf 48933703852041)) (node (lf 9003074085041038983332) (lf 1130537660042870852) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11745222795) (lf 3277145) (lf 11745222795) (lf 11745222795)) (node (lf 3020234769) (lf 7084333429808762830864) (lf 3020234769) (lf 3020234769)) (node (lf 16309199059) (lf 7822320306140008218676) (lf 16309199059) (lf 16309199059)) (node (lf 17114718443) (lf 738665111048454152) (lf 17114718443) (lf 17114718443))) (node (node (lf 118209782145159) (lf 774698305241579536) (lf 118209782145159) (lf 118209782145159)) (node (lf 135802102669463) (lf 139649252048936) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549291054346977352) (lf 882790748511567884) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 17114783927) (lf 140747018469390) (lf 17114783927) (lf 17114783927))) (node (node (lf 99517413531813) (lf 900806791725080606) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 138553498501216) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 1130494776941264932) (lf 17114603743) (lf 17114603743)) (node (lf 141304358887615) (lf 1107975676206120996) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 90117) (lf 9408965512754617893054) (lf 8781695104366632828964) (lf 90117)) (node (lf 8412526040113757855906) (lf 1134996726899245086) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341855) (lf 8264852999531353325596) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 90168208523300) (lf 2089183) (lf 2089183))) (node (node (lf 5033287691) (lf 3309861) (lf 1108015258624950352) (lf 5033287691)) (node (lf 3154485291) (lf 1144030862041055299) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 6715425583125804515368) (lf 14564270277) (lf 14564270277)) (node (lf 7986864231) (lf 118757658394704) (lf 7986864231) (lf 7986864231))) (node (node (lf 6420178585566483398790) (lf 3440987) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362412049) (lf 9371729694952907980816) (lf 4362412049) (lf 4362412049)) (node (lf 1089988771796639890) (lf 9298167918430513791028) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16040911023) (lf 6789149491433807593480) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870386419851398) (lf 900799095143686160) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802505322663) (lf 109962706092076) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509769) (lf 1130531059214909452) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421687) (lf 9076861011850404134926) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 89070240874630) (lf 3227907) (lf 8560262118987189125158) (lf 89070240874630)) (node (lf 96218610196615) (lf 900814488306475052) (lf 96218610196615) (lf 96218610196615)) (node (lf 17248559295) (lf 8264961085922410414108) (lf 17248559295) (lf 17248559295)) (node (lf 942181) (lf 91269867634726) (lf 942181) (lf 942181))) (node (node (lf 42334217805837) (lf 3424565) (lf 9076861061328427384936) (lf 42334217805837)) (node (lf 59926403915789) (lf 109960827043856) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 7822320299542938452008) (lf 1925323) (lf 1925323)) (node (lf 15638257865) (lf 1062968269717995608) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 3309923) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 7822338300747308433424) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007239381) (lf 8265105227498765598796) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880275) (lf 1107960283043332104) (lf 16577880275) (lf 16577880275))) (node (node (lf 14832345229) (lf 11543273516) (lf 14832345229) (lf 14832345229)) (node (lf 1405158271937314856) (lf 139649654702126) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 2056413) (lf 1130522263255973902) (lf 2056413) (lf 2056413)) (node (lf 16577667257) (lf 1153022669609173012) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1543626759) (lf 3293449) (lf 9076861034940148318264) (lf 1543626759)) (node (lf 3825541159) (lf 1135002771931029550) (lf 3825541159) (lf 3825541159)) (node (lf 117111747322053) (lf 9297915704756752678942) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 1130511270958104632) (lf 1892515) (lf 1892515))) (node (node (lf 918820095555379338) (lf 3522881) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 7449468943) (lf 9371648630159615164432) (lf 7449468943) (lf 7449468943)) (node (lf 130306960629957) (lf 7822284272944942678060) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 140753058881640) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46731190509573) (lf 3211639) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322573461) (lf 123155772080156) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106587159) (lf 1130494775062216712) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443662517) (lf 666609716033650700) (lf 16443662517) (lf 16443662517))) (node (node (lf 15100797073) (lf 13691543628) (lf 15100797073) (lf 15100797073)) (node (lf 94905178124558540946620442) (lf 138550679928886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 1062934734143586324) (lf 6510321693) (lf 6510321693)) (node (lf 1153055660596461752) (lf 140747555340310) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 9740205138888510980100) (lf 3326231) (lf 1153049061109858372) (lf 9740205138888510980100)) (node (lf 101716168335525) (lf 1008911876090257472) (lf 101716168335525) (lf 101716168335525)) (node (lf 1892487) (lf 6641602578033813061672) (lf 1892487) (lf 1892487)) (node (lf 107598678076773038304034852) (lf 138001863278660) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 87420906365067) (lf 3539277) (lf 87420906365067) (lf 87420906365067)) (node (lf 3154485289) (lf 9371702673355143708688) (lf 3154485289) (lf 3154485289)) (node (lf 44535388905489) (lf 9371810776238875213870) (lf 44535388905489) (lf 44535388905489)) (node (lf 1135037413930598572) (lf 5239505895649074839560) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47830836371463) (lf 3383707) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424633258007) (lf 94569274638376) (lf 65424633258007) (lf 65424633258007)) (node (lf 14967038103) (lf 1107970729612066824) (lf 14967038103) (lf 14967038103)) (node (lf 69826975162455) (lf 6789077437138304417806) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1368227) (lf 756694358065217564) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 117661435084876) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 1130531059885998102) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606975724) (lf 1153022670682914852) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 548871) (lf 17249067233) (lf 9076861023945032040484) (lf 548871)) (node (lf 1368103) (lf 783718705078321192) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 7527028272577902870556) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600517712) (lf 1130531060825522212) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11476787339) (lf 3227943) (lf 140753998102608) (lf 11476787339)) (node (lf 15772000427) (lf 1135030262339436640) (lf 15772000427) (lf 15772000427)) (node (lf 14564270217) (lf 8264952085320225423400) (lf 14564270217) (lf 14564270217)) (node (lf 16040927463) (lf 129752774836304) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898509) (lf 3318163) (lf 44531361898509) (lf 44531361898509)) (node (lf 11215908652483279650832) (lf 9371756716550672252944) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 48933972254741) (lf 8265060179407863906358) (lf 48933972254741) (lf 48933972254741)) (node (lf 909421) (lf 1153012773199069192) (lf 909421) (lf 909421))) (node (node (lf 1286299) (lf 963849490866397200) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651925158) (lf 123156845821996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 140754333827084) (lf 15101272277) (lf 15101272277)) (node (lf 140204310192311) (lf 6789077440436839301140) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630585349) (lf 3326211) (lf 1153051258119880742) (lf 4630585349)) (node (lf 100617059360903) (lf 963864884029186092) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 9298023790048298139676) (lf 614467) (lf 614467)) (node (lf 843843) (lf 1044926383417786406) (lf 843843) (lf 843843))) (node (node (lf 81000834017453136398098442) (lf 3211577) (lf 1153055660864077932) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 123154966773776) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 9372080988917983051816) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241449) (lf 1130537661385048152) (lf 15638241449) (lf 15638241449))) (node (node (lf 10134659219) (lf 3178857) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 9372080975723843518480) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 9372081013107238862932) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 1153040260990173192) (lf 2007157) (lf 2007157))) (node (node (lf 10551960965571011592206) (lf 12080021539) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288719529) (lf 112162266251316) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056415) (lf 1130533258372415502) (lf 2056415) (lf 2056415)) (node (lf 16443580633) (lf 9003056024455457079316) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 10134560903) (lf 3244301) (lf 1153055657374416952) (lf 10134560903)) (node (lf 57728185999399) (lf 963869282075697204) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026937276964864197) (lf 7379481342685233922078) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1089999768121016482) (lf 1130531062167699512) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 7084261372214724771856) (lf 96218744414351) (lf 96218744414351)) (node (lf 990904631520952460) (lf 9371846803936382615596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315497005) (lf 1130537662727225452) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182981059645083369476) (lf 3342711) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702322458773) (lf 94568603549726) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996333166656897046) (lf 85221278613512) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16980549845) (lf 882782498147827724) (lf 16980549845) (lf 16980549845))) (node (node (lf 15101075613) (lf 14362001443) (lf 15101075613) (lf 15101075613)) (node (lf 2056383) (lf 116561118134336) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 140754333892628) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 1153052356557783062) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9740205152083120300036) (lf 3473693) (lf 1153055658179723332) (lf 9740205152083120300036)) (node (lf 128105521160359) (lf 1135017065582231619) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852101) (lf 7822194198753371848744) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 1044942872669356059) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387271) (lf 3473749) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362461225) (lf 7084324422609508073488) (lf 4362461225) (lf 4362461225)) (node (lf 6510223433) (lf 9298113871936450363438) (lf 6510223433) (lf 6510223433)) (node (lf 1135037413527748780) (lf 639585919246123016) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10256777044239291965446) (lf 3539327) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 93696104730989123407855654) (lf 105564391079976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 698136016963354636) (lf 1777753) (lf 1777753)) (node (lf 13798700558169410289718) (lf 747675608838094862) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 29140078370853) (lf 954848888547205148) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107757) (lf 117661971955796) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 1130534358420930582) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 8781532974780047196196) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548883) (lf 17249050817) (lf 9002839861568947552294) (lf 548883)) (node (lf 30239724199943) (lf 1008898686447255592) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819226783) (lf 6420241642551826022428) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457315920) (lf 1130537657895387172) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 15944059559947) (lf 3162411) (lf 1153049062452035672) (lf 15944059559947)) (node (lf 8633859947400709554314) (lf 85771570872336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296242312) (lf 7379517376979811090472) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577847527) (lf 138005084799056) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140957193) (lf 3473761) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 7379562399781945344016) (lf 12282405043) (lf 12282405043)) (node (lf 102762089264516544363790356) (lf 9371954895824997842998) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 893033) (lf 7969876220142187741192) (lf 893033) (lf 893033))) (node (node (lf 1286173) (lf 10940022812) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 100067235512366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 747682759824424974) (lf 778333) (lf 778333)) (node (lf 16577896681) (lf 738671708118220820) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 8560172056890246201400) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 864786790463569966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042086981) (lf 9371864809538799108124) (lf 55531042086981) (lf 55531042086981)) (node (lf 548899) (lf 1071947981182058534) (lf 548899) (lf 548899))) (node (node (lf 95118293049483) (lf 3391803) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062944631225090188) (lf 6198808649475800924176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947140) (lf 7895990184446622285868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 140754334449752) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3342697) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 95667980976156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 17181925403) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 1153049057083326472) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12819095703) (lf 12215148598) (lf 12819095703) (lf 12819095703)) (node (lf 12953526453) (lf 138550545711156) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 1130538755930636302) (lf 1728667) (lf 1728667)) (node (lf 17248886969) (lf 8560027923010472411158) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11208351879) (lf 3244303) (lf 1098986069003206724) (lf 11208351879)) (node (lf 7046766629) (lf 900819991971561526) (lf 7046766629) (lf 7046766629)) (node (lf 125358554316997) (lf 9371765731446508404766) (lf 125358554316997) (lf 125358554316997)) (node (lf 7047258181) (lf 1098979474550980664) (lf 7047258181) (lf 7047258181))) (node (node (lf 25840603750411) (lf 3408201) (lf 25840603750411) (lf 25840603750411)) (node (lf 131404458746023) (lf 9297870661063897497616) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097415308) (lf 9371954890327439704108) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639757) (lf 140754334613612) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136348821) (lf 3375485) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098977826827436180) (lf 105563719991326) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748119) (lf 1044920334828765192) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443416757) (lf 1098955282677628940) (lf 16443416757) (lf 16443416757))) (node (node (lf 123158188507292) (lf 15033720928) (lf 123158188507292) (lf 123158188507292)) (node (lf 1400987) (lf 139650862661696) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 828747553654112278) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 7969741127546529169444) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110512261177481) (lf 3408159) (lf 1108004263508508752) (lf 110512261177481)) (node (lf 128104447385737) (lf 1008918473160097859) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 6641611585233067819048) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 1130533261996294212) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745239183) (lf 3490135) (lf 11745239183) (lf 11745239183)) (node (lf 532527) (lf 9297933711458680799248) (lf 532527) (lf 532527)) (node (lf 1728595) (lf 8264961099116549947444) (lf 1728595) (lf 1728595)) (node (lf 8523735087) (lf 1153003977105915912) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615985488007) (lf 711647910458277904) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015777091751) (lf 117659019165736) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 1130493675819008012) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880247) (lf 972855590743834638) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274378863047984037892) (lf 783713201077731358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 123159664394326) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 140747555692566) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544365527102) (lf 1062939679261327396) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 1153029267886997542) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 810742501865848876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 7895990175650529263644) (lf 1581121) (lf 1581121)) (node (lf 17248821469) (lf 828753601303609382) (lf 17248821469) (lf 17248821469))) (node (node (lf 42334217707533) (lf 3309873) (lf 1153052360986968152) (lf 42334217707533)) (node (lf 7315234859) (lf 95667175669776) (lf 7315234859) (lf 7315234859)) (node (lf 12175328511995280900106) (lf 9371765736944066543656) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577781927) (lf 17180876880) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956877) (lf 3162467) (lf 9731956877) (lf 9731956877)) (node (lf 16308953267) (lf 7527172381168909221904) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771155) (lf 7896161332227578953792) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986896979) (lf 972852292208951304) (lf 7986896979) (lf 7986896979))) (node (node (lf 10478164998020038606860) (lf 11275624488) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35737953558569) (lf 116559910174766) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 882790748645785614) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249001689) (lf 6789149498030877360148) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1105927) (lf 3178761) (lf 140749837041720) (lf 1105927)) (node (lf 2751782949) (lf 918829986596020270) (lf 2751782949) (lf 2751782949)) (node (lf 97926090784102505085681668) (lf 9371954881531346681884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 1130538757541249062) (lf 1990885) (lf 1990885))) (node (node (lf 112710479126669) (lf 3375425) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468879) (lf 6715317483540607893520) (lf 3154468879) (lf 3154468879)) (node (lf 100344827939109294114897932) (lf 9297969755648862617644) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 1130534363923857512) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004465171) (lf 3195253) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 109961632350236) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 698140414741495816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724904574675183108148) (lf 1153055654153191432) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671595665) (lf 12885450816) (lf 10671595665) (lf 10671595665)) (node (lf 1007677) (lf 112162400469046) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 747682760227078164) (lf 1810525) (lf 1810525)) (node (lf 1153056760913526968) (lf 6789149499130388987926) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1368199) (lf 3162391) (lf 9002983993249698086980) (lf 1368199)) (node (lf 3825541129) (lf 1008906383028650038) (lf 3825541129) (lf 3825541129)) (node (lf 15503909065) (lf 9298122870339612098590) (lf 15503909065) (lf 15503909065)) (node (lf 7315693605) (lf 140749837656120) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448974183116652550) (lf 3375437) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071952929991475342) (lf 7084306408210998558736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1826959) (lf 7379517380278345973806) (lf 1826959) (lf 1826959)) (node (lf 139104127590573) (lf 1130538762775740532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 116560313417877) (lf 3473789) (lf 116560313417877) (lf 116560313417877)) (node (lf 34638441930775) (lf 117658348077086) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 1071941932593037320) (lf 135804250415255) (lf 135804250415255)) (node (lf 134705544077493) (lf 9076842996352382992396) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 319523) (lf 17046683683) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 123158724870216) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 85222218137622) (lf 16980353237) (lf 16980353237)) (node (lf 114852565098911132447113276) (lf 1153012775078117412) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 109962438246537) (lf 3178789) (lf 1108013059601662032) (lf 109962438246537)) (node (lf 8560118005452542083208) (lf 1144026463994478659) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 7895990182247599030312) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 1130538759554515012) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911367) (lf 3293529) (lf 96217938911367) (lf 96217938911367)) (node (lf 368681) (lf 7379481334988652527632) (lf 368681) (lf 368681)) (node (lf 14295916691) (lf 9298059832039456702516) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 7969732104954111623176) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 819742003734659206) (lf 783715955024183312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 95669054717996) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054346960968) (lf 1130511268005314572) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16577781975) (lf 8707836058382994440206) (lf 16577781975) (lf 16577781975))) (node (node (lf 125905692598437) (lf 918823944785068062) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309023) (lf 139653010145376) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 828752501791981604) (lf 15101321375) (lf 15101321375)) (node (lf 9445881521099734106334) (lf 140748494864420) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 155653) (lf 17249067261) (lf 9003056033251550101540) (lf 155653)) (node (lf 1026915284316102818) (lf 1134993975838007326) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953575607) (lf 9371657643955939688476) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 137999715794980) (lf 1826975) (lf 1826975))) (node (node (lf 9597722763) (lf 3326245) (lf 140753326932048) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 1008923970718318659) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638012101) (lf 7084360464600666636328) (lf 15638012101) (lf 15638012101)) (node (lf 7449927719) (lf 138003205521488) (lf 7449927719) (lf 7449927719))) (node (node (lf 1187857) (lf 3473755) (lf 1187857) (lf 1187857)) (node (lf 532521) (lf 7084360451406527102992) (lf 532521) (lf 532521)) (node (lf 1744981) (lf 9371954894725486215220) (lf 1744981) (lf 1744981)) (node (lf 17114718383) (lf 747672310303211528) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269787) (lf 918813493921341456) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 112161729380396) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272279) (lf 1062934733606715404) (lf 15101272279) (lf 15101272279)) (node (lf 135805995245751) (lf 1153052356020912142) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 872488965) (lf 3260675) (lf 1153040263003439142) (lf 872488965)) (node (lf 127005338443943) (lf 918828892922937388) (lf 127005338443943) (lf 127005338443943)) (node (lf 17248559289) (lf 9297978754052024352796) (lf 17248559289) (lf 17248559289)) (node (lf 827459) (lf 137999850012710) (lf 827459) (lf 827459))) (node (node (lf 80999653353768227677749252) (lf 3359031) (lf 1153051262549065832) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 112159850332176) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 9298059825442386935848) (lf 1663115) (lf 1663115)) (node (lf 15638257833) (lf 1130533263338471512) (lf 15638257833) (lf 15638257833))) (node (node (lf 1543675923) (lf 3342691) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 9298077826646756917264) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510599237781) (lf 9371909871923351961676) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880243) (lf 140746615816200) (lf 16577880243) (lf 16577880243))) (node (node (lf 990878240020267148) (lf 11677319203) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719541) (lf 100067638165556) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 1044920335231418382) (lf 1810587) (lf 1810587)) (node (lf 17248985321) (lf 972858889278717972) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 1153051259327840312) (lf 2617368583)) (node (lf 2751782921) (lf 819754099167117364) (lf 2751782921) (lf 2751782921)) (node (lf 125907840344261) (lf 7084324430306089467934) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 101165472284728) (lf 1990891) (lf 1990891))) (node (node (lf 918828891648401546) (lf 3547567) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 25841409253391) (lf 6420178585559972954128) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 8265006130714777223212) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501029) (lf 140754334580840) (lf 8389501029) (lf 8389501029))) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 138548935098396) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 828747552714588168) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576213) (lf 738667310071709708) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 15101075615) (lf 13690830915) (lf 15101075615) (lf 15101075615)) (node (lf 1564851) (lf 139650191573046) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 1130533258775068692) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 1153040261929697302) (lf 2056315) (lf 2056315)))) (node (node (node (lf 79791760605864921497911300) (lf 3375389) (lf 9076861041537218084932) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 1135012667535679552) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503908999) (lf 7084324435803647606824) (lf 15503908999) (lf 15503908999)) (node (lf 15906709733) (lf 972885277557686299) (lf 15906709733) (lf 15906709733))) (node (node (lf 96216999387275) (lf 3375445) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362461229) (lf 6420241635954756255760) (lf 4362461229) (lf 4362461229)) (node (lf 6510223437) (lf 9298059828740921819182) (lf 6510223437) (lf 6510223437)) (node (lf 1067481769849749676) (lf 630578719991365640) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447049751) (lf 3408255) (lf 47832447049751) (lf 47832447049751)) (node (lf 65425170161703) (lf 95668786282536) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068439) (lf 1130538755527983112) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826975031351) (lf 738668409583337486) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1400995) (lf 783715955829489692) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 123158993305676) (lf 4094074909) (lf 4094074909)) (node (lf 9298167940976408625308) (lf 1062934734277804054) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153060609606975708) (lf 882795692287361060) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 155659) (lf 17249067201) (lf 1153051257985663012) (lf 155659)) (node (lf 30239724216359) (lf 810740302842593320) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 8264898035527627112476) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 1062939682415673380) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624270987) (lf 3260711) (lf 8707908156658962727000) (lf 13624270987)) (node (lf 11745452171) (lf 1144037459110920259) (lf 11745452171) (lf 11745452171)) (node (lf 15638012041) (lf 9297969753449839362088) (lf 15638012041) (lf 15638012041)) (node (lf 16577798375) (lf 138004547862608) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140973577) (lf 3375457) (lf 1140973577) (lf 1140973577)) (node (lf 1466419) (lf 7527091316375616405520) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 8265096208204882935862) (lf 64327403610133) (lf 64327403610133)) (node (lf 909417) (lf 8560117987306438590472) (lf 909417) (lf 909417))) (node (node (lf 1302683) (lf 1134996725959720976) (lf 1302683) (lf 1302683)) (node (lf 9076653869361651925142) (lf 138550008840236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 698140415144149006) (lf 14564368585) (lf 14564368585)) (node (lf 135805189939383) (lf 9002686729286012026900) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1153052357631524902) (lf 1409392645)) (node (lf 127005875364007) (lf 1144008871808360492) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 7822338307344378200092) (lf 680003) (lf 680003)) (node (lf 876611) (lf 1130531060959739942) (lf 876611) (lf 876611))) (node (node (lf 81000834017453136398098436) (lf 3277113) (lf 1153056760375722092) (lf 81000834017453136398098436)) (node (lf 95119165653132) (lf 138548129792016) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535388872717) (lf 6715398563727063498796) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638012073) (lf 140751984590875) (lf 15638012073) (lf 15638012073))) (node (node (lf 12013707411) (lf 3211625) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 86871887822876) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 9298167937122211463254) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329415253) (lf 8707908112678497615880) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10551960982613777399830) (lf 12080930868) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953526455) (lf 116560312827956) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 1071941932995690510) (lf 1826971) (lf 1826971)) (node (lf 16443580601) (lf 9076861015148939018260) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11208302727) (lf 3326221) (lf 972885277557784644) (lf 11208302727)) (node (lf 57727112241161) (lf 1008905283517022260) (lf 57727112241161) (lf 57727112241161)) (node (lf 116561924391109) (lf 7895990176750040891422) (lf 116561924391109) (lf 116561924391109)) (node (lf 1876069) (lf 1062950677531951160) (lf 1876069) (lf 1876069))) (node (node (lf 17043571204107) (lf 3260741) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403384971431) (lf 7379409277394614468624) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062962225558880396) (lf 9371900847131911159852) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68726792429645) (lf 1108015261108060268) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (node (lf 828761849185206420) (lf 95668115193886) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038939215151126) (lf 137997836746760) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 972854491232206860) (lf 16980549813) (lf 16980549813))) (node (node (lf 15101075601) (lf 14362632278) (lf 15101075601) (lf 15101075601)) (node (lf 1466539) (lf 117660629778496) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 738675561106538518) (lf 6241755165) (lf 6241755165)) (node (lf 2089211) (lf 1153055655092715542) (lf 2089211) (lf 2089211)))) (node (node (node (lf 92918464454791) (lf 3490077) (lf 1044953867785797712) (lf 92918464454791)) (node (lf 128104447402121) (lf 1144024264971190339) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 7895981175048344272936) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 1044942876092203076) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731956871) (lf 3359063) (lf 9731956871) (lf 9731956871)) (node (lf 3154452497) (lf 7379472327789397770256) (lf 3154452497) (lf 3154452497)) (node (lf 53331750363153) (lf 8265105211006091182126) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 1152999579059339272) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488019) (lf 10939924496) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 109962437656616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 698139315498287116) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798732086115580952630) (lf 9002758783581515202574) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 55528894275589) (lf 1134992876326379548) (lf 55528894275589) (lf 55528894275589)) (node (lf 8389107741) (lf 123159530176596) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 1130537656955863062) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902529118) (lf 1153029267752779812) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224555201) (lf 9076626837863919976486) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1134999476013858856) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325167) (lf 7084324429206577840156) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401323098192) (lf 1130538757407031332) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 42333143932939) (lf 3195179) (lf 9003074076237361938520) (lf 42333143932939)) (node (lf 1417261) (lf 86871082516496) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 7896026211044618059816) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 135250333057104) (lf 1958119) (lf 1958119))) (node (node (lf 5435957261) (lf 3490145) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 7527136352371890192400) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 9298059838636526469184) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 893009) (lf 8560172030501967134728) (lf 893009) (lf 893009))) (node (node (lf 10478020865789331144716) (lf 10469531676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1515577) (lf 105564793733166) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 1130494775464869902) (lf 761931) (lf 761931)) (node (lf 16577896665) (lf 8560027921910960783380) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 1153029269094957112) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 900815593925050414) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734412128261) (lf 9298113862040845713436) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 1130534359494672422) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112710479093899) (lf 3506491) (lf 112710479093899) (lf 112710479093899)) (node (lf 129753983254668) (lf 6346382602065745772560) (lf 129753983254668) (lf 129753983254668)) (node (lf 100344237589254090412032012) (lf 8264925065921484406828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 1062977065811017832) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 3285391) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337380) (lf 98966515908636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406084) (lf 698134917183275016) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101522781798484) (lf 9076861008551869251592) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14966579351) (lf 12214362166) (lf 14966579351) (lf 14966579351)) (node (lf 12416622761) (lf 139650057355316) (lf 12416622761) (lf 12416622761)) (node (lf 2056395) (lf 140754333843470) (lf 2056395) (lf 2056395)) (node (lf 17248755897) (lf 9002749780780306956310) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 1171591) (lf 3260687) (lf 1107993268392165444) (lf 1171591)) (node (lf 31338833158153) (lf 918834390481076278) (lf 31338833158153) (lf 31338833158153)) (node (lf 1761481) (lf 9371810767442782191646) (lf 1761481) (lf 1761481)) (node (lf 7047258149) (lf 1130537659237564472) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750407) (lf 3457353) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384938639) (lf 9371657637358869921808) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958091) (lf 9372080991117006307372) (lf 1958091) (lf 1958091)) (node (lf 139104127639725) (lf 1099009161364930670) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 98966516703378) (lf 3391869) (lf 98966516703378) (lf 98966516703378)) (node (lf 1098979476296204436) (lf 109961766567966) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967054551) (lf 1130531058946473992) (lf 14967054551) (lf 14967054551)) (node (lf 139104664461525) (lf 140746884251660) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 123158188507280) (lf 15033172035) (lf 123158188507280) (lf 123158188507280)) (node (lf 2056363) (lf 112163608428616) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 1130504671606538262) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 8560036937906308562980) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 92368641532038) (lf 3440927) (lf 140751984590928) (lf 92368641532038)) (node (lf 828755251310133384) (lf 1135019267223158860) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259970569) (lf 6715398561528040243240) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1071964473856475204) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911371) (lf 3539287) (lf 96217938911371) (lf 96217938911371)) (node (lf 385041) (lf 9371720687753653223440) (lf 385041) (lf 385041)) (node (lf 5839167571) (lf 7527136372163099492404) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324271) (lf 6125057697579801018376) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118208171532423) (lf 756694357259911184) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107859607) (lf 123156577386536) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549291054346977364) (lf 747682759690207244) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17114783975) (lf 1044913185855504398) (lf 17114783975) (lf 17114783975))) (node (node (lf 88255274414891845003001860) (lf 819744752982736926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 138552827412566) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 140754333909014) (lf 15101321431) (lf 15101321431)) (node (lf 115457101795695841518534718) (lf 1071946878650286116) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 972868784883367974) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 819749701120606252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592313) (lf 9297942725255005323292) (lf 4362592313) (lf 4362592313)) (node (lf 17248821465) (lf 1130504672680280102) (lf 17248821465) (lf 17248821465))) (node (node (lf 24740957888517) (lf 3277107) (lf 1153055659521900632) (lf 24740957888517)) (node (lf 3020201997) (lf 98965710602256) (lf 3020201997) (lf 3020201997)) (node (lf 1679563) (lf 8265006128515753967656) (lf 1679563) (lf 1679563)) (node (lf 1892519) (lf 17181925456) (lf 1892519) (lf 1892519))) (node (node (lf 9731956873) (lf 3195235) (lf 9731956873) (lf 9731956873)) (node (lf 16308920467) (lf 7822320286348798918672) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 9298122893429356281928) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 1044909887320621064) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663780156267462668) (lf 11274838056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953542185) (lf 117659421818926) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 1130511268139532302) (lf 1827037) (lf 1827037)) (node (lf 17249001657) (lf 9002758786880050085908) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 8560262128882793775160) (lf 1006706695)) (node (lf 31338833174565) (lf 954858789453594670) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 9372080982320913285148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 140748629696550) (lf 1876131) (lf 1876131))) (node (node (lf 112711552868493) (lf 3408193) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 7084252365015470014480) (lf 7449468971) (lf 7449468971)) (node (lf 130305886871749) (lf 8264961094718503436332) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 1130537662458789992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509587) (lf 3228021) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025331) (lf 112160655638556) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 738675560167014408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101521842143284) (lf 639588118269378572) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12953313437) (lf 13423108168) (lf 12953313437) (lf 12953313437)) (node (lf 516123) (lf 116560447045686) (lf 516123) (lf 516123)) (node (lf 6510321749) (lf 1130494775867523092) (lf 6510321749) (lf 6510321749)) (node (lf 1153056760913395896) (lf 1153022669743390742) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1122313) (lf 3211543) (lf 1153040265016705092) (lf 1122313)) (node (lf 7046897705) (lf 1144014371850010678) (lf 7046897705) (lf 7046897705)) (node (lf 14430052487) (lf 9371909846634584522782) (lf 14430052487) (lf 14430052487)) (node (lf 7852564549) (lf 140754334187576) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961448981879765196810) (lf 3391821) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1071961176664260750) (lf 7379454313390888255504) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1958031) (lf 7527091332868290822190) (lf 1958031) (lf 1958031)) (node (lf 130307497500845) (lf 140753864188020) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 123155906297886) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650899) (lf 1130534357481406472) (lf 16577650899) (lf 16577650899)) (node (lf 9298262528114529304756) (lf 9076861010750892507148) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 352291) (lf 17046986878) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 138551887888456) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 137998776270870) (lf 14832803997) (lf 14832803997)) (node (lf 141304224719085) (lf 828752496758816804) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1138699) (lf 3195173) (lf 140753058463824) (lf 1138699)) (node (lf 1044936279962468488) (lf 963886874261880899) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745161) (lf 8264925063722461151272) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 140750642249755) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 3342681) (lf 10671480967) (lf 10671480967)) (node (lf 4362444817) (lf 7527055287578597376016) (lf 4362444817) (lf 4362444817)) (node (lf 16309215443) (lf 9371846808334429126708) (lf 16309215443) (lf 16309215443)) (node (lf 16040943791) (lf 8560027915313891016712) (lf 16040943791) (lf 16040943791))) (node (node (lf 963857191810515078) (lf 819744752043212816) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968418983) (lf 98967589650476) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509781) (lf 85221547048972) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781943) (lf 9002983963562884136974) (lf 16577781943) (lf 16577781943))) (node (node (lf 125906229469349) (lf 918821190502998046) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341879) (lf 139654889193596) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 1130504672546062372) (lf 1827031) (lf 1827031)) (node (lf 9445881521099734106302) (lf 8560262117887677497380) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 548869) (lf 141304359002337) (lf 9076843009546522525732) (lf 548869)) (node (lf 1026919682362613922) (lf 1144001175226966046) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12953575599) (lf 6346436651858344083484) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 1130522264732368932) (lf 17114587295) (lf 17114587295))) (node (node (lf 11476770955) (lf 3162407) (lf 140753461166160) (lf 11476770955)) (node (lf 11745468587) (lf 1135024762163740739) (lf 11745468587) (lf 11745468587)) (node (lf 13490495625) (lf 7379508369780556333096) (lf 13490495625) (lf 13490495625)) (node (lf 7986798631) (lf 127553751547984) (lf 7986798631) (lf 7986798631))) (node (node (lf 9346855575561) (lf 3490139) (lf 9346855575561) (lf 9346855575561)) (node (lf 335889) (lf 7379508356586416799760) (lf 335889) (lf 335889)) (node (lf 64327135158293) (lf 9372080995515052818484) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144045712696983726) (lf 7969741112153366380552) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 237595) (lf 918813493921603600) (lf 237595) (lf 237595)) (node (lf 135801968320663) (lf 116559775957036) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384969) (lf 1130533258238197772) (lf 14564384969) (lf 14564384969)) (node (lf 140204310323415) (lf 6051207677487115059220) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1153049059096592422) (lf 1409359877)) (node (lf 100616656707719) (lf 918828887084392492) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441922744) (lf 7822284264148849655836) (lf 140750441922744) (lf 140750441922744)) (node (lf 827427) (lf 972868789379727398) (lf 827427) (lf 827427))) (node (node (lf 81000833945388945089052676) (lf 3424567) (lf 9076870070726705397868) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 116557896908816) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 8265060171711282511912) (lf 15772246155) (lf 15772246155)) (node (lf 128108608430249) (lf 1071975468972752984) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3422724115) (lf 3457381) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412517) (lf 9298113855443775946768) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771141) (lf 8265105231896812109908) (lf 134704738771141) (lf 134704738771141)) (node (lf 16309182643) (lf 8560262102494514708488) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302559) (lf 11678277678) (lf 1302559) (lf 1302559)) (node (lf 101717107974313) (lf 105565196386356) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827027) (lf 1130531059349127182) (lf 1827027) (lf 1827027)) (node (lf 17248985305) (lf 140747421122580) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 2617434119) (lf 3178765) (lf 1153052358839484472) (lf 2617434119)) (node (lf 7046766631) (lf 900818892459933748) (lf 7046766631) (lf 7046766631)) (node (lf 125908377215173) (lf 7379472335485979164702) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 138001057972280) (lf 1925283) (lf 1925283))) (node (node (lf 918828892453707914) (lf 3178821) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 61026049810471) (lf 6641539514444890226704) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 7896107278036934131756) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 1071986464089030764) (lf 8389501005) (lf 8389501005))) (node (node (lf 46732801122309) (lf 3277175) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702591025317) (lf 139648446742556) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003799) (lf 1130504670667014152) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576181) (lf 8560027917512914272268) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12953297041) (lf 14228414548) (lf 12953297041) (lf 12953297041)) (node (lf 1564843) (lf 109964048269376) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 1130537656821645332) (lf 8389369941) (lf 8389369941)) (node (lf 1024123) (lf 1153049058022850582) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9740205152082650513412) (lf 3391773) (lf 1153051260133146692) (lf 9740205152082650513412)) (node (lf 128104447402149) (lf 1144019866924638272) (lf 128104447402149) (lf 128104447402149)) (node (lf 126458200129670) (lf 7379472340983537303592) (lf 126458200129670) (lf 126458200129670)) (node (lf 16443580645) (lf 972885282054144068) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 3391829) (lf 9731956875) (lf 9731956875)) (node (lf 3154485265) (lf 6641602564839673528336) (lf 3154485265) (lf 3154485265)) (node (lf 53331750395921) (lf 9298077843139431333934) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135037413930401964) (lf 7969624018563054534664) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10256632915856606773254) (lf 3441023) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65424633159703) (lf 98967321215016) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650839) (lf 140747891343368) (lf 16577650839) (lf 16577650839)) (node (lf 13798732086116386390070) (lf 8560027918612425900046) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1466531) (lf 900805692213452828) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 138552156323916) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 1130533258909286422) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 7969876235535350530084) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 548875) (lf 141304358772929) (lf 9076870031144286797860) (lf 548875)) (node (lf 56628003282983) (lf 819747502097350696) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819292319) (lf 9297915703657241051164) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348696) (lf 1130533259848810532) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7453250302387237781643) (lf 3309863) (lf 8781695132953935151192) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 1144052854756982908) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 9371756729744811786280) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908967) (lf 130852286480464) (lf 1908967) (lf 1908967))) (node (node (lf 44531361898505) (lf 3408225) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421747) (lf 7822239221555506102288) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 9371909859828724056118) (lf 64327135043605) (lf 64327135043605)) (node (lf 909393) (lf 1153022668803866632) (lf 909393) (lf 909393))) (node (node (lf 1269907) (lf 1134986279256612880) (lf 1269907) (lf 1269907)) (node (lf 9076626847213796245654) (lf 139649520484396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 1130485979371716622) (lf 15101272265) (lf 15101272265)) (node (lf 9372058511608756486326) (lf 9076473705580984451092) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483134469) (lf 3375365) (lf 882806687403638840) (lf 2483134469)) (node (lf 127005338427527) (lf 819750800632234030) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 7896125283639350624284) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 1062940781927301158) (lf 942147) (lf 942147))) (node (node (lf 95117487743115) (lf 3309881) (lf 95117487743115) (lf 95117487743115)) (node (lf 129753983303844) (lf 139647641436176) (lf 129753983303844) (lf 129753983303844)) (node (lf 59928820162573) (lf 7084333445201925619756) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 140751985139800) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161191059) (lf 3260777) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 92369446043676) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 9371954913417183887446) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415221) (lf 8781695088973470040072) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960982613777399822) (lf 12080144436) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12416639145) (lf 117659824472116) (lf 12416639145) (lf 12416639145)) (node (lf 1728715) (lf 1130534357884059662) (lf 1728715) (lf 1728715)) (node (lf 16443449529) (lf 6125057705276382412822) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1122439) (lf 3162383) (lf 1044942872669454404) (lf 1122439)) (node (lf 3825541157) (lf 1144013269854871604) (lf 3825541157) (lf 3825541157)) (node (lf 125358017413317) (lf 7379508364282998194206) (lf 125358017413317) (lf 125358017413317)) (node (lf 7315726437) (lf 1130533261190987832) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204103) (lf 3293509) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403384971407) (lf 7526983229984559317008) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464460) (lf 8265105209906579554348) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792429613) (lf 1130538762238869612) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296319140) (lf 98966650126366) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12618104422856315822102) (lf 972862740790706184) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 16443547861) (lf 1044912086343876620) (lf 16443547861) (lf 16443547861))) (node (node (lf 105563720745104) (lf 14362001475) (lf 105563720745104) (lf 105563720745104)) (node (lf 1466523) (lf 123158187999296) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 747682760361295894) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 6789149506826970382372) (lf 2056435) (lf 2056435)))) (node (node (node (lf 110510650499207) (lf 3522845) (lf 1062968266563715152) (lf 110510650499207)) (node (lf 101716168319113) (lf 954875276826345539) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 8264916056523206393896) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 1130531062973005892) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938927759) (lf 3408215) (lf 96217938927759) (lf 96217938927759)) (node (lf 385065) (lf 7822194185559232315408) (lf 385065) (lf 385065)) (node (lf 5436416017) (lf 9298122879135705120814) (lf 5436416017) (lf 5436416017)) (node (lf 8523735147) (lf 1153002877594271752) (lf 8523735147) (lf 8523735147))) (node (node (lf 118208171532435) (lf 9664225296) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 112161460944936) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106603593) (lf 698140415009931276) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783987) (lf 1153012773601722382) (lf 17114783987) (lf 17114783987))) (node (node (lf 88253503491431971867082756) (lf 1144000075715338268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 138552693194836) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1130538756467507222) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529086) (lf 972867685371740196) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1138823) (lf 17248821441) (lf 1153022670817132582) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 1144006675268616232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114325151) (lf 7379472334386467536924) (lf 17114325151) (lf 17114325151)) (node (lf 15101321433) (lf 140748495478820) (lf 15101321433) (lf 15101321433))) (node (node (lf 24740957921293) (lf 3211569) (lf 9076861052532334362712) (lf 24740957921293)) (node (lf 3020251173) (lf 92368640737296) (lf 3020251173) (lf 3020251173)) (node (lf 7181279307) (lf 8264961092519480180776) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 138005219033168) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435957257) (lf 3514795) (lf 5435957257) (lf 5435957257)) (node (lf 16308936883) (lf 7822284257551779889168) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 7822338327135587500096) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 860241) (lf 9076680864566774104072) (lf 860241) (lf 860241))) (node (node (lf 10478164980977407000588) (lf 10940039198) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953558581) (lf 109962840309806) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 828747553117241358) (lf 778315) (lf 778315)) (node (lf 16577896633) (lf 8781388850795878055956) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 972878680488017976) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 900815587818102830) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55530505150469) (lf 9371900838335818137628) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892581) (lf 1098969578946330662) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835723) (lf 3522875) (lf 112711552835723) (lf 112711552835723)) (node (lf 1433647) (lf 6420169578360718196752) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 7084360466799689891884) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 1130533264412213352) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 100066027552796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117540287063797563540) (lf 698136016694919176) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936101522781798452) (lf 1153051256106614792) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12819095695) (lf 12885426211) (lf 12819095695) (lf 12819095695)) (node (lf 12953526441) (lf 105565330604086) (lf 12953526441) (lf 12953526441)) (node (lf 1663131) (lf 698140415546802196) (lf 1663131) (lf 1663131)) (node (lf 15638143161) (lf 9076536757075279380502) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 11208417415) (lf 3195157) (lf 140750642348100) (lf 11208417415)) (node (lf 57728185999397) (lf 954863182198366262) (lf 57728185999397) (lf 57728185999397)) (node (lf 1892553) (lf 7896125284738862252062) (lf 1892553) (lf 1892553)) (node (lf 7852630117) (lf 1107986673805738040) (lf 7852630117) (lf 7852630117))) (node (node (lf 81604190059559036492267526) (lf 3244363) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 855780147877691534) (lf 6346436645261274316816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663119) (lf 7379508373079091216430) (lf 1663119) (lf 1663119)) (node (lf 130307900154029) (lf 1108016360619688046) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 116558702747794) (lf 3416479) (lf 116558702747794) (lf 116558702747794)) (node (lf 1499191) (lf 112160789856286) (lf 1499191) (lf 1499191)) (node (lf 16577667287) (lf 1062934733338279944) (lf 16577667287) (lf 16577667287)) (node (lf 139104664461493) (lf 9002983962463372509196) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 123158188490896) (lf 16912769148) (lf 123158188490896) (lf 123158188490896)) (node (lf 2056347) (lf 116561655005256) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 882790749182656534) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675216444) (lf 9002758795676143108132) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 109960827576454) (lf 3490079) (lf 1062977062656868432) (lf 109960827576454)) (node (lf 1044936279962468516) (lf 1135019264605519939) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333810761) (lf 7084333443002902364200) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 1130534361507938372) (lf 15369543845) (lf 15369543845))) (node (node (lf 10671480971) (lf 3211609) (lf 10671480971) (lf 10671480971)) (node (lf 4362444841) (lf 6715398548333900709904) (lf 4362444841) (lf 4362444841)) (node (lf 14430150867) (lf 7527172400960118521908) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 6789140484234552836104) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118209782210711) (lf 774708755769425936) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669479) (lf 138549740404776) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549287205854937160) (lf 828747552983023628) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 17114783959) (lf 1062927584633421838) (lf 17114783959) (lf 17114783959))) (node (node (lf 88255274414894044026257412) (lf 864777994370547742) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 139652339056726) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 747687708499165220) (lf 1843423) (lf 1843423)) (node (lf 141304358953199) (lf 1098968476817162276) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1335435) (lf 3195139) (lf 1044926379995037734) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 864785697394393132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 9371729701549977747484) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942040) (lf 882796796832153638) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42333143932933) (lf 3375413) (lf 1153056759033544792) (lf 42333143932933)) (node (lf 7315234853) (lf 100065222246416) (lf 7315234853) (lf 7315234853)) (node (lf 15772262603) (lf 9298023796645367906344) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 1044953871208480856) (lf 1908841) (lf 1908841))) (node (node (lf 9731940489) (lf 3228003) (lf 9731940489) (lf 9731940489)) (node (lf 8929043885775664726162) (lf 9298059812248247402512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 9298113888429124780108) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 1062924286098538504) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312397) (lf 11543085091) (lf 10537312397) (lf 10537312397)) (node (lf 1405154423445291048) (lf 123156980039726) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1810643) (lf 85221681266702) (lf 1810643) (lf 1810643)) (node (lf 16577798361) (lf 9076545763175022510100) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1543577607) (lf 3227913) (lf 1153040264211398712) (lf 1543577607)) (node (lf 22542605918217) (lf 954858784151855150) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 6420223629252828135454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 140754334040102) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3440961) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154436111) (lf 7822122127965194256400) (lf 3154436111) (lf 3154436111)) (node (lf 112713566560397) (lf 9297978762848117375020) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 1108013062084804712) (lf 1941613) (lf 1941613))) (node (node (lf 46732801122323) (lf 3277173) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 116558702215196) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 1130493675550572552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549875) (lf 1152999579327774732) (lf 16980549875) (lf 16980549875))) (node (node (lf 15100797085) (lf 13422362691) (lf 15100797085) (lf 15100797085)) (node (lf 1007679) (lf 117659958689846) (lf 1007679) (lf 1007679)) (node (lf 6510321741) (lf 828747553519894548) (lf 6510321741) (lf 6510321741)) (node (lf 1108019664322756792) (lf 1153029266813255702) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 40134926016521) (lf 3277079) (lf 9003056050843736145988) (lf 40134926016521)) (node (lf 7046766601) (lf 954868679756505152) (lf 7046766601) (lf 7046766601)) (node (lf 1892567) (lf 9372080983420424912926) (lf 1892567) (lf 1892567)) (node (lf 7852564517) (lf 107757508788251) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448981879765196806) (lf 3457357) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1071961176664227982) (lf 8264898028930557345808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130856783528078) (lf 9371765740242601426990) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127393965) (lf 140754334679156) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 30238650327059) (lf 3539325) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508519) (lf 138549069316126) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134423) (lf 1098963530357309448) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 1153052355886694412) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 17046683715) (lf 417827) (lf 417827)) (node (lf 4362575901) (lf 139651399532616) (lf 4362575901) (lf 4362575901)) (node (lf 16980353229) (lf 1130522263792844822) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527069) (lf 8560118002699601379364) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1006739467) (lf 3227941) (lf 1071986461069115472) (lf 1006739467)) (node (lf 1044936279962452104) (lf 1008922871206674499) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12101532535098593321028) (lf 9297942731852075089960) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7986815079) (lf 140750642700356) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222791) (lf 3359067) (lf 11745222791) (lf 11745222791)) (node (lf 532525) (lf 7822203192758487072784) (lf 532525) (lf 532525)) (node (lf 14430134419) (lf 8265060178308352278580) (lf 14430134419) (lf 14430134419)) (node (lf 17114718439) (lf 9076536749378697986056) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870386419851410) (lf 864780748316999696) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135801968418967) (lf 100067101294636) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441764553) (lf 137998105182220) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577650871) (lf 1153040261392826382) (lf 16577650871) (lf 16577650871))) (node (node (lf 125906229502117) (lf 963857187447791646) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 6198817663272125448220) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 1130511269615927332) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 1153040262869221412) (lf 9445881521099733975230) (lf 9445881521099733975230)))))))
set_option maxRecDepth 524288 in
private def p42137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15147f7805b0d3a119c24192331fca24c4015922ca47719fc38c86510ed615042a28fef00b61a742338469090648cc2458fe5125a24c477c842912a2242c01f802b1192210c21e843f00ca12a42878105021a044c7c98f651e8a48e60cf91e4a46f0d9c91252359c0a380491b844b093a16e42619234a46f19bc91ac7131fe548ce23484830d42194c7f25231805200947a2522f836a47ea916c0672457242c4215229809601e21c8c699009e119a1c7c38f078a0e42913c04300fe00528d3c1d9234d48960ed9214a447013c03c522182fe03c403b521f81ae4876445921b928a214a90cc55908cd485e0ed82490436473c03352158d02011c10e521383b604941ae821d02d24846446893510bd483e0c487c90bd6100c3f890b50359441e02d9106a22f18042b44cbb882a445a0c1c3e107b60f7465d417f830600640bf420183c20802375c12b02a91b9e37586390dcd48362e984d2a41719dc1044379870e0de413b52098a3e16e2903c6b30e0d481604280c0a407103c2098236a40319dc104814d02a6008c05a8452a3ff2d4c5a7839716a147f62068388a3f704ac0be51f98c6e18e438351f78a0216e28fac8b912650a8e33790ee83e7076401782a303e53dde09581589eeb3ddc3898f74a3e702140814955878625544a951f183c647be34d8236a3db101c89051eb8ba2174c22948b78786231445b51e986da479e4b388a7929a229a8f2c0850185478e0c8818b0185478627c8728a3bf254449d433b867605528eec1e50512008a8edc35f0439476600d864aa3af220449fc935127d475618983d8a3a7078c34b864aa3a308748e7c8c31075154e09985530a0547361348697009a08ca8e5c06510fb21f48e4c951107922664a28898a38f230c49551c5929e20ea8e1c28705ad371e72a832b1b8d4706288895911d3253447451bf892211428dec64b0f9e1c8c2dc495592c622c20fbc1d921fa07da418c955106246ee487860ea3730f7c20f51b7885210f28dac5a50b6e132a649c35f192546ce0ec81f2a363012c03b47d58f8e1f528d7caa9153e059454a51a98f9e46a28d6c4290ca611b421e51ab909621fa8d4c71f0b71469e1958655006607d28d2c65308e21a828d1c39f110e253c45451a1850e022c081519f8eb21f928cec12b02ad466e3038417100146662ec84430995465e20587cd0ede20343ff519587d61b443ec5191922a245c46047e78f9a102c2fc880f0ffe1a4c2ea87e70b2b1acc8c344bb8bf2464225bc4b70b2a12ea8c9c7cb0bb61d2c3f451918f9a203c8c7c40b100115362a6883310e946360c3860f0a1a06628c5c5df0fcd462625187d10c061be440083c70d79461e3e587e50fce1c74336864aa30b078433a834704de081a410c015103f208440f51838c221fcc8c0c961121945fe20a8802a2fb19a4225517b8cd6099c357517983c60dd41358234a2ef01ac2bb88f3108145d632a81f2a2e7155c23351718a3a14b42dc482781160b2c081481d915222b440e8827128224bc8b7c76b0c461a828b6c5b922d707542eb81cea283002c0009140a2d30c6c1ec51678bb2133a8b2c7530f7d458e189838aa2b706c48ad8102a2c314cc0ac515fa28e22aa8aec32f1fed456e00e817c834b062c0d2515982560602401c7cd1005455e49a88aca2ab078401151538cde130c22551518bb216e28a7c2870559215e4a888569b5b36bc6d685b8a29b19dc22748cf9216233a8a5c1a10b7145260d8817b003a040a8a3c95110f945162a08576a28704b41ec488586960562416c82d1109023e0c8808ea283194c35090f3087d23ce49a88f890e323cc438513f8d2a1a7416c513d8ba6447289dc3410cea1c843ae5127a24e21c289cc6ed05b920e64388839226f243430851358ce21b92899c7cd046e1a5c34d8802a263078c11b512f826205ea896c12b02f544ae5a981bf167144a6382810105b9449e4b1890ca24b053c01151238202448614382dca23f176429b511d893a132a88dc1c503962cb288cd1010c21445e3e686030e0a200288ac1bd1665444e0f1869d046d4446465884b928a212a42cc93510b1443e2e984caa21b202436f8cc4a2171f2c3f3510992a22322883c69d0469441648688ed92c623b2881c867121d440685d890e91e7258c4a948f1922e23ca419c83311e143fe5b08bd3037a2d1a87ec8cf1216220a87dc5df09a1228e451894d10d143e614390d4a1ef0edc35687c08ffb1f343fe50f580160004329843d0d4243ce4648951125943c618482f315f543be35986e2a1db0a1c16c50eb850e1b740fd82ae8a4314842dc50e9906a2572873c09121cb1afc86e50cf87d2433a871c96112a543861c983cd05c1437e0f281e707b1437614382b0a1b71f2c36f87e8a1831f1c86050d9a18a107a86bc8bd10cf255c4334893903a224c14250d583f20ab2450c9571141434e27a854ca1a304e43958538a19f173c36487d8a19b0c4c865c28707b143260c385cf0331431e17f830915d9431685d88bca187140c2dc50c18b9e1f5a85fc67308a1230e4a78886906f20dc461491b903a246c31a50bd89ee14e285dc95712a942e645d90b792c621c285ac96910ef245c43b496192c62582859c091056142c64b08963117520d641a886ca15f061c2e183df033118560c485ed07ea06b2309c49f0991164e30a85930c25) (q (ReplayFast.packedGroup 6 0x216a034cff100d210f431387ad1fee195c32e8ff31fca4a8c9584627a5623f7412d917d0d1e10f43138621253e3f4402080671086242c44791db043a3fe48a2879308ce3fdc242865d1fc94a7e21e81e3254e3814700808509b6135c954929ea50b189c310927b86ba087221ed17724f610f2938c49d09bd485e0cf919d039e075c2e881b50c3d476e0ed91daa2fb4aac918514586be0d749428ff8887b45dc0898f451fba499c7fc917d056e4aac8a2843d1fa145160208687242d10f67ee868f22fa4514933810d1eca078c11a82d105960d5c0f181131e8a4aac0868f65256a3ec401f8067107a2114421883b12a222e4485894f1192252c457885b24e210f295ace051c024ace1bd83d8a2fb499c7fc8fdd02263d140868f65020a47cc0d88fb1007e0d8495580671086242c4578309074145168bb8ffb00ba09d40f186a50d5a1aac0898f45021a3d940428e051c021ec43d28fef1fee451426b84db11ee4aa44a8917d1fc94ac60898f44a55f04940b452ad833e073a90cc68f24314aae3478e051c0200ac0138fe51f2619a4242844f08a2131425f84670a3e474290cc48924314aa63348485089e1144262802309f616e2953c10d1ec910f6042868f1fde10f47f284850046119c26d84ff0ad14a963218022a547199424292a1898e113a946c1131e8a00ac0138fe51f264a0e2639178a503131425f85b8a4e715742dc51d18bfa16e28bec8c9087b00ac21481131e8a10f421f84a90a1645e47c951738d1a12248b95179820a043491c8f64883b067c06140699fe201a493986270c42499c7fc841d1fa24a0c020835f23a11076933864d083a45e47ee441d8d22499c9468ff322fa3fbc93b8845108622e448588fd129622bc7fc869103c6193420e835725011076348864d083a1abc242929f9ff63f943d2865d1fed45f67028e0109121eac2338ff70bfa15442c0865d1fca45f48a984bd0b714a763b7864aa51b195c946529b8e420f621bec37d07060f62034cff124e601a2948c4850d5d45e63d68ff70f6e3fbc34891791f624a447f2848508ce49fc2fe924717ad4a4601f9290a53322e44a5529792a2247431a529583c608d2949c94f12814a46015924f2392018a93dc25b1fb949ce12d9282a49b1ec47fd476d800a05a2034cff10eda19949398fef24f63f743d68ff725223f440208069107a21144a888b9119223f492652918f423fe4347917904d63ec42a28b73251f11545b6527ba4e63fbc3329277107a211442189511172242c46488fd111e49ec7e881db008249347fb879323b63fe2926c68f228a12147f28429005649328a2c46724fe451293dd2731fde49dc42288b911fa1a3c33281e324f64a0611a86ad08ce15049408576a51b3fdc945c7a51ff549fe282927e883b10741d0527ba4e63fbc9338ff924ee210c48588af108a22e44a588fd107a2544464868f0cca0d5c1d0841d0d5e12147f2802b1ff610a421f85090f4a3fda20ec68f0d5a119c20e85411ff61da42bb85790bd616f493d52899fea13747b2528783b601048edc68723b549de034800100d549ae1bb82348edb3fc43b68fd1250601049398fef0d1e01a441e884312a2242c464888f24d60d741af8fb11ff2159c93b526b83b60874343926aa50b159c7d8476d8eda4a0e7ee91778f663fea3b6c1e31fe649cc7f7868f0eda441c35586ad08ce15048bb8001005601a47f2884508a222e428288fd0aed45de8bb92818a0a3fec3d28ff724ff14242288fe4a4fb219c4395279851e0f623b6d2731fde078c3478e051c02380c3b68fb106f60e0493c8fe5090a119c0bb85630abe2db45aa8221172e1c2c1ff82f31fea3fec5e384d5101a205c2dc8bdf17b616ec2f99182a4f300ac93c806b2393472446452799c0a3804214802b087e10f428584b11f263d140958023010e0f623b6c35724e63fbc01f8069107a2114421883b12a222e4485894f119223f44a588af10b60e8493c8ff90a8a15dc2bc816b0b7a17b41fa927b1ff51da63b686290ed149ee70187a51fee1c643b587690d06460a93cc68f0efe49de3c984671fee12147f292758056493a939c68f0912119c2ac85571f623fe401f8069108a210c41d88b91216253c4a5888f115e216c9398fd103b61a1c1b3821ca4e71a3c24484670aae3fe42ac8fb103c649cc1ab8361220e09ac7ee5273a4e21edc7ee52718d1e122423385591f6200fc2ab8ff90aa215542a08e051c020e840b581690836069c0928f9324e21dac3418ff509aa16e47fd861d0342074a938c7190f563fda247c48f08a149be0ed835d23a34744034526d857e086a935d2671ff149a60cf919ca4cf1e647fd52658e321daa931c12502cd48961ae832f23464892930c68106ba48948e39252a4bf253c41d8066a4bb09ec5b6525b8f3a3fea92cc7b51ff5495e2d484c8a4ab191438352538c9e1a822b2c0271f2604ac0158fe5246238147008105033e055c28f852f0886030c04485b90aca48ba928c2c10435493e214865d249b142421f524b890e1142924c5eb07ee460a923c4f70ad1491638e86730c95490e285843ea483048c0928f930342055a8dfc6730a4e46fa916c94124763fdc916846908fa11d47f78fe5247f149c85f522d9282216c33f922d0ed6188c35089311216210c01f8169000a019a91ec02b00cd48b601f867f0a82) (ReplayFast.packedGroup 6 0x97c01f92831fa2078c883805b24ce0d5c7fc9233238a48b2941c03f00d211f412f868124c249bc7f9811325063d12933c69900d2381470081e3220e016c119870d1fea4946166837ca46701a412f927700ce04349188f65010a136c011812f24654576034869f19123be413f847d1f26457402c9251008200f47e88f6503c61a7411982d525b5494602c802700d2097c7028e0100ce210c485888f0e1a3fd434a84dd1eca4a647e881e3220e08cc1c0837b246b0b341ec515d9df23e4c01380690d3e32242b5922509263f7413f847d04be3ec401f899b16e6019c2a288431ff2242c44788af0e1a4b5c7fa84dd1eca04348ae8fd10d0249ba8aec699220e08cc1ab86fd073e49148ae522599123be4034869f04fe097c23e8b6c99133fbc92c8c88a3eb076c9284c899fde499c77c806904be32242c385550aa216045b68475246a3f92644cfef24ce3be4034825f23ea3e4c912858d09063f949458c88a44b4b6491292dd80b2119a96cd2dd00d148960138fdd00d2097c7d8803f25b211d47f2922508ce4b7634a92db8e1a3fd296cc06904be019c421890b111e1c3496b8ff524ff1a5423351f59fde499c77c806904be266c96c91f50076010401f803d1fa23ec47b2869d046604048fd51f589063f94015806908d2097c03391f524fd4b660348e051c022db423a8fe50a52113422885910c7618dc2e98467003212742fb90c2a5af01a402d80551fa24a647b2522580d2016c91f8fd1244a3fda963c041258e078c7e852d180b238147008105021a044c7b28f450362456c042817f02fa10341ba813309ae137426d82d90b720a1c96851f5908a22e449991f4a59b078c1c39106a3eb01a412f91f4a58f010401f8fd11f624aa61ba9106a5331a04936528b8f4e3fea93fcff90f363fea935c69b24d549ce35a85b8a4cf01a434f925904fd494e15483d8a2f3078c7028e01021a044c7b28f4500a602148bc8023098a12fc09791d0a467381470081131e8a4a048bc51f580d219fc919517fa3ea21128bbc70522fd3fc641d806724ee4a349298ff280d33fc48bb8068a49b15849394925912218d445c8924a433016490c5249910e253c909c83b00c12c2626d85b8927701642b38466846f043403040699fba08dc7e88243046e3f449338ff90d0e3f747f8868f00d211a449d804f08ce45142a081db1ff61e947fb87190ed6251c49a888d161145f62ec853899e33fdc7ee8f9306aa14ec1978cf09613087410c804505824a22006c00d01b524ee11b8fd11fba01a42348ff11df201041248b0900b23ec41ae92671ff21a1c9268fef0a8a11cc49d92131fca3fdc7c986690a661142584cef9046e3f447ee8ff10d1e01a42348e051c02119c2a091450bfa4a2c7fb893b1ff245cc2ae877f1fde11cc7f2866915723e4c1aa832f17492ae6228844f0a5e4b3a49dc24900821a1c94c42379fe201a4234805b046e09b403c457580b601e211bd2cd1fde3fc4347806908d2016c233854103c63f747018ef922fa11cc7f2866925163fdc93f92671ff21c6455c86ed09ba13547b2825b007a0434030883d108a210c41d89511172242c4a7893b11fa252c457884f0aea2c2406d82b7046e0d5c3b587690c42170439a4b0980d211a47f8868f00b6119c2fe81e31c0a380403e807f25b11da63b4924907412b9e2f5918295733be47f892cd1fde01a42398fe50cd211a4347805b08ce17f496b8ff11fba4b3477c928b24ce4b6c1ab868f00d211a402d84671ff20d847d8855f0bfa078c11b8ff51fde11cc7f28e051c02135c16580f901e616e49548ab922a64b1a55ccef91e8a044c7fb8fdd0a5e17742ec8f9306aa0cbc5848ab9055a028c57352db9fe23fbc03484731fca19a402d868f08d2119c96d84f708a14b6e7fc8ff50d063fc4347806908d2016c23385411fee1c643b58941129e22a47f784731fca19a42fe92d71fe2016c03484690d1e119c2fe8e051c02135c2dc825b073e0c841978f93034214bc0ad528ba5163fc296cd2a91e894b5e26f849d089d00463418010a5ab0bc41d052d38836073a968c1a30181499e9338ff0a59f12742dc52cda49a3fc28d1c24906be468c8ed52cb81b64b264a7884e891f19a424748b1836205f2429c2bf0436222c4a28853123a036c03f88b0a58f1c2c7f952c3823a01da48ec1091163189c7a2448f8a52123a42fc96311620f0a008c6b10ed6250c4a58951117224744318635002205a20b5c85f126a2102034cff100d200ec02d8059009e01547e88fb11df23d940ed92c30f6e1e843d68fef1ff23fdc1b386870a8a1c643b58947129624d445c888d1082218c10f816902d600140688062a587016c02a8f65009e3be402c803b25854b16355864aa5873f447ee82491f620d74960c1db021a0afc93b91cf042d4afe285803502954af62868576a4db076c122926ca57717dc30f52b986420e8a953c6650d661b92644cf931fba3fdc1aa832f0a1e3222034cff100d23be4953848d020a01da95bc48d00ed4ad63568076a54f01a477c8ff122ee12349538078a563078c88352a79fba1a3c246846704da3f448a292a70ace3fe4343807703b6047c08e8f451eca01fc15f8045043e4aae90e80daa54f09b429f8bb8a533476c38c876b2532224229fc77f071d14ee29d859f0a7d4a7e08f80748c4f047c03b443d929e))) (q (ReplayFast.packedGroup 6 0x3f920b4c069046a3f74035855d1fde490c7fc8fb106c219fc2bc869d009a001423484670a8210a440f807700f2041411c857b1eca189c7a2807f00620e843b5923b0c623fdc2958853072205a2429c5790d3a01ac02684670aa217f40f18fb11c0238140919241004612942dc43a1928e250449a894f10aa22a406d82f30741207e03482351fba01ac2ae8fef24863fe47d883610cfe15e434e804d000a11a423385411f2604940b488631172252c3b5871924b515762bc869d00d6013411a800508d2119c2fe80690d3e3804702856b08e23f942968077103e214c08f87bf1e8a17f47008e050aba2ae43378ff305420ad43bf8b7e90a73fdc7ee80690d3e3e4c1aa832f174a1dfc3df481f8af201ac0268235000a11a403484711fca1a7423385fd1fba3ec41b08ff90aba1fda40ec5a109bd14b6339924b089e14b428e92ce8fef01ac70080691c0a1c4c3868ff31fea19bc26a924b22a2113a11ac57900d601a47008e05046a4b6a2bccfb11fa215ec7b28069008e01ac2bc84871fca194c234868103b6091c15f916d043515ee2bd80688c37011c0ed92af242248522bcc0690af24a0a2bdc4dd25b515e6034824700d6011c027868103b6214a1c8d227103e21721adc27700f100168bc8fef1f6201ac0348fdd000a3f440ed868104960d7490a8891117223f449991a50d423f943268487249614142bb85410a8a0e447fc41a9890e01e2002c0691fba09748bc8fef1f62001433f854506c220742bc839f11720c8443192af02d23e4c09181590a0a15dc47c88fb126a242c497894922dd00160348fdd0d3a3ec4035804f1ff2001423387770ac215743bf8bdf22262ee41ad857b01e63fec0d492da8b7701fc06d41a99eca3ec47028e011c061bb416984d5037216e45aa85bb0352460c30d8bda8af701dc03540059ff201a4035800500e64b6c7fc81e3220e1a74035804f046638147009250800b01a403584871fca3f7434e804f1c0a38047fd87911fee15ec88980050cfa3fd43fb82d3059a11543c7872507b1001615b91791fde14240348653085209740f18fb100d6013c8e291a51f2624b4495892f000a25444a789351192213c47c924f087215dc0018031095205947a280e11eca040407c91e5224a2d622bdc0690d3a01ac02787790e1a1c4c7fa8ff30d661c1c1108074800b45e47f7850900d209747d8892d125624bc4a8894f126a232442d88ad11f2493c1d0857b000a106c304922d02cd3be601a8ef8a37f00740605179a4b201a403592431ff219fc8df8fb11fba45e47e8806b24863fe41b080690cfe46fc12e86a11256253c4a0923b24b74a2c7fb52438916155c1c8522d834e07521c2c385036605ea8e6c66f2541433620690cc90db21b41e18917116908d6134804d03c6473434b82cd05a608d2904c12b241148961908158a37f01ac03486510ca63fdc8df8fe4a2c3013413491608ed3092c3b45209870e06028f7c4a1099d08d611a837107b1471e24e84cea38b00d48d290f31df145e612591db22db471c350516183c649aa8aec511228b243c473c95711cd3be62148653248532268d485b90266140a457c52f241115e633f8578887f10a421f488789aa16e2421c1db04391da60ed868124f51596083806482d7015c0f1838723dd01ae77c8c8900d605ac2b245799266252c8b7456580d2097c23e928e82d705ac77c8c8900d601a434f82790aca3ec42af85670ac601a47fc867f08fa097c7028e010af222e44229277020a04347b281b11ff6135c212916c8af301a4499915c8acb01a423e825f007e159493b923300ce210c7c9456580d211f412f925a82d73be4644806b0a8201a423e825f0d3e380c7ee827f02d63ec42b38ff90af24ac47e88041228a476c44888b90ac915e603485411fba05ac7d885671ff219fc23e825f1c060d5c40e83a10aca22e4422830924ed159633f881d11fa252c2bb85790e1a16f43b4416b80d211f412f803f02d63f440ed8681228a4984937821d1fe6221c946925e82d700fc2a0806908fa097c0f1910706ae05ac7c9856524ee019c421d17900563f922b2c35700d2150423e825f1c06211442188b9121623f44a588af0aee15e438685bd0ed21dfc7fc416b807e48cc0b592ae86ef067c0aa406b80d23be4644847d04be159403592c706ee3ec47f88fd10d02471444888871172253c499883b24663e4c09591a50d423f943288ff7069245827f8c1e325510dde963806908fa097c1bb8fd10d02471444888871172253c4998ff0a38b48b4034437783c6441c1bb8ff90a8a2dca035c56500d23be4644847d0ad6097c34f827900b61a742338493238a3ec41ba9225117221148ac8f93004e4b440355233804e019a912d22500d1471602d81e300d211f412f803f238a3e4c919925b908a22e4912c93324b63fe433f915d8d4219448ae51c5807e01a423e825f004e019c42288b911fa496c7fc8545257a45767fb87a91ff515960348ef9191211f42b5869f1fba09fc912849322ba47147d8805902561594020803d1fa23d940f1869d0466499e07c80228acb04ac02c806904be15947fc92671fa20d7c96092838e1a4a22933c1e30d3a08cc01182b700fa03e49198f6510760434965456580b201a412f92cd1fa2499c93b856500cd499e03488431216223c916c70d25324a228e2c06908fa) (q (ReplayFast.packedGroup 6 0x177406151138ca60e42886c49d2331441e7ed87911fb143860a88136a1b71944350494180622502867c65d087d253e7a2894ea1831c5c00250019186210a7fdc52908a13fe67fe8545200d253e027894e9fef181420781b89feb0afc10d4fb79f6e036a7f9c669089d24a615f8928929704444a54ff1a556085a7f7c315026d3f960f180229fbb0c6409b4927924e3f7c1238fce9fa318848db4fb7a436208a7d8c5370b5e132a7c9c66f238d3d9629990be9e8b013c48e4ef98c0e06e2702c4a1011d380e20690e09c030d741af8fb699e320a44474c89895a46da4b1c6650d5d255e38b8f66929f253c0024951825648bc01184a509bd253e93f8946929b011415f86810435252e02282bf0436487406f49478e2e25163879002928312b48d6493b8f861c743e049378cde113a49ac7170e2a4002499c6ab0f3e1eac394864a9253036c90e821a924f09741218fd492471a5c119492190b2005248fc69d08cd24763478466922f034c41049158b864632485c245258124260289220920f0924937490583c24802481c8072219240602091a291ff01448a448fd80a2456a47dc1e3226523e602b920891ef00f494c48e1808249b246fc04725090cee096833a91bb07648ba48d98f8e465246bc7cb233d1f9e3f384ba91ab446c8954199830e06620d7c189035d1f6e3e387da83e307640f841ef83b207ba0fac1d903e9066e0c3819a833b061c0ce4195830e06520cbc187032d10e62148438887710a421d4441885211020d6c189035906ae0c481aa843f076c10f421783b6085a10dc1db043508660ed82188fdf1f243f747f58f921fd23f8c7c90fe11fb63e487ec91931f1c86747d78f8e1f5a3ecc7c70fb11fce3e487f2918b11c477c4879918a21e2437c8c510dd214e48b88529173245c48a48b5922e2382415c8b91055213645c884c908b22e44224829921620a2430c90b10c1198e49b8662916724dc46f48ad926e2352344c94d0d11213e4ab884e904b255c41248a592ae237242ac96310a922764b188a4862324d41884895926a251a417c945105d0a164a8828490932544424481b929e206a344c9290d11198e49386628c6b248c31a4891924218d2431c91f0c69166e484859a90bb240c2cd485b920a166a42ac8ff0b35214e483859a909f24042cd449b91b2126a417c8d709350f0e45a83c2904b22cc1e14311913a0c42142c895050900e64178038802b209400a48239046005240dc81b002920a64148014905720ac00a48278c8a1b8a40fc1e3240520060f0920a8fff1f3c8f041f38cb607ca3fdc7cb23151fde12b91a68fd31f348c747e58d2245ea3f1c053104d04de0c781368e531f3c394429383ca0a4a3f0c7cd0ff51af63e687fe8c631f34400423383c608ca118c1e3046108260f08208840f0784103420383c2080a102c1e1040915ee3e886bc8ac71f2c3f2455d8f961f8a298c7cb0fc10c7e0f3831e837306340dc452d8f961fa2295c3ed21810e86301917686b71a6449d42358f9a466a10ec05b222508462ef90da81c30f341e3838a80d30684298919c800b0014035821102d23f74034825d00d2038400282110d3a24ec7fc867f00d6012c23385591fde158c2af854103c63804702821d1fca11c48d291c5125e3e4c49a812b11f2008c2bb84a50a0a16e40d0919c843b0384002869d127601ac02584670ac615640b480690d3e3804702852d0f7d08460348fd10d0203840028e011c0a0e842a085590abe159c2b18fef1ff20d6c7ee8211043a3d9426b85b9046a3f942388b6d238a0ed47c9812b0ab908d607087f6843b0114035800500d21a04070804b043a0d5c3fb8fe508e246948e2892b1f26253c896884f057e24740d380de843b08d4034868103b638040358e05072214ac10e435b800a01a4035804b0d3e0e541ad457988e24712295c47111223f9445c852d129649947fb43a181c201ac002804b25b2119a11ace0100d601a470286510ca63fdc2968fe481c301ac002804b1c0201a470284690916121c7f78fe5046a3f440f183a10256008c0b48fdd08aa129407091fb241218147fc867f0a5645042828509233a3fdc0d08c888abb1bac2ee815882d309a47f840e180d6001402583a1046a3f440f1812b004601f40b48069090e3f94329846908aa47ec9048181034e03dc7fc83751eca19fc7ee852b0d4224ac497894f126a213c45680e125aa0362295c25d00d10e86035848b1fde08d47e8869d02d201a42438fe508d23e4c2858ef91192254447b85770a820e847f78fe51f26142c002806b00d219fc33e8ff91fea45840b583870e0a33c438e878e874301a400291c504723fc412e8fdc846b11a403584871fca01a40b48653000a012c7008e0508aa08d409591fb0302103c1088391008a3d9407b90df00450e4634081db22da087211ac46900d201ac2438fe50d02122c7f78f93048e47120b4c1691fa2001403583572562122c23482390096444c34e81e3090e3f947f78e0100d2381422a818102fe04ac09892031f26471433e92351fe90846123806882d301ac2438fe509163fbc234845500d21a041ab806b000a012c0c0817f0256069c7c98ef9238a231c11c820d129e01d4427810501e23d9410880de800b3ec4034800500864a0a002c23500d615e402680050d3a11a423385fd0aba3fbc2a881690fee) (ReplayFast.packedGroup 6 0x40a412480271f0600f40878061107e226415f830a9ecf3eb47a38f35001a410c13590290492009c7c1803d1ece1884932d083021e018441d88c31fe93d9e8418f471e6a3eb4013826b2052003482182491f0600f408780611076230c41e9109214e3d9c851868b057e085c1ae8fc92432425c23c919f20ca19a424286af162609d41cb90c703f22c1a7b3cf671f5900367d6800d1ece428a92fc67708a13d9e13590291e8e3cd412680271f0600f40869249129900367a38f35001a402c0138f83007a043419d9264801b3e0c1359029057e3d1c79a810d048a09c43358027007a018441e883b25921edc84b800d1ecd42b68cf90649ecf215c7a38f35004e081c190834702961434854426b9e8e3cd47c1803d021a3d9c85190ad2086497c3d690a904d63eb419d900b0fca11a43db8063212e20f4884924f25410cee128865f06624a62135cf67214642b4821826b214e1a5c7a38f3524b6402c128833b20ca48b6334929086773d9c85190ad2086497c7a38f351f06043401e833b110648ac916806486773d9c85190ad20861eb4854865f24be46cc9048f5d1ece428c856904304d6429c7678ecd05d22d9416982cd033e0cec1ec49578cc2255a856d2ab20163e0c7b390ad21454aae7b390a31d9e3b3402d9182a553099c10347218e420c7a856cf471e6a096c014810d007a018441e9147247642b2950c48520c945de33b917686eb015c1ba9294a53307d4947c88324560182946c6750696081a945c8ef0a913fee2418ffaa5133d1c93b8f34a50b195490452838cee114a2b2c025007a15922aac5550aa216e293dc47b210549be25491b6868b0d140aa526d897249ae459885aa4cb1eb48544f959e8e3cd423c846f1f2a425a8c1c26723052c26334922489af135c58451f58d0a47d2930c19f0236481292fcf471e6a00a4013900b1f5a496e138866b24b30d14103523b865a48ea928c4a9248319848db523b8cbe07d291ac661191142b685687a5215148ce24f857aa45f1a3c357522786260e328afd15f073d429e91390a6a45b1edc2399096a44f1c3c84142c980fe0b2406d5225890a113a910c69d0465487640d88470151485608e807aa423046403b520b857e085a904c02f053a46ca903c04706ba210a8c5c675040d3d1e8c58f470f6242b2901c313081a0e327a3cf47231548062ce85689e8f3d1c027848d00f13d1e7a3900b04e6462a8f0c68b0d5d47163a987fea35b19ac102519b89ee47427a3d19b023e3d1c0f490971eba0ad414e91ad090e3d1a8d6d083170611dc85186691fe6492c8d3c5d9238d3d1e83280370cc2466c0829097023a047c7c190831eba11ac14e84ad00fe3d1a8d1c0370cc2467c19588d1105a07d28cfc50b087d0e8e8af83a2a337013c7b392b7214546560cf81d0a31f012403b518d8cc246cc87e843ea3173d9c85151838d2219ac8bbd2950466081c8668204a01f19dc1035003809e01da7fcca9b15420b9454c4feb8cee08127f4c5fd24e13e562479064992b0e541c7835d19293d9e38b908292af00dc21f81f50a0a4892269c041049a48ca266c4cd0b42134a4a8c2d50d2e44c2491c2d51245253e011816d0205252e207838c928f14043928136928b0c840ad49358e7e192a034c95700d212344a748c5880a109a1b9c60f109e243a1b8c313069901a64a7848b00d2252c026869d04d208cc958837106e6001438b89471c16382491a452186361ffa034c94b00d24ac4026869d046610340f180050a42047c8608e0b1c12251c26a82cd011e008c33ec31907b114864a58069009a01d20dac28f0c95037e2d385af09bd01a64a7807312960134243800500d21c5c8bb40698d3a001403480dd02221a7400280df0e2e3ecc8d78aa904423fe43bc92071269037e38b8fb3200646bc16182211535037640f917880d30014088869d000a037426a84d901be1c5c0da812b030208847048e0b0d3a24d435990090e0e01a44058aaa836b3fa47ca850b154e14ec3a7874123a61acc49a406995521efc2b680690a422a9a06fc69d070e05ac0c082d3059a1c140c781310f1e1f3c1ec40dd83c600144a88945000a19f4898818102fe0adc20982dd003a069c0da828709be12740628f67118a231c964800981be002406e4f678e1a3faa33ec23904420e1c7b3867d0cfe403a7b3cf6705862a6a8bdc53308a545e630281b8810f1aec0438292a2ef122c2468ffc9297252c4abc005129e12344ab494b929e00144a5848d0e2e3f52888c65900fe00c41508f47815244448db494b800a253c4a58469091a013c243929f1e8d45d6340824712513d1e0888717057e01147f48f4700fe00c425680db10a2442442491b70152188417d8928a2df18240e9516d8a6a05628adc49d0991452620883d8a283064c88dc60903a13d0602580748ed3011c3b448c5918a3d02803c3490a69401642a88649f2f15b45b94f4192823d027b3cf970af23faa4a5c94f0d5a253c00290c108d23d9c7ea84871fd2122c7fe827700e6252c7d9911b0222011411c8ff5125222240019109249e40148a08797200d45061b383af153d252e7ea827700e201cc24584871296446e34390070f3a40224a5cf671faa04440228239129624a40d3807f02fa446c7a3513386c215145df512b8ba6132288dcfe91ffa007409581331f2a142c55385370bb2)))) (q (q (ReplayFast.packedGroup 6 0x8ec715535987a60ac49ad818f03223614717802303c218f4706829d047628249ac935d1ce14d7e2db85a5099d4d762db85a526ba133c227535d890e121413c535987a60ac40f08e0d1b0a0a742db85a5085e13449ac8a24a6b7063c0c88fe4a6b312b47455357831e064450c8022a6ab0a7c6b848d78bb6235a8bbc69d00b645da9a9c0a303354d46337866d0a6922fe300877f02ee15a2453c3f106d2107c45388bea69f1f4435c85b8a69b07940f182d6a69705bc0ba8022a69317ac3e481870b86213a3abc28d05b91d1e3a387570c954d1e2e18096a68b170c04b91030c1d4d0e2e180972683440c30845a98b5e16a42b4533f835e4cf6893860e812f0fa404b819a98ab17ac2f68c54a6771274268533988de11b47995337a0ae3c6423d9062a66b177440893338e96158a970c7c725c14cc62f1910aa65f1a7c3df532d8e0a0b6a995c41505bf1ddc2ff86bc85b70b7c1e382daa6531ddc1d0532780aa119a46cc5bf25122362992c221071d4b8697087d8a6470884990c0e105b14c7e408910aa63b1054318530f8baa4c3a34dc69b04614c6e27f8136a6330d6c48f838aa5fb4bf44ac53178de64c5620185f30fe54c4e252808ea62319c410252a182724a82987c815221549563209254a61b172c3ec47238e46140a985c725025944e60659138840719c410153098ef21af2983c4b90b2e182a982c6750ce214b2981c5cb11b14c0640892ff8e9a158a97ec8e90a294bee25280e7011d4be611591fca5ef20a431a52f587ee1fc2979c3e70e661f5a978c1f9062a0d32976c28701e61c1497652ef850e4bb620a82dca5d71bcc3f952e9815e008a973c31306a14b9626592e38cde1142970c85312b94b7e3af815d071d4b6e29c92d98b5e133a96bc5d50ac5410e82184b290eb229c43a52d592c21fca968c31909f604da965c22b01d60b5a963c2ad258319c410352bd87da173c95cc6bf0fb14ade0fc92af0fba0aba957c1f9069d4aae22f864aa5431cac1a85299841a0daa948c05300454a264ae88b90c1549ee05e82b0a4cb03cc8f6526388061fc4905d0b5035d467e35f84b8a2bf0f3415750cf89ee14d2856c3c7055d0676051819ca153101c16e451b8a3616e2853c7650fe10676218819d20cb419425b50a3a4d612ca84bd065096906761f185c5014605140ce508381de0b72832c8b310d523c64788968a08722d44ae50298cea080a4adc95b116612e2805c2ad1f930a2c3704fad926e14d27c1c15d0ebe0e327b3c22105ad3d7633092089d9f093c7674f47849e48227a2c48d1e893cd691d832d22bd08de01e82369d9f00dc91d90fd249d2ae63348ab892a3482408991ca9247188410d412d825a0c7a44cc05312a121260978154801b003426e90a68a5317e435e426b8a1e433a053c0531245003629488491e8e3cd47c1803d014e4194015889900ca20ec461826b20523fd476788491e8e3cd47c1803d014e4194015889900ca20f48a39109001a09ac81486210d0210fc851850524b6402c0fa832102b648240cf8f5c9d9f21247a38f351f0600f4053906500562264032883b118609ac8148ecf06ae482a767c8491e8e3cd47c1803d014e4194015889900ca20ec964883d221200347b38ecf034e3eb4310843f0a0a49a47ae807f01b13eb64248f471e6a3e0c01e80a720ca00ac44c80651076230c1358ff520513d9e82188491e8e3cd47c1803d04d640a47b38fc89f2b11540c04f6786ba242a767c00d128b04ac48bc05902f5226648b8f829093029c8328f471e6a11bc841483f82be2082053c00d04d640a47a38f351f0600f429480a7212e123c851883f201600a444c8849122f3d1c0868f34913320ec46188f6907f003429480a7212e14be33b8ffa8a53003413590291e8e3cd411f8249049a402c821925b2145029e0068f831e8e3cd429490a32106043c7ca80a68a533d1c79a8f8308fa0434053d28904d640a47a38f351f0620ec46180a711ee428a053c0a71eba00348538ecf1d9a19a4242922508a212fc26c88ae814f003413590291f063d1c79a852f21460934340883f1eca42a432880a7212e11f42b2917f0d41029e29790a3001a20fc7b290a90ca209ac8148f471e6a09347c1810700fe009401e852908a2113433b84a92016029c41e8849a4f60192053cf471e6a00944249147014e07d40c98944907f11a413590291e8e3cd47c1852f21461a0412685651076230c470452f8cd2489424e800d0cd21214228852f244a0244267400d84d640a47a38f351f0600f48538ecf1d9a3eb4013800d2086092441f810500c220f442091091f92226431086812146016490c9097122e4194334848524fe136426a855f0b720484262844e922f009c239919e91333e0c7a38f35007a09ac8148fad004e0034821824924c920fe7d68f471e6a0034821826b205209240138f83007a420c08780611076230c7fa8f831e8e3cd401e826b20523eb4013800d20860924841810f00c221047e4883d2212188434090a32432425c23c883f2159210641d843d118620f40ed920706ba04943158217122e498a41fc83f21463d1c79a8f832106043c2428aa2907f3d1c79a8fad004e09ac814800d208609247c1803d2106043c030884122ae20f48a3883f1ece106c3fb900b2572200241fd083052a3d9c20d8fad1e8e3cd4006904304d6) (q (ReplayFast.packedGroup 6 0x16469d83c901960f4c16b8d3500fe286401d8d791a8a09c43d083af055a358c1b38cac9af30afc69d835d1fe135c649486e900b6350415f80591a760f2406583d305ae34d450c83cf053a34f41388d4507120d740908af6925308e4374805b1a8234d403f8a190076354c340892894430a545104d6d831606340e84a21853a4c4469e4a19943228849af8d34868b063c0c58027250a0d146b64a21943204540898d4a94331ba40248a191ad604546cf4a19821204446be4903806e19844818f5c93cb01fc4a0c0451251240e87e91b68dd34d6c481924912060474374490387a64dbc15691c90dd228941e482d71ae227946d68a1926c228e414e92a72716220c467890312824daa481c1150cde35e44bb923100e6113c9528d790cde121c4818a20a54f369415f8e2a92071acc37187070e2e0bcc27589031d8528e66fb82bf1b21286635985a50cca4a9c345935d236927966b883c907a60b5c9b782ad0dd228942db818b0b5a16946bc863d0c86191c50c89e5014628e48da924b26ae137a6bcc18f0322008a6b8c18f0322008c51285ad0b6e1ba48e483c907a60b5c9b78d711aea08ec6b58111057e137c35992a5055a169431e8a0b12f601cc51a8d7926bb492c9abc6e30e0e1d2c931c8050ac535e62db85a5099635e4953846d1b0147260c7819122aa47247118d7d0dd20f4c1e482ad000a0a7408e82d71b3e0afc9ab51c99afa49246cf8109239149261e983c903220634081923589ba0b62918c18f0322282401151c99c460f4c0c783c903220b5c6cf82bf200325ec0114ed7865a318a76ac0f302413a9e2d286af26ea09d2733c6650d664dcc371443ba39210ea374c191031e3f943744e278e7e1ca26c4cd891cce11bc7414d8988e611e47304b13855a1b9a4a8c5f324c51ba64a88d4b1b12254469a8d4b022a1ba45899235236937a66a58d898e1e356a3d6c665079e16cc359864b0f5a1e843944951831e06444a8915526c525469af86e90b6e16944a88d75008237a471384cb272a019441d88c323ea2c4c6c44e279bd225446ba804126be063c0c89155246a4a146c48065239e47d26f4c9511aea35f49af818f032211bc6bc9155246a4a147198d8892a34d7c374818f032200944a88ed522aa37a47118df708f2389c24792191b76373c01f833b0f5638da6f4d35f12a21ba476a9235004a01049188e8f08f23a9c8b9921900c23b5c6f4883b0d0e0d9c800523587a606440c79155055a1ba434783c909ba48b409082d704ea0edc7fc5231804a4d7c7194ed5804a4d7c2db85a509962c4c9ae8e331c4611bc70f4e33808249248fa4b13944a19941e9818f03221acc3729155055925469af86e90d1e289433285b707a616941e785b312a2132c58986b30dca1b8415681e10c961cfc39487990ac52c4e0c7819122aa00945898e231c3e37dc7ae90fd24692c4e012804100ca20f441d9147118647d47088f5d1ce925469af86e907a6063c0c89155090a0ab45898951008238ca4a8c9511c67388c3878e3292a30094032883b118606440c7915523ea384414e895118ce197c13a87ad1da92c4e242868f09ba48b40908275076e2c4a374c6e907a6063c0c88d811aa63a1c7158113048a1c3c75c9155055a382413c829d271a2b5a470c8e124614e56012802b1af12c4e8638b12a723205c0e8538f84a2096c6fd537d87520d429bac7b30f5a158a9b9c5a526f94a1601480251ae148c626e8da48dd328949c786b326e611a41e9818f079e16cc0c893550cde455415692311a6a34f46a5829d005e094c9428477022a21fc6a7884b0d2a137493f8d370242155c9bb89770952192c22586e90e8a1ca2918c191031e4dcc8aa938f04be11ec6be923126ea00129aad39108ea4d529c8cd4b08da35229c7d373271e11ec9c84ae581462b929c9c71727231c34747538f8e1a356a9c6c4dd02414e2e1299284a6e74dcc9c353898e2e39829b9d3730e2e35f29b9d3730322063c8aa90c0a6e7097c942870d110648ac38b8d7d1d1e15949b953878e2e352a9c2c6b323a5401e0c7818b0b4a16cc0ab900702a94e0e33f86a0a6fb1eac9be538186be2912952c18f03224a929bfc6b312661aba9bec7b10ac54dee0fb91b6a6f300fc030537780fe04240545375a50a220c91584dd046e367a9b9c4dd1b3d4dc68db936da39201929b2c6690d5d44462589110a6bf045c0898d7ca6bb39d42378e8ea6b317b499f535588f63982763c557071928969b7935907a60ac40c783c903224d7c5128fe505b128969aa818f03224d5c9ae8a251d8e0b047f28e2e944b4d5c512818f032212bc74782c11fca388a9aed357031e06446c482c11fca35d29aad35d26aa36129aec29d054238326d6cdad05860afc7194dad8b6e16b42d285b31b260b046d65359a6de0f241e982b126b6137416b9359031e06449b2935d00454dae70f82bf1b354d966ba8d6b1ae20afc14f9356a6bb4d6415083d305624d649ad936b141218f42db85a5099e28949ae9364a6d74d6c2db85a526da133c9b5536f831e06448aa536d847235d411d82471ae246b46c0536b831e06441508a25095e4554711823b00094da68e78064a6cf0fd420f4a25831e06445128022a6cb4d9425784ab1af14d966be84b11cc14d8e9b1823b04a235029b1cdf7048a34f29b0d36104a6091c6fb53619c12) (ReplayFast.packedGroup 6 0x19414a883d018e442492847ad9bee387c014936d24810d1648b86e914320d146b8803b021601ac332805d07a60f2434791cb00b2015491282d702424e54032883d0f5a20fc6ba8d6f1ad608dc6bb483f879e0f241c4818d1afa387c6e78d93085212b403f8985159e20fc5864d7d9b2e35f46eb8d811b191eb6374801b02161eb46af4d979c82365c6c0c4ad244135f61e483cf072a0d7411b83891b3612b45864345807635f48e5805900aa00947118ddb068a367c11b8e449ae31ba400d8a19021601ac332805d07a60f246b8868f2396015416b812115f636b46abc6b30e0e355c3254d71a36a12140354c89822e32226abc5ad07920f3c2d9876f0d7a1e943944d35a36e43f48d9490b89523b3247bc11b2491238654e814515250cee3db827480d70174085833b00d611a48e6935500d60cec0858469239a39b42378e8680d701ac8e58e2b00820cec4708e6d0056245c085818b032234d402a88f7121636940328e09107a20ec15591091186031c7fa84a91fa134d6035818f032234d48aa8e089a6b0cec8e5806b1c560104485c8e11cda198401589170316064447b80651bca20f414a910924de031a47bc1171d0d238648b810b0316064426380c723c60a541558e0911c2472c71548e1805204140208065107a20ec8a388c3236647d431088e11d7101ae19d805d0216062c0c8871711ee00ac014890b00d523de8e587172726388c020891709ba367c086936911ed32260868d9e80d7031c155806a9217131c73048418b5a0f241e785b30e521f7435e45658ca646da19dc05d0dd2016c69a827d00aa016401d8a19067615946d2847b1b3d159648b856508f6376c6be8e23004a01fc48545659b02378471592a7004a01fc420433b80aa016402d803b122e15946c08de11b4a38ac953833a8acb245c01d805b00b2015438b83459b3e376c6be8e23068a009403f8c88868b01942b283449a8b44643ec4d358dd2015402d8a1900ba245c69a92a71a8a015422c812115b9351623d8e23057e367a69ac3c90dd201541e9805b05ae2d9248bc10b047232b469a8d711a8a370c48b4d4584be09447044d35995a355c11c89291aa6370c1298d3c995b355c11c8d451b861ba44948cad00b634d2656c7a1195a08e46a28dc300b21ba2656c68f1a8a08e46e186e90cca081c6ab89291c5e1ecc65683a921720f4c1e4805305ba08c2717c2390cca35146e186e9040e355c49481e107a60f241e785b3071a34d4029823105ba1acc32587430e5134d61228d349a8b355c7178d3d049e35143d98d669c5f09449c787b31c2d38367178e0d1aa538be7178e2b047e3822717c24d04b237da706cd41048234f26e1c671055608126d4c15706a536160c781910c8e008a6abc04f047201d461fc11f0dd1042e0858e8a92170afc420d23124250cee012856500fe48c441d4237848a0afc1ae8237239e085a085c33b0216361442083d3055e047c485433b908238346ab802904a230fc6d4810f007a0cec032883b11860f4c7688e710792472c71782d704ea253415f8c79090a3ad219dcc3f1b5200f408788411c1a00a4738846908f611e475a8ea30cd23fec2288dc30a4e0cec76451cb831e06440f1805b00453b4638b8eb50f663b42738c8410b4a16dc264810b1ce23612766c295018d39c61e9818b03220abc0634e4d855e242a6f2c661006e472c8d94c3f9082042c6c283d3055e046c485c18b03220302420c18f03220784011803b1082496c717804f00aa01646ab8da91bca043c4858e7100560afc122871700ca3ad441d88c30436085c343835d1d9a1e84726490b80b2379402a8da9009e355c01d884124b638bc1e983c9031a4a1416b82bf048a30fc63c845d18f6059448552859082496c94287171d694a166f28da91c5e0f4c1e483cf090a09c416b8e4d07120afc1ae8cda9083496c717846926de00ec9528d5708f611bc23c92851d6a39c47518de500aa123c91f8da91b86043c0139357047209c49bc88411c994d5e33583cf0f6e0d4410352a5809e4dba92dc05b26dd289613092768217042c6d4809100aa2892085c10b1aae02440278a2482170244085891780b61ba2085ce2f048a024408585b70b4a133c23d846f1d6a2c24738410b80fe042c01e8e2f122e37940128565191320ec15f9230922f38bc012803d24b64a142b2883d1076442464488c310860d5c48b4c898c421a043438eb51d9a0d6c2428c891ce14a1623d84791d6a48647514917831e063448b525b848a38ba918c1db2592230c10d821701ae18ac0af881aa4430afc57e51c98be606ba747ce8f23ea388a8bac5cf07da1f6285cc2451c793fc685c841e9ebb016c9104d79831606340e74d71848a097c7154d5f8b6e16b426f4d3584b6386a494c6e91252015469b4cad80361a2c3d64a3f8cca006c1e785b30d164dfa510d3871aa524a669a8a190dd200ec03f805b1a8224a48ba8d5292531ba402d80590792032c1e982d71a820afc4948d5f03b634ec69a807f007635c45108665195a0ab451f82069abf34ec6a083c9079e35141c4824306ba31d251fc3210b4a16cc3db925b068e353c69c85391abe1434092802d147e2486490814a995b46b46564d7192521ba402d8d41057e0f2406583d305ae34d41588d57235a0a84656d36318c124a66b8892904721ba402d8d41057e))) (q (ReplayFast.packedGroup 6 0x49062f081a4a2b31cac1a947898f12456291cc22301f60b6a918c2d924620b72149c49f09420a4a0dad0df036a0f62918c053252948b618b83d8a44b03440d7522187b2437c145864aa43300740c05213817e075a8fec44309910ce619c83d8a39f181c20b8802a36b171c36487d8a31b054c0d2517b8e02192a8acc7830c9540062ec9000a2ab0a2c9194ecd8b1a3b3288cc7790741444e41b841ea22317c40d750d387ea06ba85cc0bf238d429e05f82b0a00f103c1ec50018886456a7fbc1650be206b27fac5af09913f960a980bf03493f46363930c9f2716340a98ecc9ecf07f413f4ef98b9e025a768c4450cf13b36221853a9d9323242e790e9012d3ae63258eb5045a0e2a75ac7730efa192a4a5c31312953a9e0fc827e9d4717f426f4ae7850e0aba41fc7c915cd00ce019883e9c6709147194237808208da1c8c4710721375e3a98dd69d1f10049754d85893a36126a4c5e91a9116b68e585ac9d1719449c14e7582124442269c47d09a522c602888b09ce300dc8c64e6d808a3fd2188c1df0621224e0ee8892850b0774142482f885620ba24dc42b0935376e1f48dda9b5b17cc6d64d9b87fa366a733c5f724e139862fb8d70987f0fb461f4b0d8c062c32722c5d3238d390601b92409c6f171c9794e2f8d1e48b2135c47324e900d601a826a9c57012c8fd4e238cd64aa24a6c247129936363028d8c9c3f19cc8bd4e118bc6158a48fc05b123d38263e5818b0a5a1b6436985b909fa192a6f4c403216e25842f98dad035a1d7c0ae85689bc316fc27286109bb717349a94dd78626054c9be4dcf8be6254c85b8961035e0b0c98a4dad88061fc26d2c3ed0b9e219c85d8199254214aa6cfc22123f9366e2f790a69b2f17e420886bc9b27172404b4d918be642dc4b081ad06c21fc24c2c5cd130936362098101037136262f5860e9b0b3e4c2654d81862a34da6bec18b017243342d181a49aef17a42e1860e9aeb05dc7fb4d718ba6187a2a6c54d035935be26f85a10c3d248603f802d124135ae2f687c90c222b9c48686ed216e47b406581ae9abf12742ef86df099d356e3078d57a3021fc26a4c56d21a535062068f669a7b181c20b86bc9a771d342ae4d39879a07e41574d3785b20b7404292909a6b457c1a74c89876a07e48af92ae987f173c0cd4b0d8dfe1dd43f04acf833628fe437895f0fb1255e4ab84de947b22bc9714a398dbe1fea51ac6f90c95288630481d4943320e40d749858132066a4abc05523e524a63a1864a922f1dd494e490b882e3be225ec4bd098616e2483c66d270923de08d923887730eec1dc885a907f1434198814a8f5b44248a389568b6f3d142fe848d0cd2492c7f985d909ee4b3a2d6c669090a489402d8451123a142e2ec849d23350e461259112868b012c8ac433b8886124a085c35d0721017608585b707a6063c2d683c90322017419d87ad1252353c41f8d371a9623dc9518d4908d6472c6a082d7057e142c51a83450045142e0c781910a160784483450b80ba0cec3d688f71252042c95183c9107e0f4c8e582d71a6e350415f850b122e11641e483d305ae01ac80382748a1735246a7818f0b4a16cc0c88d390a6e142c51e890788b2008a47bc7ad00ba288241fc055143201743d6811b12511eb63d6804f187d1eb60c78191009e3f940279249009e1ba40858907200611a48f184c70322062c06082950952245c1e9818f07920b5c3d6883f1472400241fc917200611a4085804f0dd2478c25484c70322062c06082950cc212349c48e6c8f5b20fc3d686618cc223da19dc33b009e122c4854923817a1b8219dc05d06761224510433b80ba24a408589231aa60cec69e82ab1cce37a219dc05d067624a408d805d0216248c6a989290b6e16b469b89851cce137a4c2d2191a76010c08591cd1a9200dc3308917052a46cc8e5887b1a82230c7fa91f50d0e356c6b18a3f22e5248e02e8929021647349aa89228677248c02e89290216473419d93551aa50cee49486650d1e472c483833b0d5d248e02e89290216248c6a9898500aa046c50cd1cb2491261669b85b707a6063c2d683c90322472c6a082d7057e28d40118a3f09bd248e02e93869217189c37449078316064415580c091ef00dc69a483f9cc204446cd47ad800a04446c84621806e19848d9406b831e0644505802280bb01ac08585b707a616b41e491cb00ba1ba402a82d7068b261426f405da396017402a88f680bb0174234810b239a472c035868f07a616b41e482d71abe1acc4c287071b121ec48b986bc80bb0d148e5862111ee472c02e8041007a364a02ec3c923960f4c16b8c890322063c31080231b0a0d14035810b2546245c02e8d9b1c3e0afc41f8a3480bb0784035810b2546472c48b802b00ca20f441d910911861eb402e84a9248246dc51c892280bb245c8e5806b021607841e483d305ae1a3c332805d0316064406386e1052a3a9c6f28a39107f1ab450547ad831606446fb87ad12163792310c34500d6042c95191cb122e0f4c0c583c9032200ec02c805519120b5c4c28dad107e370c1558271018e12a4483802b00ca20f441d9109118646dc50c86210f4a086c71e49079bae387c73a8e410d0a241a50cc02b236e188432e821b1c6d261600d868f0cca355a41fcc89107e1c3c7308e8f00564da241fc18b0322384473a80291bca) (q (ReplayFast.packedGroup 6 0x519e14680b51c094ef69de8bcea8cb1bb406582daa8c74ac416d511f8886447aa30c17325f1517e33686e2a74b4e943f9545d851a4c4aa2dc1e503c60b6240ec59d10395166251919aa8af17fc401545590ea0da2905d315080617cc9055453844a0b6aa28c7650fe9513e18987510e863ae293cc7d124f1513637e87030c95512e31f86e2a32b25848ca87c907f6062485b896123920d8c065885f05020b72a24c17302da008aa23c1011b1a5116a1f805705ad0c36180830ca8871764a0b436387fa17cc6d68363035948b63e7922ca8830c1c1808c6ea87f0b7416b86972529498e3a69262a87b105c30388030ace242a8c3c5e32662461c3598234a8771d344028e10a87306f45e7543789fe16e2a1ac1e103ce0d3a955c4df09464aaa9e3c40f278d509e3a985dd284d50cea178205069950c64a987d89f0717cc20190b712c23e0a984c411261150be1a6867506a150b602c8180a8571afc8e350078626401aa14c3c32449509e0a99416878721dc1e15425869e19c493a54238b3212caa10c27704fe0134898429385260f62a0fc42708120742a0ec67121dd4bde35f91a6842b085410992f6a83701440bd43c187f2258444e83c110bd506640693d4a82f160485e5415809201d2a09c601037150463bc838ca18b4314295540f81323d0a9e2c313278950362ec84c8861b0c345c5540b906a25a2a04c67309914d8605993610045501e989934aa80b435c20f454d89ea17c42a653f786120c1c64e430d86120c329f0c17302da4772170d3130e06008c11782e0a56f012402682d686830f341a082aea30f34f411a8693230d0c365e7830d27c20ec40fc939b080e0a1c21392b721aa0abc18b86db0dbe1f741aa88f727e70b749c282d6a15b42b421352538f96178c708933106920cf492981a4a7c30c1c5ba53df80ea00640ab53a38d2e1c1a3c4c6030c621af437c878898471d7c0ae93a2861b0c34611840708264f2a9edc0b3011d4e861f68984a3cf096c12f82452021465637693149a730fb48644c23a7c20c34210830d08120f1c1e2810518464fca61dc4fd0ee21d0c9424c2383f24652494c4030be64e8498a430da7c20ecc186436f9e66094c780430da7be078c9cd8287020a0c341b781f921aa088c9ed81d086df0c349cd93df03c604140e8818b276a4ac49ef430da7364f7c9fb8221037a2fe42138d3918460a1c86a81f9055e089411181e30416203461d83fd0202448437686b312523634095815702ba06049a587530b0202dc95786e1061a1aac8b2875f0fde479c1b753f7a7364f7c0c681e3050e4fdc16e93b50d2e4a5402b8d8ca7ef04049cd53dfa7be4fdc1d2939b21da1c14a0253f7a7364f7c2138105101a4fdca02d40517f542d620190b4a80b2f04a028b5ca7ef0c4c1c593f7280150161fd90b4a8073c2c1238f32a8030c4c1c453dfa7360a1c9ef53e781224f9a567c3ed0b9e2b3a9ffd2f322f14ff608281d0a7f7351c12e8d54a7370bd45cf4d3983f20fb469c92af069a1cac09c852b21d2432269cc5cf07da0f3469c90d50d7e4e6a9fcc04b02f54fde18993950efa1dfc3b9879106a247ec0e891d903164e5a9fad1a123e60ac29f9cb9f05da2dd27f2c5dd1fc94fc69ec8b5ca7df180c5868a350c614fb62f884031b3605949d053eb87fe4f629f4c33f07b13f6e80b8f0b04aa3f6a9f3c835187d4f96189877907154f8e0258180a7c30c245e753df82020b5a85ac28705ae43b406586ed216a472269ac1ff1a694f760269294a7b7067c0599251069946561a6919521a947c613f8277009a47c29ecc6f3244a42d685a9314a7af1d7c37687eea7ab1de469e53d3a69636329e8c50920694f3e2178512a79b17bc74753cb820a07529e4c41321954f1e3bf93c582ee0e328c6c5dd23194f0e2e584af0fb14f0605f92eaa77f04140eb53b586264e5486687cf2769456609c9158a5b7176496d53bd97820e6c5ba48998c0e105c44c53bb862a04ac1a653b987c21f5a9dbc78b10050f061e087eea76b0c4c866840d0fa23ae29d9c6930f1d24a69bc892906a94ec60fc82b4a75f1d440fe8354a75b118c0114d2389d2348a9d5c28f24b523ee048819a913323ec44c91cea7530f7c4c253a78d5a1f0a9d2d11312d536061e283cd1b014e8e6d693a1a16a06b27c1cdad1f0606b29cfc59f0b5e13429cec1e724a1329e7e88ca6a70f0fdc9c35139a62a44e48e4539b81222b3a937c70524dd4e661e2834ca72f1f4414583d8a72b07fc9c9c751069d4e3e376938981963fa2912c5f324494e1e4a9895f26ff3644889532f8ebe4cba9bec779254d490605f9240a6f307fc3a88354a5e703f497953758122459a9b9c5cf0fb10f061e082c706d54db61ff81aea4cf03fc933536b831e0c54865535d8b9e0fb49ae8198a53b03ec94e5369a0423f0c1ae903aa6c309dc026827ea6bf03441ff9110a6bb43a4295535b8bca16e29abc14d004547f62ec91fca6ab3fac29d5353879a0cfc156530d82a6075a979c0f7004523ee0b588fb00a6242a44cc89911f6015c0dc52eb8bc2471a954c091187d4a9e30186bca54b0f341e981b4a5472fcc0b28b5ca5430f341a7529d81ea008a948c5c70fb14a1618b8728a4eb08141a7526f882a448a92dc4a30af5494618a8022a4931d443dd4ff58bb2110c7fa8534947f0fac2e78a3f1df1) (ReplayFast.packedGroup 6 0x3f4471b8ff729b22fb2a91cb8b2a430ba45cf551f8fde2aaaa8ec22101e60b5aa8dd0e30fb14e6e04884d08fdf1fbc65d939aa5474a8c5e055198cca43baa8bc7e306f921f6033887d23654cee0cf933aaa2b0eac1d8831eaa0b0ebc11080e11a8150e633a875c86ff0dfc1ec541ba902506a9d7c3b5275d461e20b818b0f9a437c8c3437f86fe50e2a40c01d0032040aa20c6db0e9215721b6c3fb07320c3c1b6543982621c96392831ea7ef1d7c9f8c30f07f60db2601c1870312300a653c43120ad31060b291e8913f254c46447ef97f65204a1c93f72882227ca1c87ef1c22178c0c587cb061a4fc4143840707b2538c3908019026a135ca1f489fa88250e43f793f1080e109c1ca81bd29c20c1c1438ca91882325c1f38a4d061e227c4a99505194d4fc63f781bd173e10049f847ef860e1fbaa89c1a5251a0ab2a88c2411e3951461fe945086672284199522588024892a61d4c31685491e3009246a88350e4a20550f881a5292814d02904061572a86c77f02f9538620294e0aa170c3c19b5439847250e2a84c0cb1d45541e2fe8de8aa0b02fc92082ad027207a419955038316142aa1cc309287154060bb8d8c924b076c4928218a9ff0f843ec54fd8bba466a1b4c2b906d146f634c91bca9f70a0c1f18824a9f318dc3389420a87350e49e594cf273553de00e8158a9c71014a7150f78b0e43daa1cd4390fdd380e0658e029847103411084030be6367c611838aa7e32fec9f88b9ea9eb43bc35994dca9e71cfc2b15499a90621ca864d499219152763a7949ca9e319c4370433787ca0cdca4a54db803e006c08154d18eee536a3f7d3bf16ea52cc3f754cd8d7e0ad2436c30f10d952ce205880d2999528e39384ff063d1fbe3f78bfaa91f0e5ca48548d880e528a3f7c7ef16e951e618d838aa8ef088420690b4866b0c3c19a540784424ff620690eca74b0fdc9d253d78a021ca29e9c79b27a5229e18788a6a7a71e9c39452b592d61fca696cd0d022a045c7744d29882604049a64d279ef204347924d11a56a09d2686cf5502263c92453c397114d1fbe3f793be9a171d743dd4d038f9e0c741ec4d01803a030a3f7c7ef27f933fe218847e949b42dc4b091388fdf2d0ca3c939b0fde101ca6f47ef861a29343f78d0319fe33ce1f6948e8fdf293408287ef07ca53423f7c3e5080e21bc4af886512c253c467983fd076e0a1ca7a90dd15ce53cc8f280c30e5647b416b8017003a1bb413387f30fde179c3af81b90f7e15640c04cf39a163f446884a4d850e0c346868d03149a52344b094f11a4e33cc6cd8d011b1a0404a034d27816e2934a788cf31b364f4c6804d0da1d60a1c6868d2701220ab40f08d2d292a0f94a6190c91a51349e61f8bf88fdb1bb43f64d0d90de257c875830d1a4e0ff4a788d0d14b634b62ec818d0c0a040424e91ed289a1f3ca3b4d2790de257c432896129ea43745738d2d016e07849eb94f31a1a366c693873317f1349e9e98d269a1b344471b8d0ca7af0edc203822129664f5c87654f590de257c1f286bf26e62fe2a79c86f12be14ac5fc54f1850e04046a04d2d8bb2437457380b703c20404437895f10ca258420391ed0dda1fcc2f385ef03721bac696852b0e56505c5f94d2da69634b219dc6ad0b1a0ceaa28c5ef28a153be3a58210a97343242958139297153b64339494a9d70f9c7e854e9a92a43a471b54e78c02536a4b5c3ed12ca25ac889d483222553960f081e304ed538e40994e1875a109a999c5db2665537e40994cc866f051419b50fb831a1f2c30285df093a16e410886df09f6147487d80b728924ffaa6ec6370e0d5366a6c8bf2a9b7160492354d98a162f92a6bc3c112a553561b38dac9a270fc41fb8d12a9a712f429a53b78bbe4eda701c15d0ebe1bb470154d1930a2f92a67c407299b0edc21353b78db21d24298493588224eda3fdc5df0ff6158c36986d91269532e20283ab084d5326347864aa98f1d2c29854c5900a4f52a61c14517d9530638282d8a97f1ab413e5321881a08841d594bf10ee25a46d693150ebe1bb499054bf8756100c2f991c9035a032c0ae94b7a96e3502a5ec4110ef252ee40686bca9731caca0b537d88224df2a5bc3cd1b3d52d62088779101a4a9aa41c3ed29054bde04892f6a9670884070932503623502a58c80d197552be2c687c2a3d30ff43b291e91b3552b611582d686f70dec16b54ab850e0abca54c66b040d529e18d87ff8e821ffaa52d0b712c23e0c1e69138a9470a1c873896510e644e2a50c7090fb1527e88f85af233152762248678a937199c3ae5499866214aaa4bc74f0f8552561f285c9028a0662a49c8bd29230fc420f50e787da173c43390bb21cd44e62019138a91f4e848748fd09fef0fec7fb548d87da173c432895321cf30fc87387d8a917107c39590c4a9130a1ca23c413288d521e4338198a90b0964820548390ce42ec8648875865e14aa1b6c1650be20db443a81aca9030c345d848a3880e109a19bc8a3066d51fe3a7864a8e7b094c1288f0c8e731cf43118738a253104c894517b8df645eaa3ed4250a5951ee8ce9432a8f30c045c5547789f216e2a3ad19d1b1951ce0cf94329b230ff46c88864a8e317cc20181aca8df1d642ed852ca8db100c6c851c98806472229ec5d909a216bc29e424b84963c2aa35c607020251a624e870509bd))))) (q (q (q (ReplayFast.packedGroup 6 0x3c3aadec91f1fb5495e2d785a10a69433e2d3861ea0a341bc840850920a12b7eae090aa83ef1e643d0866b0cca0e8c86787990f3e1e84adf87930c9a1aa433586650cd21aac1d181f715bd355e2f58d5683ef1b240fb95c724ae2e0c5c585710ae62e24ade8b86ab9b176429a41f78d9212a403d90ad2b9a2a64364805f1e323c047878f3b006e142419681f6ab9b1b245c155cb9fda095481a55bf8cca19ac3d087992b7e1b2436390ad1709110600290572112570c01b850903ef07dc22055c589d613c458d55c3800a4224196903aab7f0e8c332866b0f421e64867502ba08a403411e902aa19f4114127900c9e4f247c3bf92b095bf0e8c33587a10f3e1e6456f4c6ba07e3ffc12a8f2a95bf3ffc127903e87471aac33486650cd61e843c9879f0f3256fcae28e610f321e7c3c987a10d5219ac33286690d5656fcae2841b0c9a0e8cae186c915be3c9c20d95c30d922b7c8568c6718d615c42ec90cf18d92b7e3f78c6f15be571e05e82b4874712a482e909d2b8e4174399903f1ffe106c01b83a303e957260e38156ab8f3ffc84e903f006e48ec87ed0fd088157165b786c70836570e8559045201a419c1968037074648eaae0d0990a12419a8ebd1d70e7156fe35587930cca1e642ae8b76a4af174c92b861eab7b176486755bb902a158aadcc5d7034942f62e8857d217956de2e7860b220214aa939d3510dc21f449394d81862e51346c055b59026442aad9c74d0a59547e402951eab63204c99947fd882a1ff2ad7c5c3152556b636992328eab1b643aa852cab5716140e852fd9c6e1ccc97e545d87ca0662118c4011ab5081e1188637040d4f961d493e4a247104c8914f938ea63e4a9ebc0f928b90c7618e93d6a7571bf49d555a987a6017435f82b0a8b700a40024d6b880635aa704c5e31c1134dea2d8d36a5c30f849704c9582ba32524a7c051129d24ce35289329a8b17046a2531980b24c62ad3d357273a0d4a618cc31004556965e38573179550161ef94049a07063c6814d358cce34d26e7c3f31b9d4b562f592d50c1d568e2ac92dcab432f7c2b88bf699bf0fdc1f983f119bd567e30280f124e156765b88f278ae62db2789cf1308da3c9aacdc3eb0fad56661f4819aab2f0fbc1ec559590ce55baa02d4050335564e2f585ed0bd23172ac2d58508a131160688c4495ab17ac2f68ad4a37717b48dd5591a1d24c0aac7c05723f542ce4338da5187e0f3485951b987ea46e29b6c0d126d95636086810902223b92771c5ab0b6a137a20ec41d0699045608b81151dc5562e00b80c0a24f449c30855898d3a192aac3c1af02221842ab4cea308cd55162639544aacf559c5515561aad22a8a12cc259047e407a783d5611e4e091c78355858c6e119aac1c5af0b4214e2657ccaf12d1355e6ab8610a5ab4b5448655818c1e44142a5557f878a0d3aabec21d1aea247aabdc5bf0b7a2f82abcc01d018955de11d82511e0955b60f0956caaeb178c296557387ee20faab8c2c1172530c627d8c30a38b0c5c8e2504d88ea4132803c18d200d4fee9fd825b04be392aab7c3df033555b60f282aeaad7497c26655698ae62a9aab3c571155154d69ab939d2a69559635f805c964716fc2de8b229dcf3b9c78d81131e99558e333866b069d3b9e08b81151dcd5586122825f2045557e3348450aabb2f2c2b68bccaab72fbc2b68bf4aab317042de8beeaaaf1014203821c985b170c2df85bd1859479e08081d08e8f1d1c2964d5b8bd6356a786d1e71e1a091c12e8f029e1b479c78482431e1955562ef84c8a1870c541e883172185554e9ce8351069e07849ab555184a23792aa5c40307f62f12870c1e12a9506ae2f68839035530c618a90e0964b17042e185bf1861148e2e085bf1649146e291851a986b17042e185bd1869553e325954d804205eaaa5c1e304e955264338ddaaa8f19bc22555458cde114a3c1c4110f0651e2893d12703594cf62f6933d035945263e6831322913bee2f4860e8483551477d824104b23c1a77dcefb049a3f4aaa2cffd1e4e08fc8115543879a0d4aaa0c4670c82140aa9fc05100a65002a9ec60903ad0bae2e093b885c70bac171553b8b8216fc68c552b8316494686f925107b132be45c861085c732bca9582e318c932be6578c7705f22be266cc3ff07f63362a9cc5ed07ea2862622c3ff26b12b2e56582e718894a661fc929885c70b8c1738ada9a3f17042df85bd1a3d54de05c81d4aa6b0694011859f026d4cfe2f683f5267d54ce30493caaa6322e42c942ebaa5e0bac54d552f85e20bf45bd552d8bd2152290cc01724310bae17282eb15ad54ae17682e315d544e64b090b7050e103489c55298b3e1ca293ed49524fa3fdaa3fc74128fd549624e80bd22cd548e26f85b909f25132a63c5db298d547e58687fa86ff06341bf81b8a9b319b437242bba9b25494a70951f0576548c20380f3050e549e95882d6aa4b0aec5ba552385de2e7aa6cc2bb16ea0bec5c5537387da219c85d8c3f26e60244a6642bba9660aeaa61ce8f21c63f4215dc3b70575300e0e08b5c8577532ca8f94d917622fec21384070382071c6018b5d2a4628e45cf8bc1061e1f2421383ef16862f941f293330b9a530c0cc8865216e217c15d91c8a9b32ec40e08427080e2fec5fc8b5d0be653647478b9ea9b30f9c1e583c912ca25a485d88771782) (q (ReplayFast.packedGroup 6 0x9b47a2835b0a820b241d1905d213a3ffc7e2803706ba011c91d887b118647d410b909b057e13747bf43a388d641ac7f68ca11f7e22a41ae8047087a1db479a42c9a03611ac812423783ea1e7c3cc82c9046e0e8c2d6902487470e8c28f826d1c7a16da28fc4790b5a3c2a1d1c5ad204108de16481f50f261e7c3cc865f0cba08dc74c8eaf1c2e11e41398d66846f1e643cf87930592197c32e846906b6169c0fa8239004e08dc83a8fff24be1414314832f1f52147c55c84d90e1e426a11bc7990f3e1e4c164865f0cba11a41ad85a703ea08e401381f10d1a158423c800503c2497c8a685050c520cbc7d3851f0746119c02a8ab909b23de4843810d046e1a1400189408ac30b242db87990f3e1e4c32f865d08d20d6c2d381f50472009c7928f0124be1414314832f1dde147c38443a38ee215841d1864a8e1316dc55c84d90e1e3ce2314c35d073e22a431488c311bd197e84e90891dba11e42db8f3a8cbb009c3cc879f059211a41ad85a706ba07d411c81f1065a197c2288505073e18a645588a923be230c63545a79f863f146f884790b6e3bca298c3cf07920e221d1c49f115d0b26234802703e21e843c9868d0f3e1e643e787d11d663b7c74e864b08f207840f194351ad2386471f8f4506b60cb43bf8df506ba291211ecfdb049208f478041f783ee3c64795846b1e4907de0fb847908e6415a0fbd05d08de41d20fac1f10d1a11a43574063893e133a019c0251c65009e01381f50f421e643cf903f00663c3c23c903a8067396c72e85b6804f07d43d087991cb6397401385b71e1d009e3cc87a103ea396c72e81f10d1a12142288b09004e40ec0878f7100aa142c23340278f321e8472e81f50b5a405c81d87990f3e1a343c987a103e207d40fb84851612009c2288e5b1cba00cc26384bf208a22bc26c8709208d00ce0fa81f1090a1e643cf87930f4207dc7de84510d1a2c24013851f0bb200fc72d8e5d1e92471c01284bd00c6158441d84672592015426c8f710592411a013d03f1f7a11442ec904b074600fc72d8fa322fa560ca0b89bd1546009c09285a708ce018c8de8055107a037c42b86b3029600cca92832110023f8a1d1c50508a107de0fa848506b507d63d0879903ee3c3c0fa8117207507d63cc87a1206a1e7c81f8793209607dc787826b11a2211401581f50746405c031803f1f7a0d6c35692cc87470104122806483ef07d43d087930f32412c81a865d0f3e40fc9e881f10d1a40ec0fb8f49095a10e4468882d0746123435743a3847209cc9048fe283ef1e643d081f50f26412c81a865d0f3e40fc9e881f103ee41141d18fe3006e493c46388cd11a2230c49f882d0a6208e4356826d1ce2405c14a8629208e47d4023835b192118a646190ef0fa61cd426e86291cda3dc2298c68d091a258a1d1c2731b8507de3cc87a10e2a40ea0fac7a10f3240d43cf90ac83e30e8c33486650cd61e843c9879903ee22ac8a381f1208a40348338531215507c63cc87930f421934335866915be0e8c44081f71156451c0fa81f11fd907d623581f483e340d4835832d053e07c20fbc44107461aac334866b0d521e843c9868d0f323d143bf93dd03ee0d6c650d03520d63fb47df8ca1203507de44083a315be19ac32687a10f261e6423581f710f607d600280372b8607d2648cfcd1f7a14c47dc41f795be220423588c30d1a1aac2208f450efe4f7435483a303ee1e843cc8c9099430d74196839e99230d6c8108fc306b6011c9b48c9105e6085a635c73b0c52481a440c6650f3e1e6483a8715213114c601b923a888319a43cf8799088241743cc879f08823cac3cc879f0f421aa4220903f07461aac335879300563ffc84e8f3506ae573a220c3a315be1aac33486650cd61aa432687a10f261e64220853111023cec7808f0f006e142419691d7247522063cc87930f421934354866b0cd21aac56f83a30cca110478c853188e63fb4835903500520cb40fa8f3510f622041ab88c3127e1cdc314835b2562406c9038fbe8883110479b847320cd11062208473206a41ac7f6835b00523efc79a835706ba4ac480d44418d921b1c7808f3b1e321424310803721f90e8e56f86ab0cd219ac35487a10d1a1e7c3cc83a3088256fc63584732b7a3c043bf823d1fb6016c94a44418f321e7c22095c1074511061d186690cd61e64220824f1fd911062988ca10d921b1c56f86690cd619343d087930f3211ac2204ca18d56199433587a10d1a1e64815804d252a1dfc7a243a395be1e643cf87a1207e19a41d190348a630c1429881f717a114c656f81f70cd2199433587a10f261e7c3cc8d3b298e51049db85310baa0c1417d8cb71986331466085730862416c818832d1fcd2b7e0fb86650d521e4c3cc937b15be157468a4adfa6f61aac33486650d521e4c3cf8799060a3294a639441276e328c6338ca10d962b7a9bdc7990f261e84354866b0cca19a435581f726f62f1c17982ff060a31e4a558c66a6f72f1c190864d26f6574c5dc8313069d574e1cd8b6ca6f740d48228fe30d8e1b2401b937aaba315b46bb55c18cd65702ae7c35b25623f141ae9024a7a34f448254caf8bd632bc97a50ada07e0e8e235903a83ef1e643c987a10cd619941d181f72159572e2f68611230236b2856d0ad0aba0bec5c655c1849e3ffaadfd5cb1e3156f6ade8f01047a) (ReplayFast.packedGroup 6 0x15a493f92c31dc5086e1098035000209bc1328239009e11a41ea85b507a216c40f0862700ee041408e808f0046048c09b852f043639ec7108d7b1b3a19fc4f2421b885211b46ee8e251c8e35fc6d080470ed2076c018807f19e1084e000846904de09941e583d100960d6c1c582130ab2237c93f8ee28427000401a8213042f085c734846d1d09085e23884771cc5084e01a89410d2a084c3868ea88427250434a8001006a11dc06bc70d1d2101f602492c2806b09cc1328e2d000209bc03e8035009e11a49618e2d1c96378c1ae83d107960e241ea82d71dc61f443e785a303c21a544a0864b1d1239bc338915b1d6e12ac66e407d809e09cc1328e2d000211a403e888b2436035c1098da7008a01dc082811f0b76360a109c26504de0004234835b07a20f2c1c583d515bd035e13982651c5a00d6160803480fb09cc1328e2d04de392c000846906b63b041af8687047239b410c8da70582137475d4001800209cc11c88c7118609bc72582651c5a01f46f187cf0f9a035c6d382bf008a39b410b91db0cf60d5c1098ec081af09cc132826f000208e446388c31c9638b43e885b507ae16ac2d181e109ba3aec34282c10432035c1af91bd1d81035e75d86710e163ada03ec04706ba47d410b8035948a3aea000c8c7118609bc13282390d4224b48848001006a1a044a6807d01ae011c90391f51b32137472840d79baa363c6ef80d71bde1f442da83d70b56168c0f08699237a250433886751bb2379c6f689251bb901f64a6868100fa37546c792431bde035e1af8219058213746f5407d8d02481c91b92431cb100d600082651ba209bc70e83d107960e2411c88c70d4224bc479929307aa16ac2d880350d321a5471d82d91c6a0d8403e8e290ad244ca03ec04f0916336c16192c31b2900d603e804f0fa21f3c0f089410c96388433a8e39006a38ec1b087190ed615042a28467091638a201ac7cf0f9a1e3c921803480fb1f443e787cd03c219ec33f89410c9638ec71086750f1e490c71c80358a8238a42848576800308e413286a1125a4424000867b0d0200d2000c239118e230c3e787cd000201f44a6821b10860adc1ab80d70d32084e2b3878e81af0d5c13780d71572366206bc239118e230c8ed8ab91b6501f6132826f000208e446386a1125a442496483cb07a20784109838b006a1a5403e8dbd01ae388424386950b6a16ac48484de81af15e471488df1dc501f634a8e3500960d14896934b08b6069c03e8077020a038c6ca82c301ad00d61e883cb04ca09bc109838b0fa21f3c2d185b103c225043258e210cea07f471c80351b7a0d14095855922d9084e3e885b507ae16ac2d181e10d32490c8de89411c5219c433a8e211c4a38c44928e38800308e413288c70d4224b488488c30fa216d43e783d70b56168c3e681e10002084c34c92430ace0d6c8de89410f1e01cc33a8357161238a4710924f1c712c264a68219056e23f46d18d9d249e36c2109c3d107960994137838b07aa084c56fc4dd05b22ae608e88fe84272ae411c826504de231c46183d507960b5c1098adf129a36cc1af8d9895bf36547128111172e01cc54d421384262c2255cc3d107960994137838b0472231c46187d107aa1f3c0f08ab905ae2b7c584894d058236bc34a89410c96367433890f51b5612ac6d04b098fa21f3c0f08d95058638d434a89410c96388433890f51c6212ac7124adf8472086466d8d9500e638940888af695730f441e5826504de0e2c1ea8ab9246a2b7c66d4ab9856e0f441e5826504de0e2c46f82730fa21f3c0f08ab915bf01cc47f4ab98f7e19d4325890988be242246fc48b0ab22422463c92b118e099411c86a111bd25063e887cf03c219dc32549258cae1424255843891bf09cc132826f0fa216d41eb85ab0b46078446f8e6f124a3b048de92430c9a19c433a8ea11d6e3af42848439127f12ac744492584e6099413788df1cde10a47168e4b04721f443e783cb07a207843af868706be0e2c49f864b0c9a19c433a8eb71d7a1c644928ebb1282291615f84dd1b4d2506716835f07aa0f2c26e82d71725249616086b1124924fe716835f07aa0f2c34a82d92ae23aea46fce2d1c961f441ea85b50f9e0f5c2d583cb0b460f440f08677090e46f43258ec107161a541af82d91d760b0466d46a18fa21f3c0f086a10cee192c440c69511011a863e887cf03c2237c325867b0d2a1a843868e768d43194c35048df8ce219d446f86810e2638c246fc71321b63b2a468c7171c49233638b8e4691571c5c74248a98e2e3a4a440c70d10fb1c5c74846518ca6194473c482d853e46ca3b6c4e50d8e351239ac6810d410dee1e6837a8e1336248c894908cbf1bcc41f462989e20344314465d87d61b246a246298bda170450c45b78bda35122d3cadf0d1a1aba2b0c5d52601147e43390bb117210f648a852a8747102ca5d42c9893a454211bc29f04a221f20fbc347231507d601387a10f261e7c3cc81f5046e0b241d181f704da40820fbc799046e1e7c0fb43a38f321e7c3c987a1004e07d411b83a30592415a1d1c46906b61e643cf81f5046e10f41d1827303ed10f63cc879f0f26009c0fa82370f420b2484443a38f321e7c3c9802703ea08dc3d082c920ea142411c83a3065a18a47e143a38f321e7c3c9802703ea08dc3d08005059308e423481f704e6))) (q (ReplayFast.packedGroup 6 0x11c71f821903ea011c71f82191d662236762876b88ee3a7210cc1e3068e247c2d585b1043215a40f88ec50f8619b43898ed28433078c1a3864d06b60864311c6670f79086672e8ee10002386412783cb084e3b149c1892d228e4e2c3fb8d8b1b96047c90b4047843237d40238e5d06ba0f2c1e8820b07121f443e786230d321dac0fa81f114a6192a3b5c20b1d66000470c8e5d049e1f4476282770f860e4450792451d01188e6fa820b1d66000470c8e5d049e16ac2d88ee10ad2151448e8277192908661058e5d0796109c1e88219111222348a3889506b63b841c5868706be1f040008e190fa21f3c48e868f0a821dac31187191e8e3b7c6c586670c962944184811f12f908660008e19049e0d6c7708687043239b476c84dd1b69324e1e583d10ebe0e2c64951c38472000470c8251047635a42ba8e3ea36f13dc2be85348a6f069429b85390ce612fc22751b3856202140114051850e350420683d91b3e017402886bf26de0aba8d5c40d050e43349b58191004654fca5651918816515a8c5c3cd069945de86e8fea88831a3422086aea2db1b9c33784caa2a302c40114f9796e23e5c5ba5133aaba2f3a21dc67127090196015843b00c91c7638e9478a25b2ebcae88bb0a24f0fd499e50fd8e1a11fa87ac3131f0543ce2e18d892322435a874c4f10b25436e07784132241420e2099082a1b317e43f050d787be2502856c813147141162029044a1570e948b1509d8bd63a3a84bc4f120ff100432f506b880e43b2833c0b90559412e2f58d9c8fd320243f45047902634ea822c3a5244d4046212827e9e03098412b8f00924f249c127825304764042815c1890f92100ca14502381e60b6a80dd07f0e1a41da806c29f1da53fb641887d89fcf55dc0024f0984a208ec1298f089fb700041564fcd9f9e091477b4fc581de35d27dfc3b7283d3ee60ac81a49f530ff441f4fa7aa364c5279dc11b0dd13ce63708ae69e1717b43064ef3817a44f2777d5b103a53b8e2e192d49dbb100c96a4ec7a0fa1c4c8424ebba6724cda757c091032d3aa61f482a103353a4600083d5055d39ee1f08fd09cef0ebc9924e71901a0752734c80526f9394627295c49c8f1ec43cf8d3c9c7b22cc4894e3ba322107a71ad549121d38ce20b82de9c5342dc7fb4e21a732109a70bc74d102638426f8c0b921b937be05d918c9bdb178405d81a4918b0e944624deb840a0d526f3c5df24c5377e3a683509bbb0c4c20894109bb3435c0cc4dd586260e941a84dc5880a0e226d8c3b503f20d526d7c40125a936ae1fb8d5a9b47243c85d8e369b4310449f24d9d89ce18426c7c8131aff0ecc2134d7b8baa17e4403861e9acf13a47a84d5d8eba1f0a6a8c2530476408a416c4072385196e32d882c9a2b17d430f40d9a5920362678d53112b933768a2851299b717fc2dc4cc18c060e8a65bc0f32a0932962ef8562994317b41fd9126992315ac307493f927e34e2635d5911bb52c26487859295bf07740ef88248c530ffc3144ab98b9e410c8ba4a458132425a4f2c8b3096525061fb841e927f43a48ba493d8e5604e49ae493981222b3a11bc65b046d24be35986b705b9249631b863f0dc908661af82c10431246eaa28e1f0349240e1f586c90b821f620f9c29d005e12bc0f991ab26ed1966256890280631964018452f8d665374370443f8baa56ea137c001239645da000c26f00022504297843f1d1124261f690d922e91a163878eba8b7735941af85ba84df000438b86848003000438a826e91031c5c75b4001800214bc75b871704dd0006000888091e7013c46fc48b00f1222e92790f3234909be3e887cb0002222c297826e91a31c5475b48c79cc61c5c737488ba9e23a32137c7131d1100c6018826e91031f443e594f090fb1c4c6e24843848e097470e483da20a183241dcca519461ccc64344c984924a1a000c0010b6a168c2658dc309911a162978684801f24e449e891b1096003c05445bb9aba350c1ea83cb05b2091c2dd46518712084a2ddc2c118e9084e3e787cd0d32084a138d2b11d8e247a000c1e100020d1c338827104ce3a24255c7131d190d1e3e887cf2b1109c638a87170002099c3e78eb70e1e19c49c28eba80030004468827080030d1c00084ab04e115966a684771aa112ae38b8d4c868f09c41a38881128110fe34a80d6868f0d1c447922b111244241388239087e11ec23a8e62887f10fc38b8e62887f0104015856500ca13a4386810d087d0d1e020827104720d1c23d894d23ea10fe74884dd1b410d1e13885bb047220ec21f87a91d0200ac1a3443f847209c441d843f0956010411c8271107647d44a68e7709ba367221fc65104721cd21a3c6530f9e1f2c1a386750eba141421f90f30e6920ee0208271047247d443e869512811a864458e6e84e316ec1388e2d00021a8441d86851cdd20ee4218d548d4309c40008d55008208e43e887cf03c21a843428e6f0056019441e883b2212230c8fa8ebb0d2a192c3268671236e24fc75b488b88de3a22421c4731d8a1da63da8ea08d43045c744468592821a5475d870f1d1116ee000852f04f915de40c87ba8a5f078433584b18fa21f3ca6444ab808224c4915821a84df12c48db421b88ea48f2109c5570f1d00d61af83671ba9000600080350426490c34c8941042d084e109800108d216ac2d8804f0436) (q (ReplayFast.packedGroup 6 0x1aba13cc00104a2096c6fe404da1c20132135ce491c8611cc6a3426980020f4411bc7a5069d086600082191bfa384c1978db88433371c19683311b8107be33286e280f300bc0f7807904da48a203cc03b006e07bc1e583d100f21e641c5407980961f443e7821900f201dc35286ab0386553a10cc7d10f9e1f2c3e6804b00f201dc35286ab1032192c0e0954c83df00ec3d8803b0f3207ba0f9c69104da4f720f7c5b10b5615a47a241d9849e08ec70e404d8d4a4b1201fc0011c2a0cac6e4402f806e00ec00083d1007e086413b804d046e00bc1a686270002382c1ea8d83055a0a745be402f846e00fc000821904ee0134a728e0b1c96093c0008e0b03b20f542da8077023a047c6d3808f1b063a240f9807f004600bc14e8eb7024604ac0f78de310f621fc021884b10364ddc21484a9126e39ba11bc03f0002086413b804d29ca382c725824f065a3af403b811d023e369c6c18e8903e60d1c3368eb68433488c01fc0011c16392c12783d11aaa09fc11b834f1d7a0cb464386a10002382c01f8c63053e0a7410c4237800209fc6aa8e0b1c96093c744826904d638b411b8c931d8109ae50883470cda2342134c4790f4e3a8211bce2d0002382c0148e4b04aa0d6c6f1835d0f223cd475e42199b06473475b42138002094c1238df882d30004129825f1a7d04662b2847b08fa3a1208bc5cf2809043e129823b1c5901960008d3f053e356201bc10f006e019408b88d11d11045e03287170955042e00081170216383a08bc29f053a361a032c03f0fa21f2c33786e2807f00041ea82ad239a3a4201bc10f000200dc7058e891cde019414a803f1aaa11bc08b82511bca00f46d384dd0d0900fe1ea8001007e0ab2032c10f006e39bc744803b0426043c01b80650002382c1288d55047208ec2ba8e2c80cb043c01b8e6f1d12046401d86851d121ed475080011c1619646c187d10b461f2c3e685b121de53d4373945f26a212a475e81690a123554651811704f2019416a803d1b4d00de08c803b00021c5c002825301ae398c00080050fa21f2c10c8d4d08ea00dc14a86e728be12a47498e41221224b4745879d1d2d00de23a8001000a00dc3e887cb0cc2237425488830dc2233c3368e9304d61ed4742421982d200041ea85b50b461f2c2658b1282d3013c1ea85ab079616c410c921105ae247c134916102d223cc2b442198fa21f3434a87068233043c463810f0076046438987151d11084e2358768823300047468e0f1d6e094c23687a91d6e00043e887cf0cf23b2c08c867b0d02192c0f18e3082330004707803711161ed4752410f8f6600ea085c2a11ae5011e11d82511a8500ee8e1803a807f013c313403b84323b1401f8eb30f6e00ea01fc0471dc216ac1e583d10b6215ac0858e81007e37d42b48545123e38fc1c983671a1211c42398ec51e8a35a201fc10b1d0200fc2358e9c807f011c770810b021e3b1434787d10f9e00fc740856b0b4616c43338edf0a6a14243558ca2821f000470c8e810cfe11c42bc91a51b9624b409587ac8217042c3478ec50ed6011c085869d0d1e043c0008e191d8a195471f8ee1270608dc496892b1ad2451c4618118821f3b847628e3f0ad637d42a283670c36084a085c56b008e3b840008e190b5616c40858ec50caa043c9c1892b118609ec6fa8569246e247c71f427b808e3b840858ec50002386432a810f270624ac461892d228e04646b4802911ba08dc71f81e3068e19bc8064237800238647708ec50caa4e0c498922b0ad6134c109cdcb1eca1ee208cc0590076000470c81691c7e01dc4a6938b1b6a04646c5410f911a042e2b5804700761f443e785ab0b6219a48ec864b08ce15a4010810b02f60ebc4cd410b93360edc694806193720bcc4d3404780760e5410c80271d8900fe4de864a8077000470c8e5d008e35a412a806100763b1432a810f04260d6c7598df508fa00fc0858e3f04fe3c9a087c10f00763b843dd8ec51cba000470c80471ad2095471f827b0992324c4448475228e3a043fb8f651b95043e01d8061008e000413f92b0807700ec08787bd0cce12c40878ee1008e35a472e803b1d6601840008e1903c638fc1af890114a60cac2398dcb1eca3a02087ce5d000238643e887cf07a21a340f8879303ea192c76f834f065a291a01dc03b0f3e3b8201dc061007639740008e19008e35a412a80290fa20f442d887ab1dbe48ec43d88c3099238fc0f1869112664a52030c0471ad2043c762806103c60d1c0008e191cba00a412a83571e6a3b7c3398e8108ea19b4769869d072237d401f823687230d6cad187c0821f01840f183470d3a00ec72e80011c32011c6b4825500520f2c1e886670cd23b7c740923b1106233c1358eb322e6568c1c6406187960f441c5835b071100ee1e583d10076016c02c83888077016c01d801b1cba1f442da83d70b56168c71f80611dc2016410991bd1bea3acc0f887c30ce60d7476283911d01018672e80011c32011c6b48255005238fc01d91db111e48ac03080551b6a043c74e4047809e000470c8e5d049e0f2c1e880470c46294444a879f0f560e2c1a7826d16cd29460008e19065a1eac76f48958c46011c0008e5d07a21eac1a780790f3e3b843e883d10b6209b449993811c7d188e76282198e2e3a72023ceb3008e38fc10c8895111a078c3118346912b) (ReplayFast.packedGroup 6 0x51348f6805320d50cfe1438883080e0cfc9a9873dab520f6219fc883080e0a1c213819f0e7a0abc19f83d9031a222405e93909117015402d82d69113101c143873d055e220c0fc956d235623dca93473d91061afc02e90cd080e0a1c44486dd11ee0b5c9588407084e205c4448665080e3a9c08f82870dba23dc16b822300ee220c35f805d219a4dac0cf81d11f2a363212ec73d1116097412d8efc91171cf47ef825f1ded1cf6127873c9113101c44186bf00ba432c86f8d809107101c21383d107aa0004017834f069a22244458e91055a19b40cf888f2a8a1e9c3d288951105223e1e880010ea60d3a445c88907a200041a6834f0fa20f542da87cf0b46101c445819f24c2032416e82d723a6241ca04488b91120f44000834f0e560d343e887cb080e109c3d2945f0ea21d4c0858895111e053445481e3111522a61ea88a924ce0b5a454c7d10f9e0f548e9926705b9225600087d10f9e09dca7282250c95223e09c87cb111e4f7c9fd488f98e24d74603488987a200041a787531111223613b888b924e2822444c407084e071c44483d100020d3c3e883d50f961e943c8888b1d22248c156488b87a200041a68139069e1f441ea87cb28be222c0859269023e49840ab922704fe0064a1f488b8e561f2c598935d171922261e880012725220e9ef849290ff0c4c8d587cf00023a44483834e90fb005c061487b9fe206b2425c26527b9210e36f90a690631f1c2e3884e90370a3cad647f78f96142a3d6c57109da164a2bac5750d791ea62f484aa8f0f13fc0b785688f03007400c95528ed71e1c3c0864a8ed3170c6c4473b8bda4db228ec5df0eaa1f2c0c68605059213e424e84df0e76134c28e852c8e77127426f84d328191cd62f186df21711a862f585bd106238da33cc7770e7e194c33c45158ada13d430691450a2910ee143843a8d3f0a1c890843b85ae437421d82ac8d270a1c05980f926251a362fc880f08161af2342c3df1bb2435a340c867217652e233fc6eb0a7119ee71e84b28cf317fc3f046698bc64cc4708857929b119862ea92ba8cb3219c85d8d3921a21f5a32ac5f90baa1af42ba86308ca71bfc51a42a7854e0f62311c603232d186e2b1859d0b4a1af486f89168437194c020824d043645fc39a402b805611bc02093708b7718fc1d483130c8218dc75c45959fd64c442664579a9e6510488586d50c9515d63498595221515963bc8d968a131a2c4b144d38d661a5432544c9899a200400244ab8b7a183a243cd39124230fa1b2c5f306c9113e432895307210dde2e7940506ee24221c8cc3f22ea0dde04886bf1c890d9620190b712c247243f980cb0dda399a1a3d03f213e0d7c812427989ea17a42a5426987a21f2c000834d0eb9046630184a30df2137a033c06722fe3a2a06bd54508a619cc29640798bfe1ddc3f0400f801e1cea026c04f090e119c925850b089d00ee1d49162806b00d40268e1c806f000472c8e15065a3b6a017c079005e1e6c01d402f84d209e401b802f02321a7c0008277068e485426e836508f6035a1b2c0010d3e09dc1e883cb071616ec6a343479c4a11ec90a8d4284d309e401b802f0232210c03c856b0d3e00ec00083d507961f2c3e683d10f361e9c1c5834f04ee0b5c134834706ca366430e82bf190231fc63e8c7318ea31dc2e083e70e110d9600083d1069e0ddc5b4434787aa0f2c16b800107a20d3c2b587cb0f9a38746fc8e391b2a0cb430e8c85191a323c6398c8b07ee0b0c2e092d484d30f541e582d700021a7c13b83d1069e0e2c4218817068e0d9470e8df91c720cb464584eb04d10d9600083d1069e1f2c3e683771cb236641b282bf190231fc63e85c10e1a4b521bbc00106be385476d8db3065a0afc639434780020f441a787cb0f9a320c64c8c9b192e0f9c389827084f3046413c42718b8217ac7f64119807600dc017811900f109a63e587cd18e632346478c8b0802170432f421789ea171c97e411983c61a7c00083d50796168c3e583d10d3a0d1c48f805b2b4609c43d3827f0b02189c6c282ad0dce113433c4079842e00dc08c81e3068e19cc017869f0f7e00bc01b82170232078c1a3867300020f441a7866f123e01e42d587cb0f9a16c41ad826919f633f43bf821d1b1a2b9c6278cb91bd20fac4a9930319ee11248da8cf884d3078c1a386730cde09a4454832d0e26393a134c0010e26383a01fc03f1cb1095e0958376842f00bc455802f000243040178037119a00bc08c81e3068e247c34e8079006e00ec10b826911521d4412b91a30cda1f442d585b10f2251fc2b48f7710f909a600083d51cf219b4134829f055e2e0a10bc00107a21cac196834f175101e60178217005e04640f183470cde1c4c03c42698ce619b47394119805e09a408c827884f7438c6d64279806e00bc421869f000209a492e426b906e523a134c02f006e000434f8277244501e675284771d1901361b08dd0805f00bc01d80790f620132032ce43065a39e2026c7cf007600dc13487a500021f441ea804d04f619a433282af0b62168c29a80010f9609e4032826b0722381c7098dff08e620ea135c5b10b4614d43e58e5504d620ea1c8c391053e3a947398ecb08e63b3a1c8cc6718c60cb473c84731d55019613c80011a8e34fc0328ed71ac109e600082791a8e093c69f427b8f9e1f4402684b10c86)))) (q (q (ReplayFast.packedGroup 6 0x11e18794fb134100de2c492ba806b01ac01a83b7006e011c0c28a08808f01ac01b8047004e00d41db83ad021e06160f181e10309043e3e287cb0f9a07845068a15142e284c50783e70b820c3c1fe8d331c320a5c14f885f286100de2128035808e009c03587cb0f9a191c31e84270dc600d408794e50cc2285450b8a130bd61b24440865c806b191c31e87cb0dc600bc0f181e70f4a1e64356838b03b2042c17d8a0d141e086401b8257006907660f181e11436282450e839903b237f2023c1e703c2011c1d98237084d061671f823b1c31011e035810f030a011c4ba83b311060bd4505418587625392087c1e303c2084c0878e0a808f01ac3e586470c7a079c0f086e3030a0d3c1d8834d03c6006c0f0929f1336084c0238e0a869b042c4d041858042079c0f083b30ea657241a6406b83ca079c03583d90b4a017435f95b480d70614035466183c60784446418583ca006c0f383d903161ba400f811f018101ae49081e303ca006c0f381e107b2109c374866126c6222404881850316063400d83b7075a0ecc4f889e3142a28240358a0f141a0fa43e38c3f05060ffc436492183ca079c1ec842503c2078c9b190e11335240607782d6918f3e741238faa8e133f4c1238ffc8cc3006c00f818b01821ba220cc1e503ce55b4ab283d886bf1b7cab643318812437a196c3ad0831009e1af896d004e0e54463833107c2240433093670c86006c45d88bd21760cb433083e10e11240619888c7004e0f841ca81e105fa0c0c4d0899b075e23dc4d943318662275a463c02713720edc183899a8e133f444e18e6106ca202c4ee4027935a1c240e581c50832009c4d9441983c6006c01081e7080a231c20c470993720d7c4b683030e1123de9b994928e1314e44cd439190ce42ec1c84661932e06fc4c9453983c6006c0f08d1129c910660f181e71b890f064058e3287130ebc35687be86bf07241af8389138e17442c592ba8713070c0e681c90662202c0f189ad13ae264c4dc899713ba0fd42f9896b262a3a3c3769023134d0da62e88d1486cf17442c5861e86bf0cc44d689d729d2264a198c64300360b1c196c5850b1e119a163c8110cc10ae6867853883671d2ca0b40d191ba009c4d6403f8b7a1c22013c03f004223740aa838903c6078401390df1bfa387410c8e5d0f4a08eca72899a804f03444dc83f113260f940c3830f007e008446e815503660ae44ee87c9058e104c4d3802702ba524445d889d06d2217a013c9a703c20cb4106899b0662009c8f843318f920f940c3830f03c20d7c7d083c11fc205144a98331138e14ac824874b13ad0d7e3b28367139a3e2c0a294e7138d0cb60f181e11f363f3c0a28331138e404c3c887a7202a491c3b289cc858f26e44c983e5061e006c010817b132e4d9c62088bb117a27344b088671b5a52543af89c70b0213dc0e986190ad10ae620b880b03a506ce06889b907e2264c1f28187061e00fc01088dd02aa078c00d81b313ba105c20a817b132e269c16389c72666275c3e3832b139a05947fb8873104a0ae47dd432b8bfe5342163c1e3028a49f47cd8f8b139a0d9c3bb8fa0836703444dc8993061e00fc0f181b3134e104c4cb82c713ae4ccc4e383370e564b5c0e942c78be60fc41f2896b10f6535480b41b38fd6034415b84190366264c01f802111ba055419689d7132600fc01088dd02aa4ccc4e381451f4503464c983e5061e00fc01088dd02aa078c00d832b07de1024203840b02f6269c4ee842301a20cb44eb95b1138e05147cd820d1336438408e82bf1ec103464cb85f3134e078c4b694db20564db406888771ed23d8c4b482c706ce1fd2196c7c907ca061c18781e303c23e8c80b8fe31f7a0cc41b394d70a550cae01088dd02aa0e2431e864921be16c43e585a30b5608644eb8269005e163488f927313861b1c727403f804223740aa838900360784196817b11e6102486f88f7135a0cac10c890106be00fc3c88e1891ef00840aa89ad03c636f41af8dc904321e446e548f3935a0e5c4dc432d91ba23cc4d6802102aa078c0f08399133624847c48f8706be0cb47c788f71f1924861cc899b03c607841ae83611f223e7c19688f71f3924060f181e503ce07841cb832b137237e420483d891e723740f181e111e60d741b089ad065e0cac8838fd691e723740f181e111e63ebc19589ac91e707844798399065e0cac4cd8fb51c0223de3c994e491e723744d643898042062c46e815511e626b4010801b031a0e240bd81e303c223dc70d8dfb1ba636fc1b383311cae394c3c88e5a91ef078c0f088f7065637341ae8df691ef36ec1ae8db691e726cc1c4c3c9031a078c00d802103ce0e2246ec02103ce07841a7834d0ea6055a468c18b0f96437a467d1b1071d233645784d087130e24463d50d0715230e1cb93f091570e5ca8548a9881a0a1c16e818b07b20c6418d843b0166008a44ac22122c50456ac681151dd6044c79e488b8136026460c4889831e06440118f3b26990cfe2038287067e22241e7834d11164dba444c407084e204c44484071106432c86f8287112a0abc0ff8d80912b222420382871106225405b888b24a1225619f888905560d54336840711060a1c9b586e10d6634da444c883219a101c865828721aa22249ce80f9287d223e873890e91130a1c156840711064374338922d21be) (q (ReplayFast.packedGroup 6 0x1fea296c5df0a59266e1c092b292ff010c03f8fb692d70c6498d489b80b625fa442c5331109225e285891e90ff1dcc18d838c8feb13e4164473d83e2525a34fc7bd03ea1f0a321c5fb039d18860c792e92b510656206934d050e0b5c11580651336065439e45ab87ee17ac95a4195881a4d3414382d70456019405e8091115219f46a0819488331394ab9419596ee06543638b6e832b2b3c59740659d221f442069121050e0b5c3e791d30cca1a7c032811f27f50196206934d0f9e1a7c890828705ae3a4448386bf0002419c43f867d1a8201940ca430ba89236320cac0910b560c2c10c82570372310c5678bfe80cb10343e7869f01223a443e89121050e0b5c8e986dd0cde199448386bf0002419c3e6934d10fe08ac4cd86ed0cfa3504032830b07b6086409c8257071a1d7c0ca8cab159e30420cac3f50be61fd44b28867217606546058419181d0c2e6468acf18110196143800120ce1f3414a82b700ca323c6468c09291a3212032c001020a019408f830b112e226c8a3922b0c42190c4a6896b000a11b4512499b881a0c6418d92e90d3d19f6206828705ae08ac3e5899b25d2063c33e499b8f96103414395a922d21a7a4cbc5ff0eee201420a86bc932721cc85b90bb121a25b6a7f87150c210d7e2df8b6f03c20d7c16081e291ef0ea447b42698f9e09a213cc56d04f10a9e00082a680cb01944b6498d831a4f221bdc3c506f525fe0009182806f174401b41b38bb606ca3c3c6010f0d25f620290aa92f717448db4977875237723aac5df0ea918f61e3863c8acb202c2b249758dae45524b6c0011bfd25ae0008d3e929b00047054643800237f210ac3ed2971076e0ed821485c3190c1704937881e43ea496c3e52191248690c80c491ef1034a2748dd8bfa4aaa468c3cf2185229e1ed88a68fd31994a7c47c58316494a3cac64327591e261d493b48cab199469a433980020ce2323c4110f1118f61ea92a48aeb142c0c8818f08c2008a29cc40b0659108618d872886bf170c597432d901215d43f442c38f96540a160c2110dbe02fc920928d05690afe402933283cf18240f2d5b103a9078e17f8b6283c317045bb40d18816203416f406b88aa14e2030c75f198100d671d860e8043201c32a401f8dbe49ea00dc9a10c8e190c0f181e503ce078401080612ada0ab435f805d058600d400f80510e0e1084202842301a201ac08d801a80d701ac7c282bf205903460f281e112f628bc83380d0806b55b40f281e1055a0b0405c80bf006a06f419640358d7e017416181e3039606f4a6d89a706be25f452e8a5514b6100401a435f87f20d7c0f18a8f131a29d454580358b7e00d21afc3f903c625b44e189d313ba172c01a42c383ca079c3e6840b07b10b064eb81e503c20ab4048956d0d7e2b3c4c9406180420182028c7cb07b100d6273883f05820b0c7b54021804226844dc81e320d6137441640219342014420d835f032600d41af819300a2106c01081d686bf0144323863d03ca07841af89932ada0ab405f86e086bf007c4b6405183ca0784833899303c2078c1ef8051060a1e541fa834d26ce22f49b989d703ca079c0f087cb06be55b415686bf0122017415e83d9082a29e23cac7c503ca079c0f089f10f2a1f2c1af956d055a27ec35f80910b9a0174acb94048f2b0f7c0f081e50f8a280c47b89f504271034a8e405191ba0e540f081e520ce106c0f390e100e600bc4968051042518c620a83d88833172ca7f434d92424d9a198c7950fc10af62e6940481833f3411d82511e05007e3e582bd083203041f7801f0662101c318401f926e104c00f40c1869a0304082894d081623424a6c34d126d007e18482f51461006e00d801f036e040a468c8d103a124de06093ca92670f944c240c186120302318c9dd134e4f644cb40c18182072c4dc42378bf218c201ac01f006a24cc11b40c1820a00d400f80c112670d7c061403583ca078401a82ad046d00d60f281e1055a00d2198c18d0f960cc232fc4f10cbd24c61ef85cd033124ae2b6933c91bb0c144cd488389ba473a436c15521791926395886c804f202c16f402193ae24ac4c98649004e24c440585f92612220c46e839507be00840f381e10c3e17440ab948b06a524c646e802103ce07842c587af1b51192649584170c92106c3e6863d0c86079c0c69221038608da44ac3a7112924ae013892b125b0e5446e492b9326275c01389dd07ee0f7c0f381e10b9e23cc8ac8684924720dc86b4921917642dc4b0888c91e7431420f434d831a0d32446d1c928ca4c52441c3f507e227d21b4c57d06d122062e0860e90db04e485e47c583c6079420989008cc317ac3f945a58886495c8cc458988aa140a29cc02f0a150af615e82fd13410d363e6841721bd0af601a89b8853f178c0d24297806a26e417f89a0846f08dc18482ff12ed08de4bf8301143d084e47989b2821f17b4023c3eb0ed900d601a8405008e084c1d98237021e071c0684237808e0ecc1098035080a034420381c7046e0c1c4b64237941628241738974842700d420289b283b3258442f82bd0fe506161f586c909d63512023c0350812265c023803508162772087c3b70a71011e01a810f006a10140c289b307de26b43e48189008d06162f9803507de078c4b28873035e032c1f787f3084601aa087c407134d01ae16182c11edd) (ReplayFast.packedGroup 6 0x29b64ce81c9132a070c522c999004227141b2844f148a2762527c5451b5929164088a3914770bfc4d14a37893a174c0c685f71b1a0404733870325ba157c511c02f0b7127e6285898893df204451c49e78b9e34fa2b7c9c90ade273a4f0c5f313311cce214842d1c6e1ccc8e048d398e24a2a010c9e7031200842f988d313b227842e685c5132a4cd44e449e180421f24215842d13ce17cc0c4885511b631c44b28d112629234e216842b19ed008664a802090b710a42158d468043152401089be900f2a249318a4a804313844ef899513ce069c25489e110b617c43e689eb13b2273c2ea8021100e155c2aa84d521b1216e4f381a70952278430e8995148a279c2e681a7095227842b581890a9210a4216842b1d36213c42d88d311660bfc25982f30e2611fc4fc49e793ce350a4c1c4e109d2260a4f3c999148a279a4f5c4290856328a4f3c1c312dd27864f089c513ce27ac969810519f527ae4ec8d7b1022174451b8a230bce187a010c3c90041279e4f389d90be635ec4ef49e793ce35ec4ec49e793ce2a444f687c91445279e0c48549085210b421585d51476279c4f589ef09c217143e4885511b612cc35f931e9477288c51bc7c913bd289e2b08a4e944717340c4842d0856214c42a896911b6344498a89de93d3105401049e18a92278466083e10a9210a42158a2313ce27a47e886c709c2410a511c3f50312152451186c7144e324c53d4a2785e60bfc2a48a230d8e289c51d92ed0612261a511c2ff031210b421592e10be60c2417989f91446261c53d8a3b25da289a511c4290856138455c49f9946e260c53692ed14452786214842b13f227f44f084e1194515262a48999038634d26a3c3e10b96351a522c4e91489190e321861e9a6b34d44b74d5190ce4aa2699cd331389353618993c69a6b0c2469a4d478d8e410c7e84c438886310c3958ff524ae1afc49c91989a8726640df89949a7f0fdc1f086850c9223ca69bc72b0fb21afc7fa4d35937607142a489989a6710a421584e9194534a64c087e713212916214842b2752173452246138c26192a68ac58f257515262c785490baa4aec40885489a2310a4215870b0e1e12ca67dc995039225ba64cd26b0969325e216842b0b9a0264936483180e60cea3edc3e126cd152641889d90a921f6c3e38189193233ec4398c9718e133ee3ed83f519f606b264cc9d90a92277c64c87da99f7159422a89b502ca273a3edccfb137607340e5896f132a1f6c418c5f119351f6e1f685c70f8e0624216842b10622154439886512a64db469c8097187e26a428689a3012243943ed4d098a1a14aa67dc9c919f600dc4dd8cfd901e277a67dc9bb19f317cc3e38189085a10ac0e681cb132a25bc2e78cf310aa113c4e24cf78b961b1c9704c938be6324a660c5cf0b9627a265cc6c722e9328e3638ab88a93152464dc455139d326620181891926325e2e78995192b07244ce4c938f8e10b4215885325c225a438587f28a9327642a485cf132a072c0e48c8f93762676184896e90bb17e4405861e8a931f1c2f88189085a10ac2cd885d10a621e441989691fee152c2a489b502ba1d7c2b289df2392032c2b289df0b1e3a3c98a89a90dda17dc73b8d6f133a205c18289ba991b10b447ac1650a9623d443c8ff68e1335443844c8b941a06e2643c1a7032643fa642ca1f22f109268208f330492409a40dc49d0eaa062c2ed87cb0b721fd450e881b09f6192c50894670f29320e0c5850b093a18140808d8d0b72519c27d830b285932066088c7fa20624ca63ac1f923e131ce22f85dd03161154230802f2336128c252801a98e310ac216884e98c710349914c4f87da3512621c5d926ba14ac09c895d27ce3ec2620c5d90e96495c29a940d09f230c6369864a923b015448e4c19881a0eac9914c118b7e412a607c425067d302e20585df0659302612282511fb1301e1d995b102b52ffe20a90ec962703bc16d4ae78e163512547c80b21b12a2e3b28daa94f313c49a14a7597522cec0a28bd6934f19b435a864a8037006c4d349a18036268233ec01b0cf9188600d8620865b006c1964539803614e2185c01b061515d600d85748a3b006c28e46538036194a3b5c01b0ed5134e00d84d28af3006c2bc4669803619a233cc01b0cf1008600d80209153006c45445bb803616ea52ec01b2365296e00d91508963006c2584a55803630c2529c01b2b4d1d1e00d874694a3006ca9a4a4780364d5a51ac01b2a3d28c600d9522945f006ca3f4a25803646f250fc01b289124de00d89368ff7006c3fd48f7803623da50ec01b2899286e00d917a91bb006c46e4a1780364fba50ac01b27fd284e00d93608c8f006c3234a118036499a507c01b25e5283600d929c8f13006c3c449178036245a505c01b1c11282600d8eb49407006c9a549fb803644924fac01b25d1253e00d894e8fcf006c3f3464b8036192a011c01b00450a5e94d8562849f03c40eb42438486093c77a401b852e0a5400d49f18eee473a4f1c6bf159d277699b8ebb20fa11d479249d781764baa11fc6c7121108f611e90171fc608fc78749d38bd6270a4e6c5ed1385197e20085c10cbd271e85b844e938713c432e49bd8b824a2471b4237882a08da4dcd0b712c251c496f8dac8afb13dc2be85689367104c02849ad83f62b9a4d3d47f0bba4494a0b49a19026))) (q (q (ReplayFast.packedGroup 6 0x229425986bf2aea387c72f4357938a17ac3e485bf09ce2ae41ab40e9937626543e5885b06c2062c074850b1bda490414f85e30f9617ac3e4818b085210b421583bd0c1e0dcc48788e7098255d4395851114d1130621484c70982155473240e986c20fdc42d89950bd61f24214842d085606cc07480d706e64b541df8e650f621c3473543bd8b7a26241de924105fa28a2472c429085a16f466e84aa90c35514aba45c58bc623921dcc4170f164f121b0c995001600841dc89df06c221842e28a8501a2298a2e2c7c70b821714530873313c1171606885c10f8e10b421588eb0b8a27da475c77701a206ec1d0898105ea28ca430ca8701a229921b0c9d906120d8442dc02113a90d861b0883389ca216a1b0c36110661ddc43083a105e627ca430ca6d0b821f340c581bb05fe25e4920813910c253fc35f93c090c310a4216895911d2144c4fc483393fe06ec4c54733885a10ac2e2c1890bda0dca2a5c4ff02de05347f743b983160084214842d0bc617142a588050e662a3453d8a891066281c3008861150616f4475872b0a22239c48790e9077123ae10882ff145921863e584f70e96464c2c094d290671f2c0c588330a162a0a419c021151a17b4214842d0b7a12ac48788e70612144c4c881391bd9152e2e28021085210b470893330e56152c5468a7b150616f451c8511145a239c48782ff14ce071c4c884f1037a3c2c503454b8b8a20cc2a58a7114720bfc5154833a666171401088ef106616f41de8a8511d6298a419ce11266219b433c8e110e5610b4214933311de1444473890f230e008454288611065152e708854b266123be5378a7d14be23ae2ff8c0a90c33844998866d09e219e453081c7131520ce78589fe8e67204c4028a668b8b0084214842b0b8a201454685bf09ca20cc54191930d7e1ccc25948338b7e10a4216842b0e6612cc35f95750e5614448a285928e67229458445c58952178c01093311c224ccc35f872b12360ef42e291870a9627fc54285ed077d171625483bd004210a4216842b151a2a0c28884e513ca23aa2a5c66d0cf1152637680f31fd10d862f68360877b00840748a7f0b8a29ca074c5bd0b7e29ba071c0e901c6008a1b0c189085610b43e385c1109e243c440400b804227544ca800b0b7a16fc2e089c9138a27643a595b1042228ec4dd41679bda0752005c02113aa10b4005875f02cd0d5e4cc81bb12dd002e01089d5085a002c0b3d52d1066244477d400b801627641ab89df100a059a1abc02113aa17a42a087c906ae204c4dd8ab9133206ec4ce435780422754999854882cf00844ea85e9085a461c4cc92a7082223d44da400b801626d401089d50bd210b4513854b02ca0d844cc81bd077a26ea005c7330f8e00844ea85e9085a10ac1ab88ef192a18bc009800b0c56069c0b3886112921d9a513c02114022752477c021144e2752399c7c7004227542f48429085a1d944da8c9713921ccc4d783a91932057413c88ef11ce144c28881390e564b9a64cc313004227541c6840f1572266264bc02113aa375c4d783e7192e26ec1fb82710e164b5255cc42d08562ae264bc02113aa1f1c2f4842d085606f464ac999157306241b943bd8b820f841de4a9195220b221dfc429085a10ac73f8e7d06e50ef6216842b006a0ef41df8372952313ec5074a6d8376261a534c2ff145114e62ed8538944f10b42f49580940320cc488860e93db181c60549738c06302a472c6030a71238e40c87ee81af178c06b829f1c3e114c337957491a71ebc3da85628b930ea4973456f804213945004549804210a4216842b06e639f475684830b21138e216952d220a1ea21dcc1bb1321008647181cb0042138c4ca4021804214141dc85490ade26fa271c8d3004217240c3897311c60ee4214842d08561f242cd885510de2394a4a85130a2204e439589cf135e375427148d391a6277a4b9c8d3077225cc2f985f1151125ce46988e3038a0ee44ff85ef140d234e47181cb12e5138e3e4818711a61d944da4021804226ec27181cb13be25ce0e289731331234e21688d292e71f9c4ec83b9139e1f1c0c485f9085a10ac2f889950b9e166c43c8ff7297a26d2271c0211376138c4b949e1837a27fa271c8e31392205cad8858b032607140e684e31cc227b2271ca6d030e1f24216842b09c617bc2cd886f13b24e844b744e38f920ee42a48a6913fe138c4c5498f902a28e24c2c1c7131d260e214842b0132173425a4973839626521dcc585077125c6230807689c7138c2f985cd19290ee61dc88e3804226ea1dcc1cb039a07144c18ab9132a061c2e689eb077212a4214842d0856263c4b88973261e1f242f986bf21450ee62e681c5085210b42158099096a238c459886f130a24cc1dc80d113c2289c35f85f3261e28124f0c42b0b9a10a404c84b511c621bc49980d113c2289e5138a909307073455c854913053256214842d0856061c04c8c9893c31f240c389e1192d2ae655c8a6c992734e42e79004957333f40e2881513b233e44cc4971804215244c389711a52260c4f5898e93db33044f685cd14ed192685d88671a7219242954a6d9cc227122bec5f50af9113e1b2844e948b00bc2ba4021933a07240108995138a174c536856b10ba070c52289de94db267401089c50ba610b40e1899914da277c2b2885d136a16144e785f111e9) (ReplayFast.packedGroup 6 0x15b469d8a48885b10ac16187e110b62a1c5258805100e34ec2ef86bf0c1629c2215c52710b50b0e0a5885b0a4e002c3e382c283ff1444005885b0b86061c216842b1a7a473c40284af0f8e0fb40ff8855121a254c30887150fb107fe003885b0bd2298438281fe8a1b216c28685278bd2273a286c00b0a2253143bc91cf095e1f1c0a582c390b6170c0c3842d08560b0c1b944af800e299438282f31485052e0a582bf13b10d5e432890d12a630fc9e1861083ff0bcc520414b8a220086003885b137620cc17989c528d626a2009c7cd0a220634005885b0b86061c216842b1176004c010814b13b21f1c42a85e9139e142c41989c482970afc0094021800e26ea009c0071376272442d800b0b86144446088b9002638cc40289d9117a42ec1f687d90d7e14ac39588671a721ddc8e794950a1a26bc2c98c3b106623242758653138a268c4df86a903fe3b42009c85b00160b0c6bb89ce801f23bc32540078fc2277c0038999095e052c2b5800b001e27641f687c710b6170c0c3842d08560d5c010859b10a631c448d886f12ba243c09c8c3f0a561f6430880910e561afc96d801280431f342578021029514460038998895f130442d800b0b8610b4215800f13b21f1c0c383730bd203444e743bf8afe310a1abc85b001613944f5402190b617a400789d9000e002c4e78999031a07042858d3312dd003e005885b0b86061c216842b001e130401085270a72179c1b940218982003c003885b001600842f383571816164c4e289990382243c4b788a5130500862608809001e002c42d85c3030e0084216842b06e60efc758848301a216421abc5e71816001c1ab856f13f90d5e2f38c0b10b61394009c85b038213c44c3400f8fc2277c0a580070a72181c4cc40078016216c2e18013000e0d5c399400790b617b400585c3030e10b4215800f095e1f1c1f6859b10a631c4437895d121e14ac3ec8915000e052c52f43578f8e2762007c00f0f8e12ba007c00b030e10ac216885b0b8617b4429895d06ae003c395852b095f004c4ec435790b617b4009813912362762007c00b002626242b5853b0016061c215842d10b6170c2f6885312ba004c00786bf22ea0d5c53b844322fa29ac27b8571150d0d5e005818710b6170c2f68c71121e3782007c00b10b6170c2f6842b085a061c2cd886f033602442b5958318e2243c429895d0026459c00791751bc229da007c00b10b6170c2f6842b085a061c2cd886f033631c44878611095e2712003c00b030e10ac216885b0b8617b4429895d0a5631c448786110b3621bc0cd84af033220dc43c86330c5e001c31586250c5a0fd41ab800f083d13063f089de8027004c0d387e10016064c01081d301a2277a214ca390896551c1b0c6730ab9052e3f0836110b5004e42d801302960b0a1ddc6030a71004e009814b834e002c0c980211ddd004e005885b0b861ccc1dd85ed0c1e243c433819911ce243447687d30fc218bc216862b09823234a9687671286215c8ef8013292a2a0c7348a568027002c42d85c30c5e10a40098007085a18940a587370a2113063f0800b10b6170c54484c1100a498c69d83bf1d62120c8a945278bb610a440489111cfe149c75849798ad603a23f0c98500161f84ad8897913130fb44ec47e1885a10ac42d800b0bd6170c3e481870fc20dca4bcc00b10b6170c4bc886f033602440cc8139130a17ac216842b2692243c30887c9030e0dcc2b5885312ba56c44ec852b0fb24f0c39586bf25b627124c2c9bb10b617ac00585c3085a10ac9a4890f0c2225941fb870f0fe5003e1978ea9001d20f642d85e9107926063a98dd492f3002c42d85c3030e10b421587c90bd6166a33cc6792a52194a4b6c40b0c06188c50b873d0d7920f6005885b0b8610b441e952c898329f4525885b001652540a2886911d213024acc77b0ee2192a4a4c4f72a0d246e0058187085a10ac64949119012158a47ac3df02ca17c443d48ef89fa4a12475c4490ca62a4493848e5900a461a441c0b9034921863008a030371002e010800b13a91fde441890a8017002c4ca42c385862722074c5a91d45002e074800b0fc327242b9856d193626fa1dec3bd217e218414f40b5816a008a06bc6030bc61f2c0c58805146a38449988b0d0af2035c39f8749134e194c33c85b90fc2140c3c9801d003204bc14f80c50236047c249956881d303a43fb89d9057e277a3fbc0e9001627642f5856b18e6464c35f89cf0ae226fc33d860b138919ee221875508ae3102305c429085616fc272867b1bc10d864ef89c901a20b0e2b689ce81d303a42e087c7085a10ac0c485ed10aa24344a9896d0bda1f1c2e08189085610b442a890d0c220b0c0e389ba86af17b42e083f52b0d0b0e278896e81d326640de81bb191d002e4ca836110b6002c07485c10f921ccc4b78999037a0c244dd40e98b821f240dd87331331002e00589cf06c2216c4ca80e9058606f44cc87c903160d5c3fb87330b7a27221abc9c50f9216fc39942c3932a03a41b0885b031606f450282c314ee1f24399806b0b7a2a02161c3610312216c2f587c9132a10b421585bf10aa243430684e7130903a64ec836110b617ac4ca80e9027226ec1ab88e505861cd453444c1885210b42de8512877b3d94971957486af17ac3e48429085a10ac1ab89c50b7e182c486890f10aa)) (q (ReplayFast.packedGroup 6 0x18240ea86010316273c0dc83c5079616e42528461004627ec09b49cf88ca177427b860903aa062c07b80fd141e27ec09b83d109ad1196abd84648db705d40b791dd0db526be27e93d30ad11196232830917922e9c4d78bd08db705bc5018159016606942d0808e88cb18240ea8a57139e24344b08a4914b2178c2f59179078a0f1c1f787f30fe2117c376875f0af21194aba8a330db62372524c5e30f96182452481d494bf117c2bc4a5794ae297c52cc16f02ea2962532d39714c7117c3254a5f8bc645e41e283c708be15e452f95750db61b544ac8a619466192a52fc4650dda55cc22a8e5088cb1e9c39f87490f221f742d487870af6192c2328a5982b2008c059829e94af178c3e58a498316135c27e845f0af22924525c9d52ae929263d3879114871e1c5074a3b85ea31da519c4fd0e5128b61ed948e94574c4c01149c98166008a32bc31900a10bae68f8bfd17d22ed45f884e7139100464b08dad216e185417594ff0fb61c6432b946d0021281668c8d171c6e33d24efc2f11745273e6088bc89393368c30849c5a3ba0f624dec2ad056a19947e449af9796139c2f589bd122b1154ad24843941e05d450191dd12290cb6196860910850cb64b7863329c618cc4b7840929be271455489bf14720aa4a448609135e277c19649c5937e18cca2089c912dd210e15481d08fdb1d7c3f682da8f8b17ac5fb432d97ee41fc5ce42a98c6625bc2f189bf221638443368aa910860cb414f818b0f96273c4e282a91146101c14b83d90f8a4fcc31985e3031625bc3e594e30e4204d426b49c98816182a4dfc96f102618ca421c63312de072c5158aa9102656c4a6794b30fde13c44df473d8d160b6a196c96f065a067c31985e31552204ca678e11139e0a1ca89432d92de072c515863315520cb41e3840b08461fbc39e8843139126feac989bf145a42dc48686110b7a2faa196caa913922aa4515863312de178c1968735039628ec39ec9af0e7a564c5198a048e7b315c2df873c94833d340848f72947734bc67693eb18b1281650286110b7e3492519c90d216e28b639d8b9c865b180c1964a2b837a25ba287cf531e96143c7a14a298da628223cac7950c95289e00c8466826304c416b4a17a882245a503c5bf0ae610c43068e3d096d1ff648b87fc940b30445f149ffa7ae008a4fec31900451cf639e8c5c93f30c7cabc829e8eeb2014a20857929e6286c3ba87fc93ef201428641ff89f607fa4f9c90b28ce287a4f5c18b0a3b1f2c28e49e5826650b24f0c10127e5277e2e185bf185d2766349830a93ab1b6c36a864a84d724641ed826a939f0c1c1808c6c93930bd41808cb2938b0bd41838c7a937f0bd46264923921e2464a41892293770f940cd49b58e7642dc48685ed0b7e3672413c63b104d169e3de869f0b4e1f0a475c6bf273d0dae393850283b7076c1b548298f9a181c3fa88ea8c6b20a431a44d18b821844880930284c3403c268424b84c2092a41cc5ed10721cea4d7c4f11a4518ce3198bf4935304bc0ac463395520c2431949a385fe2e224cec5c729fd26661fb83f11a1d25fe3e79168800f001c4bf4487800e121a0edc00703b5208e0038822802b001c00a482b800e20aa008c0070021218e00388628c6b001c31a48c1800e4a5a448c007112120a600388289043001c41046338c662aa45e688c103962d044cc81cb168207145ad948d095e2fda4cccec9171126568df817c93231464164498b9c8a4b8c89e4989882606e24c3c5d30b1e21724c2c7cf1439260e4058cba8c6718cc4b7caa906122f3248dc40f123645e24a1c31307524b9ca308781148e2834a33491b943e4f8448ac4a527b5244605f910c8c6718cc5f94879861e4a62319c63315522fd4460891110f23b249378b88922323045fa863315522fdc2f5887909e217047648611111e2e22477c867217630fc97b917491832aa417a8b9c90f306f45a0485b87ce1db242ac58d188520f62e18c388c6718cc0ea48339a6e1f5a403cd6b17111f864b08dad0ebe42dca38815d071e08ac7c1831901691f561898da488570e9421546338c662aa45fb94b3060e2dca3b7c31b054d19ce950918b0e56067ca6687d48c672fcc3398aa90bd618cc143840717ea17045ad8a4d121a1d9e27886108c6718cc2e0873d27d62e7239ed09718991cce0fc90d5033e3882339cbf30bd62aa45fa89c3171118ce62d93eb19dd18be822958f12f918b62c5873c8c17180c305462b900a5104305c6bd0ede285a28eca910a3904c6098860a8c4b20248c3437b826220b41bd860b80ae06022cdc3b3067d15fea76890e8adf313c29cc70b2ae5149e2b585119886559a286cb0d0af1138e02184c181a610b643390bb085912be4078cba885b001c1f685cf1a72066c7e88125005a48721b1c4030f92062485b896106c6217a215c3131b4a004a161c313074e308a15ec2871085093e4868de083ff053c88f414b9c6a3782010c5cd08060af46c8956e802721cc4b28dad28e21d7c0ae90448017093c6ba4007898214440038e330eee473c4028021095d001e0a5800710b614340ff875f0026002c52f84e314c1004e42d8a5709c62962005c2c30296216c0ff875f00160f7c0099491072e10b42718a8114d2216c0ff875f085a138c215814b100a149c51c8a6e89c715b4271452790b61394305883d0d7e) (ReplayFast.packedGroup 6 0x251247fc5a3157223fca0d434383f2435415a918b06864a8247fd1632a7e31ea10dc0a5040e166c10e83b3037a509c9bc821b11fd25165b288391691086e22a8e5101b2113403d8a7108823c9483e90570436408247fc7c108aa20ee22f86ae8f43251455c423d855a099492c4207947a081c052823d1146533c2d485810b0e01ec3d787b71ca2422483e8f2504be11344ee883a8b530294a7081bd299e228c2038287031631b43bd87710f2e1e849188a1d04ca068c0cf88ff282e16a247fd2b7253d16a622a83ef9ca2036483e8f2504be5672132c2b10ce20ab211ec207014a53841038c5b014a034411e856b0b02161c68f8e5104ca109c1f781110b523c943aec4610c4d16a6086935918b904466968111231e3de2132c5871ca2160405280d1076e087403d8c8d20420914792423d98e6081c0528c8f18b6062c068875d034616a4132821d191a28cc11e94a91e1909963b880a518b603441328d1f11fe1f0ca1c827e91ff1d7c0fa86ad1ca22d54ae58bde8b5317f42d4941b08aa118472880771a4d1d760528427078e034415882ad0a5e19c4370864509461d7475187c30d3e23fc71184551ca24da45dc4c8f98e6029406883b7060e323668f84f1135d16a63de87c10b5246a4a4d49af935e2d92645c97f1511081e1038a3d8bfa28f2636c5fd08aa31b401783d898ef08ac0bc853e98e32ff45da885b17d10bae2f58b60840f13c40528207080e31cc68f828718b6034463885ed0c22243452682ea98e302940688c5d96c217ac5af8b5710b62d3a103cc73040d1c7601189c9011d11962e085bf19cd099622a8970840f31c4103830716c9081e2fe8c5b18e202945a68207084a108c2788d1f08ca099413382730a7e05740bc817103562724ac6426583f600043bf84f103160294068871d0ad6164c48690b718ba09941138c7b071a0c644e4958d174647245a64c5d8b0e14fc493d1b104f91c763bf87bf0eba118438e8c7b10fd081e27882068e4b13f4a5193970c95081e052842518e2316c0c5872516ca249c10394a91e1a28ce22a807a924f1094211821d0bfa249c3d887a50f3231b49cb8a330d5201ec7f347258bfa029421284230316317410e872498bb087462e4c7189e2347c62d80a501a220e468f907f16c111962128c77044e31c42128c77044e1dfc211818b20221ec4356802f18f60e342b4831908c931ee0b891dd133531de3bf80e10a7e0ab40bc8171139126be83f8b788e4b07ec4d7879912b209f49cb8725003231c622a8076935f298413e89af0b0e25c24d7c7bf18da1d744d78455236129863d887a50d4a31b49cb8a6098db528c2b48461225d317613b82750d5a25c262dc1bd014931661f383e5185519e623e84711e21143616f83c500f21ddca2086790a19147e1f6851e98af139483f451f92ca147c4b44c53a33a377a626d19d06a131060bc8171139d30f64ea8d3a94af1d6c52b4c3987ee0fc46294c2f8bbe1d1a2edc58109ee176c3a5919304223eb252cc581248e16043bd8a589847341c69594951879155e2ab87f693670a1c4d94b21900a38ca585c949226d2c165858b28957b2af4a4a8b0496172b0c58594e916552bee57d907f1641041e79581071eb1302e50789ce9507063ca1b4a7b89fa2a22052c0a52a79273e4e780b7004523864708aa68567497c97182b294e315cc5ac8bef0c522e6a1aed01d06ba40da318c7cd050e18c2520ca832481029663980a488cb272453840a58c12075405284650eee1fda06cce5120e902962328a41265230bc22a860914f6490414a95611ca215640c98fa522d6068c0d881a71e9a55f47b9802d00fe4074052804501b129066398a4094f729ec0d24a198bda2862520c609181629ec2328c0b1846115461792411ca206948b581b114820c24ad24c2f8eee17fc304855f03aa1f340c591cf09aa452a611c559181711943bb86090fee0752543c17902e2008a232ca8708ca2aba543cc7308ca2a1c6058c231441292e2f1877b149615e2611cb23154a1394ab986ed0de6448c54d4c0b88ca2a82593c3f7121a4dfc48c4b09872e2a72568c3a91a992b1e5688e37158d2ae62cf92008af715ec3254a7b94f60752546c31307252a1e3048a8703a92a2636e86d70c95273e4e78022950f180451ed241017e17840c58455005e28f206cc0d9108d2a162e085bd164d15462a884d684c34b041304a83817e17840c58a3d893a132a125c24b0491044608881091ea9210e3a682108997132c51e84ce88cb18240ea84650a96210c059c0b3150311840114a7f8f4e1ed41a84a518f221e741a848438c120754232854b141e18240ea8601108611940dc83c7262629421a1c18b0ea20d0c9cb86e094fb00049f44a5188c22942421c60910860752501c175140647740474a7b8166280a53bc5c10b7e2f9a539cbc5072e2ed24efce3717e11b6e50784ff09ad119630481d50db636340c981a708ca277c87f4a718b3e13fc7dc46db8c12075463981b10db5299e92a8a670e0d1aa635186a90c95292e3b88791149529be2098c8a94db1c843df4a67863e4e5a232c60903aa18040c584650bc202fc920849d14ce13fc535c5b914d311540174a6782b2142c886802e94b313dc517895914af1124ae64a4982ea06c450189cfa3ba3812232c60903aa1194421c16f1085119623285dd09ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47cc15649af880a25fa4cdc28721d6088c50d8d03139d22a6416822b1151043620391ed021a06e40ba8c5a92d708ac416487d965e2dbc6798b768f371f3466d4797a2f205bc43084a514051dc62ff893481132a240444675a3164352059c179016519565998c3f1741099e620826687df0f34145838d0f0a192a133c38f071a0c6411389ce82270e3c1c6826722bd043605b80bf127502ce6ba81d11392067c0b8896a8113477452e4041814a1824059808900820a1ca6794e1288e0742033d1e521b9010604480b3014a1824a0f810d0b0e182405280b301123efc2c08113085228e41d987af180e19543db855d1eba394403d80411fce0aac0d1805f17aa29d4a078b3a808301ec686907d1e4a4084845908913ba0aaca2d804100cd044e0528609011202cca0f810d0b0e02941db83b30b0215ac0688112821b029404483ef016618240e88089021a029432a94e107660344204818d08be15e433a81b1157119563b886548ceb17f40dc881d02de299a086c089014a04341f7c6090166507a176c6ad0f8231d43e087c305da19d48f8410d88aa04342fe8089014a53841db821d0c1213c41f784f708be1c946b682c88e4b1f3c5448e9087df01ec83a90211e4a0914ace410d816618240e8845501120294a7083b7043a02cc0688e5100f604347f383ef0cd620ea1f7c0a5076e0ecc04494e1043a394403d80d1016604347f3900f081206341f787250f2e14ec9859259054e47e45b3472583ee1ee232ac77b0f2e195234dc5b30e49092e54491fc849309241258f0f049a405a32ac9d50ab9159ea8094888aa356ac2ac8d8c811302cc04495ab0aa202243d887a70f36159c507831d09ba117c54484f116cd0126029804904f915460448587014a204c2c08609016617940c6802f0aa2159e0528089081218042ac81b8887b0a1c96390dc8113115404440c3881245e40b7831f1389022605280c3011200bc059860923ce0a1c4168d6d03a21a6c4cd9446868321cc85b88672176243421e40c3811201ec13680c309e20d021aec1b103a1030e13685670112030c01784f1016618246b681d10362142c07e845f2b3a08cc7e0835d0a7e2da22b3c08900f6029440980b301a23944136810d06833d747868fe70cd648ba136c4250149043659289ae8187022405280b30c1201ec52f80890c1202cc052807b01a2204c0e88d75043a1a6c2128e5101861e940868c3b0caa478446e410d822a52a412b8fe7021a117c9b2853a8187182405980a5011201ec068881303a2045443e869b1ada108c212802f04da030c1ec83410ace1efa1a0cc3b0ea20d0429788dc81870a24061426d9aea05bc30091dd07b20dfc5364089814a02cc304808923ce09b262dc2870876381468180229427101c14390dd04ca24bc370426d905a0a1c6a083b7080e166c01788131ada074434d83d90c020dfc0b7831f0e4218ec32287bf04da1f9452f8f38811302248c78a1296cf406c538c70b0e2641e2509ca1301111a6e0e884232825022604480a50166182434d8a498db61e6435586a51492299632584dd12e9292627e81d10362445a36dc3b704fa07440d886db043a1dfc55c4a33831e450a34dc089014a02cc304869b0f3228cc2fe81d1084606e43c38a4894bf28cc08a469b814a02cc304869a946702dc49dc1d10846218234dc69b03a102260528813016624ec355808904e628cc8f28a43a0160ad2519c0891427029430480b303a2108c30081b902ea01da4a2c1f925424352044c609014a02cc40983b712761e9435586a501121e6452181d0811300bc08a8d6d03a2108c43e86011aea06e4898827503f245343758725018614ec044935a9277029430480b303a21c761db84090e3a13dc45f893b00aa087447f493b8c0206e40ba957d11ff01dc13e471d9026179438e86db831a00bc36d471d881218040dc817500ee1a6e6ba83b7043a09f2059c0a50166204c2f18a5e8a6f062c27b85810bba117c8cd84a30a6e28bc0cf8535229a0ab2176c93b1ab905a60b48d54822704341768b9b17222e8c3508ba0821b2d9c5b88b7916ee5674350410982123bb40898f3e821304340848ee8891f2e6c2b98b968687161c1db90f7274e1ab48f8867512b1086e24e85fd248217840c583b7084e0f2c2858a8302b1081e1458023094e1c720d1cf05048e3c72088d34f0e0d02ce052820707660d0c6bf83c5078e4e5405980bf0bc2490485390d50dae544c4ac87bb0f7a123c88e40b3840e02941d983431afe0f1405985871ca204440cf8e2106a20aac3d58ec68167081c05283b3068635fc1e29395037a30ec2cd821b034602ca1f7c07b07dd086e10380a507660d0c6bf83c7118a4354156821b069611542d34343814a081c1d98c3b03160d0c05f9241084623fa1a1c207284e347c05283b30b3606f4211869b0b0e1e9c3d88e510686067c509807b12890d0e10394270b0e394401780a5037a347c1d98c3b0b36062c1a1807b128a4d4c9ca845f24412516973821d12891a6e103869b014a0ecc0cf9379034606f461d859b016728cc22a802f016528ce23091f2816717f446e84d5150602ca509c1f925e20d543d28a128d37081c05283b308460d0ca138d1f1876062c34d88ffa6a64e54532469b88aa394403d80a5034a108c0de83b30b36062c08a88ff0efe1e6434d89459e1a) (q (ReplayFast.packedGroup 6 0x236046916e840f00940468b4c829300945ca40958a561c6461f9175013e025436186cd0c6904a621a84330c690096179802481ab2cf46398be0804b04340468c55179226dc5e98b530bfa16fc3e48401107e355c0c4861114321bb437a86f7121a243c48980cb01aa034c22a90b7114a22b406f8ea3178e06b46f484950ad6213c094871b0b022f2c21884b3096a120423f80250c9e18d2086c10d0452081c0a485ed08ca184448790bb173239ec5d042078292043417f820716f5095e0928006845302345a6814985e604365ca82572a760234086801b159617b441c82291629043612b953b011a04345a983ff0bda1844486890f216e42ec0d6815d12ee0cac5028bd110b62e9a086c2572a760d0c1ff85ed021a184406a80d3121a42dc0d68bc9029217b42514149aa760a542f68611121e239c4528105136e2f445db842d02be1b1c42d8b39174e02e48c68bcb08aa2f1cad28431140e12cc2cc8513005a052442c8014868702345a94257972a09b4103c8050a190236283808d0686095c283820717420f845cc8ba30a4717ac3b6420787de03c420b82068a0f0bcc1a1c34317290eae26893030da2165c4ad434386860eaa251cbc917a213445c04343868603c412b953b17a62f442f58401107e06ec30886ed1672243c1f6886721763a8c40e868103321f5c24a8bcb0a0e4d221a1c25701e206ec20b8bc917a22ce46358b81040f081c3cb425789462c841a185230036095a291c0f1037635d42918ba28a4b0c540ab45238bd62ccc5cc8b930b860f7c308890f1232219c41b823b2ade52445168091072a0e6c5c88b650e9a2512046c08d1535128e179834287df0bfc5bd434386862e521d5c08d15410d0e5908bc917a60bb62df907e84db0ba45c0426785de2daa12bd52f153508ee5bd8ddb166508a658c84d115d5081e20b80af023621820fdd4230a2502360fd801b011907ee00d952e82f330ec3a8864a821b2864a9c8cd881ff291c14f40f99ff20296a97808d97020b9c5ca4053a3f2134a020c73f0e92237200dc609014a014c086801b080e109c14394cf047a159c0e8401b814a0434a7080a500a604340bc810101fe03e4a67801b256241aa00dc0a5008202340298407021a109c1d9860903a232ec56a8d6d050e1c0c37e8a5d00362abc2d481fb192105e60868053014a20b4a6792b0821b0294029859b02f202940298609021a081a113d1e32b51081e63981d0821b17f40808d8d2246043438186fd105a10940de84f7080e0a1c4098581145e284c33f82570b4614ec1bf85ad0f7d05e605280530b3605e40528053080e0a1c0208813150a2abc2f5820703f6183c10dc4552ac107ee486890f149a42ec0fd4207814a17f402980410c1206f4080810d0aa223840ad84552ac239447d241aba17606aa0fdcac715a507d6812823b1ffd014e020805305de2a6a0d5d2bd2165044e2df8c5680a701040298a9681131bcc6d740538112029402994cb0c120edc87b8343084e1f441e484a31f7e161c52594fd05d902ce3e89458811302240528053076e109c1e386091f7e1ccc10d408d964656c42914089814a014c1db8427078e18247df804101a20f2c7288537164607d2029c455016602340528609022600bc20283ab011252040d5805304524fd48f989c5151256a43b741ab8efe14fc4be8d6d06ba142c0ac924081131dfc0d893c7071e21fc18c805304520222089c113231e02ca089c21d014a1094059808d0c1209d413e81fb03f21ec452487990846062c0de85fd14c102ce22a808d014a02cc1d584050efe099a059c21d011a029405983ab02261dfc467411384fa1e64620838e81872b4c98b8b2a81670294046826d084625c422f827d04ea07ec3cc81f90bfa1a6c3d8856900b2273c9b7816f14c1023622a80c301660294292840500823944017808d0452014c3f193f523e627149b7826512fe0df49c289d52322148c56a8611121a42dc0658041155e472454a408d816601f40178e51018602cc06580a50a4a0eac20280410c1209f43cc838b071e0f3c0ae894f06ba0234a7e8b2303562a52059c45502261494059822700ed05e606880a48167182408980a50a4a0eac20280b303f6081c46e81790f1a233a103c78528f105e629280a50756182405981fb02f2044c38386b305161d7415841798bfa24d43c1865281670eac13b879901c20e3c05982ac82271154304852502f202941d58405040e1f94068879910261ec44de80b3022614bc0744207805e18242928179044e08a405283ab080a030c80881fb26de31ec1f789af07b2192c18c820703a105e60528525075609f405284050c121e641c580e1071e0c6405981791455149622a897104da030c052821d084617f413a827d03f607e43cc846126de29820facaaf20fe2a6a061c609014a149406181b1037a0104409852301a2063407e8a0f23ca13fc156800109ae11542f28e5100ee2bec2c086db03ea491a292c3d5079a030c0d881bd1026063450784ff2636135c22a85e50a4a1c743cc9246818706f440980d11276102430081b902ea05bc8ee8d75031a1294751852f24aa3a4415781f9018529d612f8245204d29b612f8251201108f692080bf0479299e14392b700e929763e593310bc6297252fcf011e65297614b89d494071acc3458706939319b41a949c5a342) (ReplayFast.packedGroup 6 0x7ec994802483f70044012804109ca128c5a98b610bd616fc3048611121e2294473845505fe2d545a585db16b215cc21881fb03a5128e5b084a316bd148e17f8b4a89472d4c1f0852280830344020801100362d2c1808a94808300445b0802509461b0c0088b4b002217ac0a580408d8713945b085eb0b7e071c59695b10b362d645a7857f0c21128e00884e516be1b1c5af8b610bd6313c020c1c716590046020860903aa034400840a186022ab2020c01101a213940128041132e02821b0c6c3166102862df85ed0c22243c85d84a305fe02345c640418082004204ac66f06c1010697680248023182402081d5008217b42df802500222f4c2728de12a72243c48c80cb10ce42ec41b808d05fe2ff45c7867d050e2f145168bb5012a2d1c05c90d5060a2de204ad56f060a024486a8b788023139404a890d12c236b43af90b72392032ca388913115a041402085ed004a0adc00886e111ea24ec36582ff136e2edc0af8c7308aa2f2c5e380a1140d24ee4b0931518e611545c38b83086215cc87e48f5aa0a23d417f893585f62daa47acb8111b30c145b146e1923220dc4878867121a1b845c08b3107be435c59387e5872a543c5bf46e19bb61b0e17f8b388023025448689611b5a1d7c98a86ed216e47240658041004a44e489082db078a0044361828712c24c54376845f2562275492d89ad0c951b0e27e8e268023025448690b72392032c0128961262a1bb416d9139050e36b43af9471008615043048819002202e4444888b0dc21914639845525621f9486a82631a150106361801b09ca0104446caaf0edf0c045c7404188061b0c00d85ed0b7e1824308883f1aae286448686ed0ebe032c3b78813008207423b7d0b728e20574373862b210a2d9c3d880e88d8717b43b78de1121e219c36185ed0ede37844878867004a166c6388bb5038e56c45a3949517e11dbe2728095121a25840128407149a0f3485b888d121e42ec46c876f29be4ac246cc407149a0a1c2f681c70cf7236433d40958bda3782008c90d216e51c448790bb10ce1a0c2df8011167226dc5e88bb702be0252008c919106e243c85d890d00222f0c5a288f387be2c9a46cc5bf0c22134448795491689233e1d888a2916b385c0e8412d924a1d2439f81b5025a27e244dc0d103a901060208e10912b10348ea46e18172437444586e081ff30ec07f8a1d13aa08bc16d488b850e02e41324889850e419a0fdc0b921ba0a7c35f813903f521fe28a947c90f7053c07280eb004521661d7822100e652fa050c0a1000d20a6206818b050e19f402880e501d627f240ec40d03160a1c05c8df112fe09949f947f59afa29f483347a9819619f23c6c3a924051e160f58f988f0703cc33e476f875a3e0a1abc3ed0b7e0d5a3aec3a5067d1cce27288d88e3b2a0c011471b8b7e22e445a93068d9b0ecc61d874d187a1dec34787ba8d872e3c6ed81c7168d0eae1d58b2481b313c46788902804b03645cc86c3004a03640688be88d871b0c2de80d9004a29dcad88be08d87036483f834388aa0d0a1d5d5b118590bb60e38b3c81b3139406c86c30e360bb404d83ab174112e637684b9092a3a8a1d5c5bf07550bb638d86c305da036401286cd16011c6e36182ed00362dea37bc1bd16bd1b0e01280d905da1b0c17386c300362e342df88390dee06f45a546f799e62cc2361c6c3155a1b3663584d10bda2a540de8a928d87006c54c42ed88aa009417686c3004a03641768ba1038e16fc2f68611121e42ec65c8b328d8707045a642ed804a034406c85bf05da1b0c83f86f68d8716fc2f68611121e42ec83f823b18e62d1c65c8bfc85db009406c8593121e1b3417681c7217603440e086c28d9b009406880d90e360ecc0e38593121e0bb4366471b8bda0bb463846f783822d8236dcb5f26062d2a368d3bb00451b365fe8b4721764c0c0d58b8e8d030fb434046c3980a32e462f468187ce300233dcb3119722e32315c6c70d962e32214c73f0c95036622a862b0b7e0094ad880d90476315c247423b97be15cc5f840d989ca009440984550c5608ec00d80d91d321a042df80c908523d5483f867a8d031f2c2f193311c22249439f89a70aa910a606486811ea908ee01284550c56204c2c995b1038e08ec487886717e22d1c6ed9495171e2ed461d845f187908ee2df907f038e204c2c9890f10ce56c45cb8b9b047610c421490568d37027c0034597812e4d0c435859711661b2c25c46818d02026404d8c128d032b9455b467b91162b0c0518af48c9f10045a6462b81a20092125c49d0495186e2c6867a8c1b0fec47a44658bd211922ddc42504b9014e92a80528ab31c5453845578ab2155a2d6c805142d16a60c688288b47180c31545878ada1ea22b4c40523a9159e3e787f48aa30f6c62c453f87ea30e2196c01b065914de1438d408a5f472c44d4515881a2252286c40d0b75141e1f68680896b201430d448187be23ca232c5bd0a2910d61fa887a85c32844170443387922222086c5c30c190096012832b02190d0e2758bd486570bcc5cc402589ca0092114c3f307ee2c0a103c5c107c200d20a4c5ed12ca21cc4878dad262a51c48e4860f0ebe1bb40ae80cb12f1043601284e51791023636394fe804b0524012810d040e02342f68b99174616fc3089573122622b43868c7308aa2e6c5cb848f19fd))) (q (ReplayFast.packedGroup 6 0x2cba2bec5cb159e066404f857c8fdb1fb40e180ef032a2e2a3f6c1c3173d15f685b81050afa543c5a587ed169115f65a689a50aa351c412b91c8847f05742be4021804208fc5f28bc903860a6e1848aa4847f008411f8bfb17a60c240e18aae847f08fc4e2808d0d8e0fdc18482ff15262a7c54c82f3060a2b3c4848a9b152e024487c8b08847f008411f81c317f108fe010823f03862d0a11fc23f03862f0211fc29b1972257c41b823f0d8e2b3c0488c6b21ae0bcc0e18b8b277a43e45cf423f847e0a6e0e18bce847f28b40e18bb080430a6c2a88021047e279e5e98309155d08fe11f89c597a226f61848aac847f08fc54f8cf3166d08fe4d6808d954233cc59c40218aa204140108551047e02344d3cbf502bf26f45fe408d8b96269c5e28b37176e1b1c0af808c934f25245fb8b471fee21c465c423f8aa208fc4d38bf5137b4fb45e149a78b9625245df89b1166e2edc363808d159e254c6e7809f216e51c48e48161000d25269f689ad179915465a98b61165a2d7c36383f718d62b3c4848b4b05e60c1404891ff169a43e45a440218aa200845e28b37176e2f0c3638cb902bf31ac5678dcf16fe0c140488b9321f22da2010c15f17fa2f445a2802105e602440518ba1171a0a1c86a869b860a2dda0afc15f17a62d1c17f86c7171e2b3c179830501222e8c87c8b7882bf04142f986c7135a26dc59c8cb907da2b3c4a994c3013e42dca3891c902be001a2a8c23f137a20642c28551166e2f0c5d28cb929d2254c4a48bbc8aa317f42f981050aa22f445a28bb307be0e5c51682f3274a22ec5d086ed1bd203cc06f45518be6269ca3891c90d8e26b40af8ba7136e2ce42a88acf29861a6a4dec9bd166e2f0c5e08ba529d20da45de49bd937a2f445a28bf9176617341cb83690d0a05145f749bd937a0da44d68bcb174e53a459c49bd979e26b62e583e1270e02324d3c8732176269ca758ba6934f172c43990bb011914fe5fc8e7b179d08fe5e98b4717fa14fc539823e85372f945f38bc917d22cf45dd8b570b9e0a6c1f683f727da2e14179938717c62e64a7f93b90d7e1cac4d38bab21ba32240488b6f073650124d3d4e9072e279c5f0499789e22bf24c6c5c129fd22dea3787590d6e0d3c15391348ec717ac432886710de2584487895f262a528430843118f92100411888b70ec21d8c1884979851a008a3eac3a90fa9102620485a292e3032c40e495b881635fa4a7ca470349252e0e382a890b3063420783a906264b9c1a79397272a29f45048858927721dc4b49450924b1d4ca57492192420a7a48dd537231923d620b81311215229e2e281d0914b03cc110932c913f09447ff44b58f9a20143a68d3b28821b5425a4891850e3f6c4c640ff8626103c0c6805105124e5c07f43118622224242cd3e112951fb614382128f1b401c1d486b7226a4a8239fc91b036203f407b8a0f13f64b422e4c74d0b911c16486890f12c242ec6cd8ae926062c42370d09d15ed19ee822897d00ae47eca19437b82020dec6c64067a3da41ac033822d13a9176e2c68388894708843f69504868708ac036827481ff0ea49ca8a09143e489a06ac0ed004b01bc09040118022128c5e4867b0022128c5e486c3004a4bb400884a3179219ec0088be901fe170c2de80d481ff00442ed84a317920094079834307ba0f7c1ed8b85167a2eac05c888b0d26178c07f95b28687009400884a317921b845dd834316ae07ec36143438022128c5e485eb164e0d0c30846e1802200942518bc901e6176c33e86c385fe2e122edc0110bb62eec2518bc917ce0f8453b85eb0d862b9c7d446c380220d0a14dc89f07c24e1c1b1829b22e9176e00884a31792176c33dc01b154a0bf45c245db8022128c5e480250efe0c1465b8b6e8b432f5442c8b6e8b2f13ac2c941718efe10340c583a90a1a0c4c61d878d18ee49e4325817111ee50bc25cc023069e0a3453e44a3802203445f485eb094612e400d8aa5170a13c44e18be7102656c40de8e1126622f845ab87490e7e24944d385bd08061b9450c86b32a1112e60e384a3802203445f485eb167a128c00d8aa514f22e12251c0110686004401281c116ae0eac59e80d117d217ac2038d6b0c222e14486865d07d246545f394e317750fc640992fe86b316f46ab420b970a2a949a18b3c83f7104c077941302ea05bc4fa879680231394008802503f6004410581a706b20fc425c819309460bf487f44a38022009425c81bd06b2082ca8083f1013604042df82fd18222edc251890e89730d64008820b07e2026c2df84b90b2e2d1a25cc359004a0044105950107e2026c08085bf0bd630449a1890f166e128e45286cb09723ea21f8caaf0bd6052c54981bd05fe2a821acc011004a5404080820b003616fc54c8b7f171e3ea42f58c110dda243c75188a5217612542d08359037a0c245c0435980362a642df860903ae2cc433d95b50132467a105c4e50022009420980ef282605d40b7815d037607046ba85bf04164ca42df84a305fe2cc45bf8b8f030e0f7c1f88fa90f9217ac65786ed0c220b744878919050220dc412835921ad128e5e98b39170217ac0a5420ba5da448410586ed17a63ea45db420b850e44844fa943f05ae1bb486a820b2ae62ed44538bc483f71c14080943c808301cc0904011802201045a981fb00362a5417e8b4a83f7) (q (ReplayFast.packedGroup 6 0x2e6c1798bca85672f1c1798b96855717542bc93330ac2442c2b1866d08a6115c14385792666158c395910b0cea047408f867d055a0acc8c284ad08620aac5e58bad072e2ef233ad3330af2158c39586750fda1a3c4ee47ed978e0c145b646758d4a08944ee827d075e0ace5dc8bc717ae2cec4558ba8814302845b2830517290aae81a8105052a0acc08d811f055640ec7b88f0f1fc6138401e9550895b415c387871720d21a2c83142b3a06a3d24256903a84cf099c5ca83091535099e179825785ea2a82050c2f304cd008601080a117ca2fe412b8b8b18d62d0c0e383011555095e15980a117f22f9401082570fda2aac1868bb129d6254c33a8bfb037a108c5ae93eb173e230e1438a4c8fdb095c0e3802084af00840508bf917ca2d0c6798aab0cea2fec6018cf304ad19d6159880d004112be6bf82ba856702843f78aab17ca2fe401082b3171631ac0e38b42856702843f78aab0042071c05087ef155600840e08b5d17f22f945a182b317f6095ea468256856702845fc8b4317ca32e44ae88351a7204e43638acf0122008465d8b9f05760acc1778b748143008405084af0cea2e1436481cd154a28fc3f646758042028425786e7039a072c36380c901462b3c6b38a928aa3267c08282b7038615445a540a38146026c04c8b3081472a4c0518a98895f02840e684af0cea21f60e28b568ceb2a9433a880f17d24fac5cc948d0fdb072c59e467583962a9459e867517d252349f58b988ceb2a9465d82f5173118b60e28b60895f02840e6862d095e02840e681cb0ce91f6e17a8aae8ceb19d43ed8b3327d62a4a3edccf304ad19d633a869b96661a4e17a8a928ceb33cc65c8aaf12a642dc2b280d1153e3fdc554466b85de2a5a257c0a1039a12bc316c41b038a23546798a94895f0a1c20380a1095e5234526895329d618b40e58c0f166918b60508407050e12bc526895329d652340e688a303962a4c59a83b1060e21f2257c1cd014212bc4078aaf19e6072c5a344af839632ec5578cf3168d095e2f986c707da32e456794c312a6257404f89a5216e20d4a3891c904ae34e2050c4af171a073405044af8cd612bc5fe81cd0c5a2f9c55693eb1742101c1438a4d10ca072c2128b45067e24cc5d9466b839a2ab45f3866b0c561b9c27490848cd70734556865517ce073455684af17fa07140e58b5f168a173404c82871146101c526886513762ecc1d8830716ed12be0e68aad095e195617a8ba08c5b07145af4237872a1ef2046c66b06a50086010808d17a208dc29fc2ff171908de5e8823706c30bcc5d042b383f243549d88a43079a272211bcbd125da26f2046c021056602345f2853f12be20dc1798b9f22320bcc5cf86c707c22f04a488a2d06120bfc9de8bb115562e2c0fc828711120ab449c8b42811b0acc0108361046e159404645cb824a121a046c9f90d860f840e48b3d0b9e02343ec86bf0656072459e8bbb082a17e4405932b0d7a2f8c3af8ff70c1a230c439839521662eaa11bc0210aca08da1cdc2ff05e62dea11bc02105660d842e583e11fa225744af8835106e0bcc046823703862d3211bc1c316a2524417f839b23fe2d2c5a481f90392453c47d8b2c811b257c41b82f312ba20d41f082ff060a1f6c1ca823717262dec0468b65145a2ccc32a8b91033202440fc81390ce908de4a990b7046e2dfc7fb880b26562e2211bc1c907c2257c41b87db12ba20d44a990b70d26066409c8415072a17e4405932b046e1af437d891726f21a6ca7483970c5a2ef234dcba51fee2eba349cb371fee202c9958b4086c30a6c1f08fd112ba20d417983610d361a4c5a68a9b275206fc599469b87c23f444ae88350d362a5454c8ddb037e2a4a34dc3e11fa2257441a93a905fa2cc40df8b4a8d270d84184926f15290da61848a9886c30f847e882f306122a6c1b08565153d0d864a990b71fee2aa4405932a856700845e78bc906c22ce46798aa113fa15945e486c71972254c6358b81216e2b3c0488bb71fee2f345e4880b08aa0b7c1b48bc7078e2f2c27082b3194d0d860e48360896f0c0455043619542260c17a8b9481d31ddc5474021804203a45fd8bd30612072455740e9804203a45fc81c9138903a6010819306c21a6c5e787ed11aa2a844d68bc9176e252455093eb172a13a4363869301d2236c4a994eb174e31cc5e58455178e10c425b80912b72118452340e9a16e2584a3891c91b5a4c540ae80cb0ebe1bb42c280e88fdb064c46a8aa10fda26b61808b808fdb2a849f58b9528ee0c1c5b5469b86c2008414d89f506122a7c55589ad037e2a521b0c02106c207245e7436180420d840e48be486c306ec1fb82ff07c23f444a982f3060a257c41b841f072a0d840e48b5d135a2f021b0c08d0fda543c0e48b5c811b07245cf4021804202345e98be9168e2ff46358cf3171e2abc1798ba3050e0c141098b78811b00840468bd117f20c2455682ff171a0d840e18b5e86c30bcc5d094770d3502361b089f5011a2f224fac30905fe2a64179830515362a5ca3b853702022a521b0c361179e2f2459c8cb918d6254c5c089f513fb070c5a949f592c244e498b8b9486c30d845f282ff170a27d44fcc1c316ad27d61798b9928ee15f61828b6e86c30f841fb86c71fa20bfc4a9895d12be0bcc1828835106e107c1ca87ed0afa2cb41b08b3328ee) (ReplayFast.packedGroup 6 0x1dc41dc878b02ee2a341d380a693ef2104296428985123812071c0e302424f8c0dc49f58ea613ec0a88a7f22f908562ec821493cb441413c48338b1a20ca4f0c5a90a7923c63b28d9b11e235224eec7651aad27562f4863293931dcca5349c59652366c58749bd8836099a4a4c417096925163a981531b6124f63a994429277177c97f44c997822fec3b28bf2853306241fd87c71fee21cc4338825053230fa101c00504061322498d5250ace2a22151c49d0bb2459c151911c841b0c3c1068ff702ca515247dc58d0886466424f84cd28be1692474c6bf26e9236e95e9524900b178426546d58daa19e640286790af12016235847708f23c5236acf131e3505f602c817c80df01bc01145ad848e3e5a292c3b51b621494957455d8aba33841778c9c86ff08940798a1d05b50a2e40287cb082e181c69e85ad0daa0a2c1bf811b056106760ce802111ab02f46af4823905e208a459c0e50ead22ae078917890d703cc2fe886a86870ebc1a147dd882606343028d8d093a1f743cd4775882e03c48bc877502e605b452d431f863e192a0cec19d171521fe2038d8e833b0674a90840729be0bec5ba487d899637b2435c49d1fd216e427e8a1c908303c4302884090d303c430291c71083014c93847fd9b1a05cc0b68a5b27ae0c2a3efc40f01e218148bc849d09be05cc0b68a5b00a6471a3b5c3a90ed51b3624e86cc8fbb157c2dc479b8c0a063424e80f122f227942dc47758b5244723b5c74d0626282443f46cd95063fa402984610d991d1e2ef91c71b0a28a2394c5ff0bbe1f2c24e9271150604642308a5b099e3614329876b09fa21043cd47018c061bee07994688dcb20149db87fb0c7f18fc38087fc8d9b296c8e346cb8ac6442c3368646899717f405d818b093a115426546bd8db230ba334c5e3260a082232cc3cd0c9f0c5c9f94015a2ae0052321c7dd284917360c485cc8c1b04a428945cd87be0fdc3e490d7117a2b7c2f983df0b9a0fdc86b9405086a1a1445d809f024a42dc00381ae8b3b20142ce41df900a077a06bc805161a035c37c86688b3b10543ba859d263a1af437d85ac8b470a1c20a867d023603ac79d90dd04ca25fc4ea8a1b045a2ffa2ccc8711fed157618282f318f910a614492fa83bf510458685a313ee0f140ef9189085215720efc59f0daa27543ef85ad0e5107760ee81df10bd14de201864e8a2f2cb40b28b3689d30fb41f58b3089c30f9c1f68b3489671bcc7d3426d85e609b2257c91d09bd0cf65c9876517390cce59b876516810cc65e1876517e90c7e2068221075e2824a3c42f7965e0e7459a42ab87da196214bc1f921aa251449e918a84270bdc54b41e985ca2df2033cb8d05ca2e82010c02100ce07a44098213173e101c257421390261fbc55581c110262d7415d82e917165384366895b17822fcc5fd81fb9fee1bcc49d41e980ce2f3c0f48309155507a60338021042607a40c68bcf01e20c141798b75173e14dc20982871b1a07ec028c13100a107a65e781d30bc6220c09c80b9060a0bcc5ba8b9f050e20a444490d5178207a45d883db072e28b41878333117903562f18883029a180c05c818b02320a5c3fc86ff0e8e275491680d523b90a5e26f84a508b2291a109c067033b2f3c17f8b8a81af4ccc70886030662035a033c021033a072c10980670fce07342b095b1052e2e645f48b3d154a2eac5f0949510ca42dc912887c852f56c40e58561039a084c033843f0e564c3c35f88150baa0a5c2748d1505ea2ccc5cb8b9117360264218906512650a5e5498a9d11c22a9c2e68d1528ba190c551886b10d210c445988e90966166428b422785ea2d32033c43f261e19b440a85d50f96073420382871146089c028829703960cf44ea8a1d20d6019c112831f1a0210f2109c21305562e141748b988557084c3f38815261e10fc33686e50d66072c0e680c905562e8c25bc2e9171d0aae0518f5f0de6183454d4213839a084c55283011709084e40a81cb039a032405182130c1a2a62109c7cb0baa2054987843f0cda1b9435a81cd0d7e17dc203864506020bec02e8427152e49e42dc81352a2906760108213033a0aac1cdc26d17290aae1cd819d85562e0425b82ab17922e0436585d50ac220445d381c9167217dc68a8bc70c3e13840ce858b17950aae36182ab053518362748f548afb0e5c59b42ab838615f4408856105fe2cc45a58b7d05562e3c2b2932b16fe2e241cb860c855715845be81c31696204415590d7145a0e545bf950f10ca52549998b868afb072414d45518b9a55ba155c3df117622f485b88670b9a376c498819b005a154214dc2ff06d1084e109802110220aac1958bc88427084c455829b1791084e0108811042622ac2be8bc8842700842ea81c3050e27a44558be916ae17dc109861f17764fb42c28be29157008440882aa8fdb1354518467585e22aba2bcd04f20da11cc78e42ab804217541558d150392099c0e486430baa15e42b185f70e06187c84387ab0e1a41f232bc30916d5190e27084e91545112e143840d0cad0ace1848aa2855700842ea82ab0cea158c88593330cda00842ea844b00421754321858f056519d60e785d529e6442c2b1866d08260a1c4f042ab8baa4ccc88585630cda0aac225cd1508950aae15585d51a2a4ccc15944ad96722f2c0a28ba685670acc27090570862)))) (q (q (ReplayFast.packedGroup 6 0x17b49b690b7121a43a2394c0990142002c39480d100220fc45af81c707662d8484e89652176240c5a581ab16591ca617a8a948d9b0fb42f69359267a183c881821086830fb41a0460d812244322e5c085004515d62e0883c8aaf16f404444b38d920fac259455189e220e22a6c5c307fe17b499e93590c1e010c069890f217615321ebc06b07ae15d22a6c8c90859027e2fe87cb0bbe1ca436640998016028404c916f013e132e1798bcc813f004404f8dec873f0bcc5a9409f8bc229a4265401587be170c1fa85ed1bc21394486890f123254e485b8867106e0c1430a8ff70aa2107c0218161073e01fc04f80148a6f13944cb406180c2153222ec70f0e2a3e9a108c0430b960662050c0a11721029e2f087cb10f90286050800b169a029c0088b99173a17b41d98de1121a42dc7fb8b93080a0c4c7c186731745029e1f88ba10b822d341d98673174614dc10881c716660fb43b18d3908ba18342ab80a68c1b04e42e08149127a42ec6848b9a88bb071c1f88ba10b822e8c2f6860f0e36356c306833c84232e842e085ed15360844278801b2b96184419e845d121919ce205879a8c1b243c48683b3080a0c4c3ea8f83183d117620290f48143002c30481d300162d34050845d174618340088b9d014e4fb46eb8b928c1b002c05086090f2e029c247c455091d11760508b4d0bda2e541fa860928762e841f785c107c2264c3b681af1732032c3cb9241014e123c0a6845d139d02865a685ed03122e544d280a128762e8c3e4867300222e645ce85bf1bc24fb48938edd267e36ac4878b930086058437886ef0a8e1d8447385c91bae0dcc09c8b9b09321832339cb4d01422e5442183ee814317b45ca83f517420fbc2e083e11102081c184876d121e0e5454d8b99014242ec05d81f90ce643523efc06f02411e5e6f781d48e373b749c7935884232a6c5bd89c31741049e0c5806a822317042de8cea81ff101418990450422493204cca210017002c093809903822e5204cc12717221e5c09387df13ca004454d8ba3173213c404c8ba119e6445204ccb9d0bd22a6c70b90472b622ccc35f80a701321c6c4a4896901fe04424f2c3f117422a6c5d185c10bd613c40de8b331d9218445bd890d121e0cb44b087d50221274e60f8c1313a630721f8c5df07e11f7e3ef8796937b440c9a3494995362ccc9a28b7a8f2f049c0058b94824f1e5c0e0812700162e9a3cbc12705ea2a7212bc90f0b0d049e093800b0f2e095a455d39d28651e5e0e081bb1672105c455815d137a25245e883ed0f2e2f342f4876d17920ee45e589e52ba11e5e20b8797002127de3a88652937b070413643b98f9a063428583b891d730ac60a8c271852240c8808586913317042788c4f0c221afc4878d51273d22363b68b8490d330fc8ba809111d5095e09387df04ad21667648b8681b3036459847df882e1e6e1d9880d084d1c261748a9884af002c12b469395b631944e18c9e824f002c0938693038206ec59c4693824e002c12b81bd0d251b3e2b68b3e8b6b16f484b42939582240c55a42118b6a0a4a093c1270016084425a874d038217ac84e8969117227dc6f08bc88423049c0058211002212d40e08bd117922f343678bcb0bd6147c2c38d9b121e1f545db46cf8ea617ac63583571702258442c861b9b362eda108c127001612d420081c117a2170c2f5959f0dda1fcc4b290bb0c0a1a540c688c9170224c4108451d92062e0225ac1c117a50846304959f0dda4b5448a9132824f049c3ed85c3212e41fc2728aa4824f002c25a87db0b86100409387df0802170c319879b0d9d049e09384010b861c243ac88d7042226fc36785710c362e0a093c4010b86147409387df8bbe1b3c30483f12265049e2e18633046e049c3cdc56d212e2a9a28ec7090c0a063428e47098802170c36786f58ad60c44ab38c43155912d60c6806b003612d444685df06224bfc4098aa0896b006c25a8b8f096a2ff47648aae896b006c2e185eb096a0ba437a851f21391bd684b8aee8d9f1bcc96a44b5955a0c462e1909684f315b45f842318ad615c46218bde824f10043e4828307d2170c0c38d7725aa08c4138890d121e246437a87650d9e217c4338adf0622049c0cc42378c6617a4aad93451559002e00582f31721002e17989bd001608dc0dd8b32846f00441ef8b99173a17a411b8ba3082e052c3b68b7b096a2e8211bcb9d0bd20f7c2e183f709ca052c3b68d5716f62e8407f833c8223366c5c9400b937a06ec1798b3305e626f400581110772105c455815d014e2e6c5ce8279220a35da088c111014e08dc20780f10c0a22ac938869500b205b43838a5b0d764bec50f423781e2181493886ed19be170c4fe41118ea617642e1841b031a18240788605093a21042b388690fbe49c4a0695b30d2a1e3c0488cdf02222064a028519046d155e2b58ba1173a310c2b88b96814f2e6c2b68b9c80170bcc4de800b014e226420b87cd0c0206ec0c680f124e211543cd850b1156046422f84610aae34f43c3848f02f230ec52d8653233a4ebc3cb859506aa1ecc38482ff18c1002e0dd8a05083618240054a058c020634078927108aa1bb466f85c3005e142c24789fda5aa2e8a4fccddb17111e6e20b88ab08aa0d6a3cbc0bd01e21e5a3bac2ff16610ee620b87cd0bb21dd43cd417789d62f72053c4171aea) (q (ReplayFast.packedGroup 6 0x24bc2c88673037a178440c874d2b66210c36c8a1b28ce19641ee864f076a554c3c08ddf2472067c3768a4914863b9a524caaf154e2a7c55185bd09d63ea2327c3210132196403d864f040a0e541a9819f007d0f762b6857117ad00fe7738aa1155e2a645538a9f07ba00fa521d3e31b1924be49383210132182433981bd0bc220643a695b310861b644978a1b81ea03ecaa98a53076a0812497c609037a20642f095b30db2210c3a68541064202642099467125d19ce49385e90642026430481d70b360ecc1f889791426243c33981010a82104c0988d8c8ce719cc5498da5155919ce3398867268e36945c649798a8215b4aad8b3f10b22a9a149c5e914260a4c487492f925e0ed41028a53003250b46c6492f8e9a554c327822300e252fa327c2050c864a843274927864202640808a1b124e1e641908099137e07ec30481d70826504c0ba816f12f224bc03b9010925f0c8404c841303fa24bc4ac4927864202640808609064202644df81fb03ae0ecc61d832d0826504c0ba816f124e25e452487bf0d4a1aac5214a4987e20ecc3d2821f11fe08949d58178924f26fc19080990826504c0b781750c1207ec0eb83b30f6225e4493822500ee26fc1908099082618240fd81d7076630ec7b38a438c9624be49793aa943711544df43a7a27606d20b9c173074d227e44f8f2a92f325e4a1f4a059e82060402b8f0c8e0b2a943828aae93032cbc5b78ddb16c523d67998f370e223c92083c3e90b860662022cf7f020e01121d3c3a7296d1b0e3618bc885431b9c7ac9099054223d20b9cd4102e605b44bc48f58c562e12202c7cb08090a4e14988f50ce703645a24293a176219cad78673052523d64878867121a25842e18097187e32fc6cd8cd4916f22dc62648b589ca13c455247dd87424b3499647d5879a0c4c47a473b95b2366c57146a7844a1a9c13e46f5867e104c0de8687a8f604c61e681308ce730fcacc8af28a97286c8e7448781f603d4209818d04fa0b2c928434781de104c0c6828721b602f4916843a843f24bca2f40459efe3d6484f9025068e01fc0228687243e087a202c5df07571ff43ee424b851a38120fdc4130a962834a338860818718ec31b878e8133002c0508099018619cc1d985e90a821bd408283ab03f6101418981c7142e28142828981116a04e431783ff0efa1dcc243860f0ae21cec2f4860f0ae2378451f80130faa0ba459e8b3b04962cc251fcbe904622d1a39dca1717fa2d1439d8bdd002644344338eae940b285c2a08a05147e290c00980890faa1b3a521c9db168e09e42a64a3f97fa556c0444a058bd22d7c5b08b2d16b2147c9e647338bd22fa413c8733171d1cee5fe811317cd07ee2f481c7142e1cec45a815f140a07ec2b5857107da28ac621876d129128ae5ef8a29a7da2ee245aca1716be2d84596811320fe02245ab84eb0ad6310c5aa43ab87e2385c40995b10756538439dca070b0e15b44868a0512c24f345b046f58ce60ecc2f48609116a28fc37a8405062628a4432890d0b0e28ac4c08dd70272285c30889fd1a72154454946f5947e17a42a0873b02be42dc2e0890d140a161c6f08571140e252452181fb0dea08c2521cfe51f260ba45c14a3f952a2d7c32f8b60890f243448790b71f06219c0d6911113b62d1c5fe816302c2121a515caa727d62fc2514d0b71f064d7c5574a178b82170c5a24a138c1e164c2e089fc940f20e45ac4a0587fe17a4307933d121a05944b093cd178927f62788aac914f1824453473b9fee1cec54f46cb81da039c01145138f9a180c96740d5976e4fb45e940c38132028400580c301aa0bcc2f485410c122d4c4db8bd10c52144c59c854d07da15ac2b891330eda2f1c6218bc88a272d4c5e885c107fe1504304891b22664cf4044815d02ca2f4c4bb8bb681ab030c04c80a10016182406a81d288632d4c7fb8bb681ab182448d839f05e60ffc2f185410c1244cc5e585bd0b0e13d499e9359188a0224487873502ca032c5508bd311ce2f245db88830d9604e406a851308622f1a4f2c2ff170d19763048b8117a2197427884e50b82240c5508bc912ba37bc45c91330c1d07ee5a381fb166d265e5c382ff179525265dd93ed17d121f62de856d0ae920e65de93ed17e11b866f08be08aeb4cf40b281ab976e0bfc5bf40c384da028204cc0a1001602640618839065a2d6c2f6887d03562fd427286c7189e1b820d5c87d065a2d6c2f68be3129602f42ba867316820ecc4a48bf7213a41fc4b284eb03563474886955a9293183c044890f035634c243ec87d022619cc5fb487d865a23545f148398142030c394c2e917111b860e38b40847742ec0a440c38e52030c04c80a10022071c2f680d107ae20e42e086e108aa08ec83f931709d62f5c28f8b3a8dc320e42e0801101a20f5c0e381050dc2032c7f486ed1b5e2d1c4ed854c9073004406883d710720fc441ecbef0ae611545ee48398022071c37080cb013e3fa461a86ed1b5e2ff2370c3ff0bda06bc9ac88770b8616f44b49317186d03fe3b1819881870264050800b107a18246b680d1002201ac061821b0aa217042de93eb1a55030e3048d6d002220f403580c310722a12061c0d10c12074441e80110bc235b400d83ff0bda3114307933d121a057422a8961005e030c07f8a99155e0a0c1f583630dc120f61f880109073) (ReplayFast.packedGroup 6 0x4420986090e561d3407a88190d0e0e543d780c7008a0a82062cbe909a22ff201fc03f076a00ac00883210132104c0c681011b1a0314143878903f2435490c8131083903163048321013200ac008803f076a04046c68413018a44a416e82d71a82088c90c8131030204ac9d78ddf143a18cc3e785e902de0422062c321013200ac008803f076a04046c688b5079a0a3450f816d06a20d14062416d805600443a689d506420264147802b0e561d443a6874311ee29dc31e8611121a243c4b090bb02da152c31f416d805600443198a770c9e05b4acd81bd046d05be01588b5007e00441908099031a233c0de88130ad226fc105897901460a4a084d52b03ad03161908099007e0ed40b7828f031a104c0158011116a065c95081fd063e0a34062811502122a945548aa7119e06f44068813014615b41494197876a05bc3a8874d0e8618cc32587d100ee09fc3d286ad0f560f7483a416f844a1a9413e416d802225bc2f48a770c22243c85d959b155a0bf45e8403f8642026401f8f411b1900fe1908099020200fa084c287051a031408a8aa101f70bfc54c403f8056004407d83b312de0ea41ca88b5064202643048d8d0fba511c0eb9219050e03140b68109007e0a6c89941098ad61ed42c981091c221c120b6c3b312de0ea41ca87af037200fa07dc32101320404015801106420264304818d1b1a03ec0b687890626287c9eb9473019105b66c687dd0826511c09886f5050e21840eb94250d220d440d095b30aed03ee6c684130ea21d0c50e912305b61d5c10280570da103d63a6821f275623da03bc743074d01062cf92d880570c8404c819f19760c8404c86090826067c0158077008203bc18983a928c22b446c6816d2632296c12587de80ef0c4c209818d128601ce93c88f680830ea4497402b8642026401581fb03760aa402083b50766067c49d816f037201dc03987b7235a07d40f9889e80e7067c49d804107660ed401581bb064202640fd82a902de06e403b8413031a01cca0a80fb01ea0b2c19c416f850e08f2039c041005601cc190809928ce07ec0dd82a9076a0ecc0cf893b037205bc5298077009e03ea03bc5e903c201dc307416f808200ac2f083b51fd64c448ad4077921a25842f4869306121cea039c321013207ec0dd82a90766067c49d84130f5e0d2492081b9043e01ca015c041005601dc19080990c120ecc0eb834701de0ed4209816f235a3634098919d06a500ae03b83210132182402083b303ae0ed40cf92b1005503ee536836e80570d1c077841305ae0f34015811f0b2a03ea015c0ef08260b5c1e68347095200ac07dd47506a500ae07a8feb262208143268ec711ea041438b90630056409a07aca75280501de19080990c1201041d98a4b03ad01ce84987132131011630491332ab606e45a08999090101060cf83210132182402288cf00820a1c1a3921321a90106022819f12760c8404c8609008207ec2f0807300ee1ab435286ab0b2211443de878f062e209c99d835080ef01141908099008201cc3c08a0d28ce554c111819f03f618243e1859100e209f2039c3210132011402081fb0bc2104c0c687510e8601cc35686a5005e192c0da849f0c0a2342039c751033e0c8404c8045119e01040fd81bb055206e4209818d00e603d407d8a47273a09a41ec8487059e01dc245819683731824899856d13c9065e849870d213501ce3a18321013207ec0cf80730f821e3c9d9945280e70c8404c8413033e24ec10f87430ea217840fd86090b2201cc13b827f044a124430940738c120c8404c81fb0b22104c0cf893b0e861d440c68001227606d424586a680830c8404c819f008a233c30481d700821ab435280730b22065c3de878f062e31346c641978d560c84524809880e71aac19080991876290a020c04506420264304819f119e075c077893b186a104c0c6816f056a1f0c3dd856b0b221d7c03980410d4e09f404880b10f1e088c01182e10372251c2f381390c1e243c433819711d636ac5a342e18ad6057417085e91402153a170cbcd1b562fda15ac93b0ea21d0c10f82b5044a18f43c7864b0f82164411187d1008202c492842b584fa09dc08f80732ad505be077841302de504a022c3210132104c0c6855b008a0a1c05f9241245a29f40a682b505c22a22022c55b03760c8404c81fb033e104c45580450d221eec43094468d23030c93a83cd062e4ecc16e4045864202644558413034e1d443a189270f261eac6c682b7288a3d04098828f0c7a51cc35486910212559c02248ab81ea03ec52388aa924f0c8404c8751040a36341908099082606c47a08131277651cc5028109152d156e19080990c12156c1a3833f03ad156e0cf8321013225dc2ad8d8c90c30f344f9455b8ab6467450d416f82ea05bc52d824b10c1156e3e187bb0ab6030c4934977864202644bb8a4b8ea229263a18a43943a567a50dd1ad06a927ceab1927492ef0c8404c8413033e1824497c42703ad249e8ce8dea846f08dc5a2454b8ea21d0c3c8854a833f0c8404c946b064202640cf81c10c12101440c4843823e4b92339d19d040a0d4a0cfc321013218240cf8673283225dc0eb81b113e519ce33981bd12861d3440c46738626063420981d724f223dca3a8dd48c9f2dfc6cd8b8e8c37186c5e9419f86420264a3583210132104c30489270a82))) (q (q (ReplayFast.packedGroup 6 0x49e447b800d069e0a34011822b25f2368401d815d1c5620643af8a0903e2092490781fd195505c61908099001200b4058860902ce0534510808f150102c6063802d00fe02c40b885c11296071c0048321013206e40b981a11f2652c4aa58a2b0ae24cf20dcc3210132101c1d985ed0316002418994b524f223dc6ea800d0c5e0a343af955325f205749078b8f13862aba0d0c5c102e652c40cfca072a9624aa0b9c5ed02ca46bc4e18b7e82e3252c0e383210132101c2f680e3121a284caad85711f262f72071c3b3216e3fdc5e18313296a3e0c5fe40b1805a071c03f80c706420264068942702e2552c0b985c10bda02c40718611121e42ec4818b8708aa15cc5c140b18b821784058935882e717844fe8bef17fa16f42018a190163032c24e85fd08aa02c2071c4f1043502c62309467005e1c7203fc009024600b40e380c700120c8404c8b5f16962a544e194b105d500b6004860903a60c8404c8009032e031c016959300fe004c5fb8b8f17fa2d1c48186c9030a2b3c4ae8bdf012222e447d858717e1004e05884e900262e2459893ed08562dfa009c3210132101c48186c912a642ec13890b712c2004ca388dad0a8a46545df40b18642026400481970766031c5fa8b45171a057c18993210026038c4338107016204e4528407fab262d7c5968b4b16c22d6c27486c9030a09c45aa856b0ada310c5ac402d818e0c8404c8009032e285c0cf85ed02e62e3c5988b8d133e100c1f680ff0ec604e422a819b127a2e0c0168b8709d60d042b9813d1432313c41f95b728e201fc36286b10de21cb4021863482e700240cf85ed02e62ff40c2845517bd05ce50b8173142e17b40d0856b08aa2f742b984eb16162fba0d0c4030e35067e5af8b4b16c217ac0c2845516a9065e203879a81ff17041f680fe82e708ec481416d8b024592063c3210132002443f80c702e650ec0b680112b26065c091416d8e9a55d40c5840d06260ea41a792790ce205b20cbc01101aa06046f0890d12c20bfc3278b88830300444a48be282e70c8404c800910fe45ba0b6c50d07520c4c3a6831f24e9031e3a68009064202643048de707e2177c063852d0da61dac0b6879702e606040cb80d507ea2fdc43e8bf0832f065c5c493ed16fd065e17f80d4830330ec53141738012048a06ac0d5179905be22a8b3a82db0fc4004916e82a31b6c5ab410f80222d6c5f18b89021e2fd2091c52316a504362ba83f507f62eda084c01117c627e45a040e596ae2cb46ed8b4a816310341d28426811f0a3407284a10162023a07ac0eb0cb1038e189867a818f18dc31c86bc80ef26f4086400d86262254000834e8013003419080990012104c0c68287245a1e2403b80ef21b610ec05780c7050e104c16b875301c64abc111939c81c706343c49488818f0ed4a2340778b3606343c482870c12075c4a29446808b00049dd403f8b8616fc59e400d80ee0c8404c8045002203bc01f800c818b0c1417d8b80807f1f544858cbb07424cb447c8a50801b01dc1908099008a00240dd801101de1d4c2098d8d0c0a00341d483b5288e486406380e30242054491495430b1a4d52006c321013236340048045037601dc00881c101de1d4c209818d0c12003401f81730262031440c869f274e2e0c17f8bc6818b1f2c07a403f8ea6104c01f88190f861ef443092cd05ad00fe3e580c4801b0c8404c8d8d00ee01140e08009037600fc2f4801101de1d4c209818d0ad61634017800d02e604c407a8a770c1e24344b0864f05fe186a07ac8b707b10036004858d005e15ac19080991b1a01dc02281c1037600fc2f4801101de1824062881914ee1b9c307890f2176003431584e5210903163a9841311ae51bc321878d026101de1908099008a01dc00440c3a90e243a03bc5d9031a18142b383ab148616c4017858d14ad01160228077002222d437386330bd2030c064820b014618ac7a840c380ee011400886330bd206f414d865c80ef002419080990bb2182403b8f93005e320a03bc18d00d636343a9841303ae0ecc21380c300ee50b2061c31513e901de209818d0626518425c8dd4808b002419080990c1256c46c68605261a075c40d81b30b92248201fc0110063268c5e6402b818a2e3a004c321013200fc0778413031a0024143878921b648b421d80b9288e28743a8852480130c8404c803f01de00ac00884130012420c16b86970376363401883b502e64864063919d275e28743a1835510960482018cd8d08260b5ca238375062651ea006cb8517ce232459e40098642026401f8413031a0f341ea81bb1b1a00241da8c53233a4ebc8c5835100ee1d0c1bf4009807e07043028321013236340dd828d07aa0f34077802b0022063430487dd008a51ec1d48673018e4674326863b0c6e030caa18375250646b49888b130012179440c87b90aa6221a004c321013236340dd80110752467407781c1020a069c15b86090fa634ec3da812127c648a40918469006203d4004800d1f2e0c14899400d8e2a3dea004c00910a2477c39b8719001a1c447ad8e7520c103d607a8f7d1eda16b47c040f58012214442b80f51f2e231c95f905f048e406207acf57212a39d482d40319eea0024428910923be03d439c87370a1e414438c803120a903d67a990811cea414a022c321013200fc0778d8d0fba07040dd828d0056) (ReplayFast.packedGroup 6 0x139417f85e916fa1db486d8bb30dda0144ab9890b176904c6077841300220dfc5e48335167217a442d8de102962f444868b810cfa0b3c4b081311216186a1bfc01106fe268c1bf841d0d861dd42f48de10296243c48c8867106e28b45bf8305114a260220ec37f0eea03bc36184198bd23784486890f12c2219c6ed8b8f0c9e128c46c437fa4de0dfa1fdc85b17e90dfe86d86ed007e00441bf82eb08322fda1bfc3fb21b61bb401f85e9083a0dfc27295730853216c5fe441d882603bc0c6801100a236321fdd0db0dda03bc209818d007e004459e8b410bd2216c2728b452ae601444858b4685170d1c145839b051600441a983f1051617a413683239732052c5bd428b80120c8c1fd8bc9066a17a442d828b17a10fee00883fb081f0bcc5ce43fb8bd20fa4004828a87e30bcc59943e985e60f3e5cc885b17410c8e1b783c306460f365e4811317290f0e0088b9d02260baa191c36f074e00fc191436f86922e8a191c5e9015e03c419184e506550c8e1ed818700221844486890f1232219c41b819912820c8c0ec836f081e32121d3cb3d1666044c5a3437f97d216ac5f3436f973a2e545d181e117250d4e3948b9c837306e45e5434985e62f4a028c2870cfa01421a3c09900162d3a1a0c603017a1764a9281731b0a1b5c365891724e21bfc3298931079e1ffa192c3df030e0c940ec886512a621d4857432586460c949ae428587ca243c889891883b310043e481d883db46a418e40db8f92010c0c4854702c21d84427849901b6214414288c11042209421b81ed064a198a12ac3e10b8217b412a85391a89004e2b68012866b00445e6431f8c0a27aa055c60501550c5e45a802085d700445f142e18ad619e20b9c5d902e508961fa822485bb55ec01042db831e112a167c18d1365035e51a80d6856b29dc010409986420262144c0b7051102be057842883b70fe40ed42b1881a1f82150c2d5133502b62e1856e815706345484003815a000c055429389ce4d049d0427f920609fc092421f901a25b20a1c867043d04f62f6851f06820fb42de80ff1d1e1d8c8e49471027a050c0038c3e851f0f942de814501850a36377882284ff08444a940c38bda030c30741b9828a06e213bc40326b215144a8422f87c607ac11740358bd600d211dc23b1c6d09a62b88913115a2434476952d265e11fa12ac5c108b909266d18586848f02d48864237816a27fa01ac3f7006908be1cc8334844b100c1ff8ce283e7139c0f9420592ca21cc48782050c1d077618783c31fed04962f685c30c1e022404e410780a6037a04ec90d216e51c448788670b860fa40839599013a049485b818901d71f2420181dd01d5087e3069598842f0244aca8964842342dc4b08205949e51c2012c3970049080e0f5820283f702444dd41f5861e0e5c8f441f398fe18420f8c70f0b5507866cd90b1145906e62b68216835f243448789612176193c6cd890317850686365927082e7063c27d851282e30594478416792a6257485b8835035a42dc3e38189035e0774108410f943a284416e410d8d521efa075d471000e472206ac519097900960b28434803f007c52f8f0e803f007ca428fe2803f09547809008802b0c2456b40138b7a161c27a915c8013004c1908099029a002430480150eba074c206828703161fd200ac013064202640a692ed003e059c0098321013205341438009004a004400a959301724354087818101aa269c016c3e10ed90096304801f02ce20640098321013205341438009017a023c86a82b104ca1b5c0168fe50bc24904012823d2a26291c2d380eb0b2230ec4ac810d151100b630481670059043e5a983051691007e009832101320534143801f02ce0024304859d002a02e448d90d52af605c4503856d0b0e243485b8431021e4cfc7fb80cb178a3b74376946282e300445e6830516e50056008803f02e205cc0c080d5002a065e0b284e5194105ce0b8803f16ae2d845a98b5109ca0fdc4ee41718022564c5ad8be3179a2efc5fb8b4111e637820b3c0130642166c04c414d8026002419080990c12166c0ea410f96c22a2c5a840159362005459b40f58f9a10549b580bd01ea56a431840f5850e02f404782b104ca03d4011410d8f7608bc39e40e397762cdc6ed8b7e818f4b546ad93591c064cf2058cb5b0ae22d52041c27917ed01fe5ac856d16b5011e0c4860f121a42dc487840325aa356c8e4947115be1ac434187610a8e218c1b98083105d009604781670176291c0758024805b00240e940138012031c01680130056043c2f48011008e19741f082ff1119011e274876d0d8500ae5c682ff17a1004e19080992962031c0168009021e17a4015807f002629dc00880b1038e375c45a81731942011a058c0c7005a002408785e9005601fc1908099080e0ecc39993ed008e0c4c7c1890d0b0e1b82023c5e91292011c5bf407f8bd20c8404c840717ce038c127402b96ae2d7c0238b4a8027002401680c7064202640cb80112b2600ec009802b09ca2fa201dcb57165a052c5a5402d80fe17b4063802d016205c432e803b0c1200243cb83f513ca16f40b3814d0642026417f899306122e2430a8a9910fa0574047831307524be4011403b8c12002401680b10f2e01fc2f680c702e219744f285bd02ce05340c58bf52ab6043400483210132182420683130752)) (q (ReplayFast.packedGroup 6 0xd1c5d681650ada01820dcc1f5073206e20fad27d16e106e61ff820c83430a8c0b981a0832f06ec0cb800903ea065c0058009166a06e45d985e900561c04acf8bb50dda0fdc05686610e2a259485d898c83eb07045d341b9832e002c202802a832f06ec0fa803b032e00ac0e083b903722ce20fac03b00561c0401d819700560ee412481e385e62e6a01dc1bb032e1f4c0c6802b03821814acf8695049200ec59c8bcb12622e0415186c9127100ee0cb802b0492567c34a86ed0a82078c6c692dd007616ac42a8bf0807736340ae81c10ffa00ea0f1c2490fa617a401584a901de0fcc1f885ab050a2fc451f8880832f065c01581df0e0207045d082f317a1077e51a802a833f02f436f90dc832f06ec0e0802b032e2f445fe81e105e62f0c3fe8ba0832f0c8401585df033e2f4c5a381df0ad615c413c819717bd077e01585df0f9635dc4878867292a2fc4a778b8f05ca0eac5d1419f8056177c1908541033e15ac2b881df2aba2f1c0cbc74b032d077e01585df0f9617a41fb959f0756210437683f1238e1fcc2e18216833f00ac2ef87cb033e2ce42e1808907562e520cfc02b0bbe1f2c1fb959f07561bb477183f0832f110c76688490a6906060488171a21a2f720a5c56b188602c2077cba3166616ac5d0403b96722d1c0fa8b368057004401d85ed005a03bc015814b05da052c071802b02e252c45cc417181c600ac0a58009175600b45f3880d04922f844e0803b020a15342b5860326fa087c1d18bbb072a4fda0a5c009005a00ac01d85ed02962ecc3b681c709c1052e071802d005600ec2f6880d10b617b46f0937d121a38a45e140e38076038c01685ed002203be0048131175d038e004802d056a00ac01d85ed01c6101c0778bab176a065c6f08ba5121a0eb4a5240ef805a00ec2f6828b0056038c0e3802b005a00ec08280ef17ce2cf413f948d170903be2f680ef10b62d140a58b8c81df101c2f68287149a093a071c00901c62eac5da81130141038e016803b0bda0a2c015803b005a17b41e780e3038e0e9a071c03b005a0ad4082811313822f9c3799317096624a44b28163098209da016c02b007617b400880ef038e002415f802d05d62ebc5a08beb0afe3782016c0ef00560afc00481c7007600b40f185ed03be3784486890f216e219c7fb80e281df00ac01d85ed0022041407782b72b62538c0e382dd030205c45fb8b411bc2139404e880682e300240d3819f1072065c28b856d051e2e92077c02b007603bcad882dd005a060441c8171032e15b40448bc483d315b404440ef802203ba0b8cba3172605c45cd41e397562eec59e927d17c100b6a71802b805a00ec0d38335179217b46f0890d216e10c40048ba710b62f44734802a805b002401d85ed03c607a45d5802d176507a60f181e9007600ac2f683db026200941359119177509ae01d85ed07b6078c098802504d6216c5e1426b83d2446401541e383d200ec1fa80090bda00440f18bab175e16fc2728de105fe28644868b7d019642dc33e8ff71749078e0f4803b005617b400883db03c62f8c0128bbb0b461b0a0f1c03b0bda13946f0826b0b7e00ec01581e907b60fd42f68a190c22032c4868919216e20dc30a936702ba0e541ce81e305fe16745bf41e38b4652dc0f141e9865607a401d85ed07d107a6008840f001200ac01d81e901ca17b41ed80250646035c1f843238bda0c8c1728e6916fd0cae17980a083d3077c015c03b0bda004400481e900562fa45fb8bd3176a16fc1fa83db004a2f14272885b05fe28645fe87a9171d00ae0f4803b0bda100c0158bc9066a16fc9f68bb709ca37846ab890d0ebe44e465b80b9926a2e02015c1e9001200ec2f6801101720ad40158bab17c606041ed8225117624349b3860f073a15c42d0402b8172002401d802b04aa2eca015c0b903d200ec2f6813106de0cac12a802a86df09540af432b807617b489c824e844b0844a878395006902e601d81e9017206043c186c2817300ec0f48009002202e45d793ed174a1e0c072c2ff16f902e601d85ed00220f6c05c8de105fe24345938b8922722efa05cc3db0b7e00ec07280b901b600ec2f6824e81b74fb4108803505fe1f9205cc03b07b64fb42df8403056e17b40828295017220a486e89b10d7e13946f08a19107e355c486890f01b6244a072c0f301ca10643ba40e580764fb41ed85bf08060adc2f68105052a1e0c59b89b101c907a61b7803b044a0f3419581130b7e0f0c01d85ed020a02844d283db09ca378417f8a19107e355c486890f12261c2c06dc6ef0de21c3485b82110c2a036c01a40e589ca37842e68a19107e355c486890f12261c3438586ef0de242dc06d8614807f00240f480a080770044004803f06fe2d5c5ad8b4f0bd20eec42d8b5f01ca2d840e3859d007503961bf8b5700222d6c2f48de1121e219c486896100122d3c42d8b5f007e0eec6cd8b510f06071c07243bb807e071c1bf8b4d00222d6c2f48b5700122d3c01f8b2d0226378442d8b61121e2d7c433949507762d621bfc1c1007d0a2e2148be8826300441fd82ea807f0024008803f02622d5c5ad8b53169e17a41458b4d10b637845af8919106e28b45a888290a450a2e1cf8131837600fa077c3c317ed01465e5824917a100fe30481d3007e0024008818d0516104c0778131174e2cd45d58baf07be) (ReplayFast.packedGroup 6 0x56bc0c5806b15521154ab085971639034e304808901a635b40358aa881a7086c55440398192004c2548113155a000e2e0824907ce1f241ff85ed03123a3c37984b320fe02244b2896712d225844948fa709d615142a190bb15be058c0b082770d8a1b0438888530fae034c24d882f0e5e10b4422884d1056232c431800308721a24162820f104a49dc19483270071044e08995af0e6a1c22089c5ed1d1e25a445c85870de624a44b288670f920624044854310a612540898a99154e0b94ad88aa08227177c36f84cf012202fc4dd94ef157d03260168aae802717b400880c90226028429b80130f8e1f4c2e083e70c661844486890f21761f5c3ec87310252084442d804682530284016885b19d1004e0b28b990142004464080130552306a009cc11121a42dca388537080616fc50c80cd019e20fc6ab8683014232043e485ed031200b43b0821102c2151c1b98497174226941d383090bc60f3440995b10ac62e6c3958129002505960168ba282274fac4da802d17d1032654d8067805a2abc0898aa4805b00240b280c9005a019c1848a9c82e710543e685e1049e035a016c02d00ce2e9a0b8c5e12482062c05e87cd0c06127410b91991481059603380a105e6019c0168099174d019e03380c902e1019e145806729d205940b8802b02e60ee40f1406782e6019c1f8428b82e200ac0b98a3506c105c6033817082e7019c016860903ae019c0168b3902ca065c5e68b2117a253a40b98bca84c315b4147416580ce05920d0d4e916b105ce015802d0e020d041cd406780ce1f4c0b9802b017606841458172849f10542f080bb1106222414390dd10f64b0416b82a125dd035e130888280cf05cc01580bb057e05cc015824f05d61c0406b806685d705cc01585e103160c8410b888282e705cc14d824e837317a412489c3170d05ce127830906460bac19685e90372216c0b98aa485d706e419685e906460924195824f06420bcc1758b9a8657216c5f04323849e0c240dc88e51559093e127802b01760c8c15fc2bf0343180c1a081a08647093c145c02b064217840c582171bd9093e127801b005a4ca407c424f8372093c016896f0bd2239412b8aa102e60a2c176c9c3170105ce0b984171816016450a42eb882e1f349208261850e28cc0ac424f805a06e44b788e5049e17a4190825704c20a2c12489c319850a2e01688e517a109862f0818b0a2626a492042579792216c5e8424f9632092458b41df90ce095a0eec1df03b9085e4d4851283bf2ce44998bc883bb2af458b41db910621ec40e41b9805a28820b8c02d2a790596016916e81931c04015409580122ecc5be8ec9037a2cd2049c00917662df454e89cd169d00b6a58802c80ef0c045c64061850e4374ad48c8a805b018404980610b8a00b4005911a805b018404a89ed0c4a00b403b869a812b02540498060812b229c030407780c22024205819301a256c40b289ed0382102418b80c90c16093c04a874900ee0d4a0b2c06103be4502049c9730055018603081c100c206f40b2801b0c6617a4030800b0642181c2058a1702e213c440693d529660e8c3af865509c2182c326861110b609246a2890f0d7e1b04433809316660f3c5cd819b093a11242ec939a81270c8427085e90c220924486890f113a024c5978217166d024e85d87d70e5e1cac433948328ba066c09c814102760ca4048809303b62eec4f08bbc82e32a6ca59866a80c3059403081c7003618cc2f48171169a2e8454d85c109e21844486880d216e3fdc9be8b9282e3059403081c7003618cc2f4818b01321f340b881b90c5213c45a7824910b60f9c5ac8b571a8a177492080bf0d7e180c24e88cc8373071c00d86330bd2102c54e824910b62034a598aa7154a180c488849d0c462c3430585dd017e0e8c03d844104c22a24a4e417182ca01840e3801b0c662d7c556935f0aa242dc15a9559121a02fc3d6817080c318240ee806101422ccc5a694e91736074405085ed079e0d040b2406183ba02640b2880d01a252cca70911b00560a2c0308b41175e0d04a748bea80c300aca59809903722e941a08060837300ac1248341167e06e45de428b85de2d22141cb4118862f620eeca17013205945d08b5f168a2ecc2a88aad00560344a5994b506822fd40dc8bc282cb05940de816503ba0a0c5998b7b1d92070454d428382ca07040b2800b03ba181c0c687cd05d22cc454c94e919e62e1c5c285a900d60b2431985e9113107760b28b8d060207045564165901a180c1d1875f26fa0344004828b03ba05945be8bb3169e2ebc1418ba482cb05fc0b282e9169505960b282e90c52071c54c41dd8012285c0ee8b3516fa2ecc5a789ab175e0fb417385ed07fe1534481856d02cd0a2e5a68ba117262e745bd82838b32240a0eec00903ba2d7c5a5868116a22cb43e38283061e0fe4481818712a907760bf816505d22e245988b7f1fee52649f8416587fe2e345fa8bc305060f8c0b28df303b905360a68a9c849b17a43e24241848215147788fb3049a3eba04bc097292a3332135c867137502ce0c685d90166117c27b858114b228bc33f409b8d461f0203bc5e901360bd45bd8b9b0ada01da04dc32102b62cf45988b3f0136143a127c709153507760c481dc842f0e6443c4069823a01a2106c30f07320cda0fac3ab03a5018605083f90132))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc18b409980ce000c1438407005a2abc2c3890d037a293454a40679542026c55080fb15420264553802d155e05340f08a9f00ce2ab404f873f1529027e0168aaf029a078454f85c107b6000ca3b8a97073a089445d894080cf2a84033809b865a03ea033c02d155e2a840a681e1153e019c07d4099805a2abc0a681e1153e0fdc1ed80030b7a15b401a8dab25aa0e541ce875f0dda318c54b4067954200b45578003057a2a9418b85bf2ae60c143769407152d00e61eb8bf480270bec54b400b8b1a0432001c0670bd6000c30280130016063404c809f0382026c077832d01c600e459984f10b860f94308890d121e258443390bb1b3626ec5c98091126e44345d0802f172e1f5c1d682c90e5613cc434842f132209a2077cb7b14f22cca071c0990026000c0058b3301122e6a04dc0030382026a04fc013013e0c245ca409f8132019c2f580130006002c04f80e3156e2be458081f10159038e005802d0056567c5ca86ed01dd027e0098003013e065c54d409f8026000c04d802b01e2027c5ce409b80262a6a04cc003037a000c0dd826680cf0594009c0670136026400980e32b62285c84b40e3862216d459f40a1968a52545f740678136026400985eb0006002c0c681c12b5e2a4c050806700d656c455688ef121e149c30740a195260f94ad7832111c202840cc409b813218249df809900261004001800b031a00b404d80e3024e00ecacf86ed0cc2259485d8e37028616ac1f84143979a01ac5e541278006002c00980990136038c200818d15262a84a7482850ed22a9c2b5806b0a21038e1f385c1080217ac01680e3154a2a4c5508357030e0c940ec86850652120204dc00301360bcc005802d15422f4401d80f1013e2f3204dc02d01c6019a04cc003037a0264009865f0136000c04c81050026063409382a900d60bc42da8bca824f026c0018099024e0bc418f8bd0824f150404c801305e2078a04dc09900260bc41e64099800606f400181bb05e62a82009c02d00261f6c01684b50005004e04c802d0006002c04d8013168e53a45f885d907e60a140938bf7046235da093c00300160f9c190802d09ee141c2c088bd117e29cc20f4125805a038c3e980110c6617a42e08d21160a0a4c61b409b805a02645fe8003069200b48568b8f05ce070455740998026000c01f800a8113077ca4a403f807e00b40718011168e2fa4557824d03e500fe01685c30b7e30ca009c003005a06ec33a8193034e00b487f400380062d3401f8003002602640158125024e2d7c04d8b2d07ae1704015814b0111026e00980030135049e17995b116a504965ac8b4f0136079459640a190ca258484e409b838e0e7a01fc0d30007004c001803f0136028459981270b8200ac08283d7173a09fc0948b7b2176236a050c1c704aa2e5204dc03f0006004c5d0809b1666049c2e180a10056041446a83d716f62e740948867024a51744dd856b0ae204e4048949f172d049e0508b9b04c20a3c2478b9c8137071c5ca802b11aa0fba01fc1650007004c01f809b02860264015812707ae14141f685c10f8e0ffc0c4802b030204a400190bb15be1b344198571175106060c985c1005604144e5854d20fe15ac2758282824f02640828127175a26ac09e41278b8253a40018beb20fe13ac0934143813600fc0098099028505261eb8b40828717040a48143000606045a0907f08aa13ac59d41818056062c0e3806b099505de85d92b913ad052659a82f3038e2e9a0a1c5c107ce000c0a18b3f04762d020a1c02b0b82071c4eb86bf0fb242ec6e7814903cd000e01584a9020a000a04dc03f0026026404d802b020a00b45da89db29d215345f8856b0462310c5228bf68137004c0168b47038e0d2201fc013040a085c04d803f0b86050c5fa845502ee41fa0a1c5c30056083c46a8b89213a41fc275896502862f6201fc5c3013200ac0948867007e2ecc83f84eb030226ea01fc099005623540f4803f2b622e9a0f4c02b0b8604a443389bb012244340f485712b620bcc5e341e98b86022204dc099013607a42e18bf517de2ecca76814883d300ac04c81e9013e032c8e4887712d24c5a0f4cbeb175e079684e940b2929026e2e181e503d2098404d8bee83d307a45d6409b8056170c0948867005a09844dd8839012202243a383ad1342204c2b5809b07b9085e009802b005a2ff446a84b6840b0814009802b168a23541748b30841f01ac04f818f0d95081600982f30056071c5e8873504d9079e3048d1b2266155a0f2c2f30a82078e30491330aae2f2a0d0c1a1169d05865ac8249169d04a62f68204824f11545eb4111805a170c2de8c36807302845cc8c811665004e01c8013044d034e0168b6080732a54009c0090252034c01c801302c20cb40f18633022217b401681e5024e274a088c403022213c441f86ed271228620f1c01302c218240f181d083cb29e45bd41e38c120aa40ea816388be26820b0c03909e204a43e480d30142004c25485ed02c22e842e083e70b6e1844023c6c5121a0844023416183ce04a401c80d3014205845cd8249174105860b085bd173505862a084f10806355c184833d29c62e52094c16501a700e49f580390aa218a42de80d2822700b45a340d3805a182406981e517f9034e0168bf080732a6c54e80c9002600e455485ed1d1e25a445c80d30b7a) (q (ReplayFast.packedGroup 6 0x117c54185b9077a05d45058721016a13f49cf866d0369002e0098309003e00942f58013020a01dc03f809300ee002c00f80250bd6004c082802d09e2011c2e089c30c22243c0d790bb0c6638dc6398b86808f009400f800b002613c402380030bd601dc03f8407020a062c5c68bc307c6019c31981bd16be01acaac80c680cf0094005801f002617ac03b807f005a019a023c5eb008e04c203bc00b003e00940048013020a0cb4278807717662e942e083fd13b901de0098105065a007c01285eb000613c402380bf00ee0f9c8728d4480ef004c082832d003e00b45e8806782be1bda023c5eb056a184448689611b362f0c42d8bba8017004c082800b00ee0a6a005c01f004a17ac009810500ee01fc049801309e2004c01285eb003e01dc03f800b020a019c0de804718e618ca023c4a9004a17ac3e48013012a17041f389c31a8a18440238b4a812b007c5af801f171a009400480032642080404c8b7680cf004c01285eb003e01dc03f83ad00165564308890f217606f403389c31c6e2e1a033c0250bd6007caac8611121a00240018b8d16be4c84158806716ed01fe1768bd080ef002c0018051881a062c143897f248202fc1568265000228cc087400b80260c2400f82b5004a17ac0098105062e184448790bb00fe002c28e8bd080170eb403f8051003e0ad401285eb0026041418b8611121e42ec03b86e7056a17ac08283170c2224344b08011000610346d689b91f061d7c115822d06364eac2338a2f001501fe0098105062e007c15a80250012000c04a8ba71ad601fa04ac003050e007c15a80250bd6004c08283170c2224342068257149a06f45af885b16ad01de0de815080a3007c009810500220aa403b830900a101de00f82b5004a17ac0098105062e184448680110552000c20680a700ee024e04a809280ef06e403b40a7803e00940018287037a2934004816116bd026e17e830316c5007e00983090006004c00f82bd01ae029c009801f004a0024082809b2b62204c4d080cd174a2d3c9f680ce819b38443958013020a12a401280cd019f117c15440cd89e203345a88b5907fa1d941ac40cd89e217ac3e4802d0312100c9f68839136216f427a84650ada286441f8373028e04fc06780cd0519031e8ca913680ff06f45a7401f8026041400882a9004a029c03f81bd005a186c00f8bc880ff004c082801105520c5c2f187cb004a00240c58003018e101cad888132b6a0b74708812d10263844ad88003080e178c0128013020a537c4518d6b03ee234c5338b4900fe227a063cb5327da2eda053c013014e031c06bc1bd1359031e4ec8002814f538c04dd53300250096016802516c2321c1848012804b004c2f6809b005a2ff401289c3171d00960168009176a026c5fe83e7004a004c0018287214e1afc27885b68137004c0168003004a0af43b7409983d60012012c5ed005a00245da8be9085200b4009810500220aa45f485bf0bda139c308890d216e3fdc5e280030ede069c082860903aa0b6c3e58a111151007e8c08c108027000c0098025003e00ac2f080bb031606ec0798d8516b63fa44c2886a80cf08e4101401f813602640338025003e004c01582550071026e00f809900ce0094009955907ee00ac12a8bf517de115438d8573013d02660338025003e004c01581c717a22f341eb8009174e2f2c48a86a080cf019c009802b0006067c01282ff014e2e22033c013005600940e380a71799009600f80130056178400481c70006065c0128067169e2d4c5af81e102c22d4417f81db1695019e0128013003e00ac2f080090176000c016809901360dbc0ed818311f6027c2b880670b8214fa04fc25517b9026e0128013003e00240e3802b174e2f442e083e702ee04a204cc0250026007c01585e10012071c001802d2ab201441b7840d0136060c04c89e48137222400080d680a300240288ba6804b004c0cb802b038e000c0cf812300260024001802b01760a7c00f808f27da00943a591930eaa053c369809b013e2e9204dc013005602ec00f8003033e00943a581c7001219a49f68755011e0a7c4fd814f23261b4c063809b0056000c0cf82ff07b6000c5bf834304560d7c1ce834c818f031c015409ba7da002406d80ef05fe026c033c00300ce3622077c02b0ad615c42d280e385fe2e0a06dc02b0006031e0478bb7013f28242908794804b007c009802b01760a7c09c8003033e17840e380250b7a265a012c0090252239c01289e501320bfc04dc3db16f90266001858700cf036c48640258a8200ac3048bcb226613d49e7911c803f004c0e3802d17a600945fb801f000600ac2f0818b1112222c000886a804b00b40098009176a071c5e983db000617a40cb8b61004a2f140338bfd0b82264c17f90d312e22e3a033c013005a071c5e9802b0006067c00fc2ff171d004e0c5801f155200440098aad00d600b4557814d154e086c350401380ce007c1968a990006204ca678012803f019c04d80991532019c0168aaf003e2a9cad88aad0b8204a485d8902803f053404c8a990006019c0168aaf27da2a7c9908a9703d60eb420180090b7a09242b68aad018e204c334822b1c223ffc03a87ab003d02660338099013706f454a409980ce026455395b1155a17040018287080e00b455785eb00124fb452690b5153e24341108611087a) (ReplayFast.packedGroup 6 0x21940fd40318ae605ba003c003007e00c400380350f9217ac03081870b860f94307890d121e219c4dd94950122019c01d806907fa0c3c96a885f0dda0a0484180d2807717ac2e1860f121e219ca4a90bb005600b405080cd290600ec8798bcb042a2f32033c0610b8600d42f5860f121e219ca4a890d07ca061c3e48007006200fc001806700d20ff418792d510be1bb414090832b622d62034c1c116a1019e03085c3006a17ac307890f10ce517409c9495123220dc4868961006200fc0338d9b145a2f2c0d98bcc80cf000c015819f03550186003803f00ce00fc0188007006a01842f5807f07fa002c5a28069167101fe2f5800b184a30841fb80698afa081a030c02b0bbe000c3e5800b07562cb201ac093006a00fc015802d17fa53a403f806917e100d601f80070056177c3e58003005a0eac5b04007806200fc082800700c200d40828061080617b40058003166e285c5a2860f25aa4d641f3890d164e1bb4065836316720a0485440618bda062400182b70b860f94061860f028204ec486890f012a09aa01ac03f000e00c401585df0006067c0058b37006a2ce406385bd2b622cfa01ac00b27da2d04001802b033e2cc41f185ed164e028c2558b3e800f00c401f85ed020a000c15b802d0126170c1f280c30c1e050409d890f13b6552c4339359267a001c4dd4031807e041400182b700c217ac01a81870b860f94307890d121e219c4dd945d292a02440a0813b012a00c406781c101a700ac5ac8b5f0bb250ac13840cf80060adc08281870b860f94486890f10ce26eca2e81410276025401680cd00763f145e6892317e903365a9892316bd00c600182b7007e041403085eb006a061c2e183e50c1e24344878867137651740a0813b012a00ac0cf94e3000600b4091803b1f8a00c204ad0b701d500d601f8095006a019a059c0bd21b9019e0058066806b025401a8061000617ac00583ad2a1e243450b860e812b00d4030800b142e033a01ac03f005601840058035167e02540a440a387ae00aa04ac00b000600ac0cf8b31032e2cb404a8b3926420bec59740958016000c015819f0ee900d6030800b0b7a00d4a718b3880cf07045964061807e024c0338061005600b45fe806900ff170c001802d1aee243c43390bb137645d446480910d7e43745c740618126018401f406780ce00fc0498061005600b4034c3d717ed019e01f80930056177c001819f0b8635dc4878867137602440168b8f0a8200ac00180f3223a048414e880100d101860018077005a2fc45fb828f1f8a2d8201fc03f019a018404a85eb00fe170c307890d121e258443380a3021202cc31980670bb2141a059c02d1b36193c9a38a9e814717ac2e1860f121a25845568bc3268a366c1968b8c81432f445e1839721e501fe04a85eb007e033400580db0b820f9c307890f10ce42ec3eb872b00fe18cc03385d9282e05540c7806a80ff0334030809501b617042f5860f121a2584005807e812b00fc066800b0126170c0778109014218cc00884f70b021764155890f0c1e17b405980d280c3033401f800b013203642e183e5021a17ac307890f10ce42ec4dd945d012204e4030810904e224b429580a30d7e1cac04a9345170a14f47668801170613b40024095a176240c54c40618b8617ac307890f10ce26ec04883ad000610340058609155a32049a28be7171a025414380610dba19043be822d27e604461ae838e821b00fc06680d90b8603bc08480a10c66004427b85810bb222fc15591bb01a50426001832d111e35da077c02d17f9036604c80ef07ce024c13880f10112002c06c40f18d7e002c0018609012a1b1c59e40ef819a036e0058b4481af0a1c4d7822d151202567488094819f00d459c40cd807e56c404c40a1805a17a45579345171d025606781d0807f002c01f8c35000602542f5860f121e219c06683e513765174a4a8091014223841388ef90d7e43745c340cd801600fc04a80cd167d033e0c6840d050e43741ec80b7063228344b58022819b002c61a85eb0c1e243c43386a10141025601f809300ee0254437895f005a277c5fe40c78bd6183c48788a10016000c59b8b391662204ca678563165e1cac117409792c201fe6cd8b36807f01fc2f5803f018e0cb400585c30c1e243c433945d292a23849a28b868113002c549403f812e00fa01ac3f707b6002c0018dab006a4b543af839505ee1bb4631403f80fe17ac01f80c701122a9c5e59345215a2e1a063c099007e42b40058a930016029e1808b30812f106c04c4077805a01da03fc03f00fe026404b8867121e164c278816315510266005953c812f01fc0498095865a002c088802d012e2aba049c00b022501fe005802d168e01de0448bf0807f002c0088c2d007e18cc2f4860f121e219c03b80110c66002c0508249167e2a9c6408be080ef002c0168c230492049201fc00b185a00942f5860f121a243c4b08867007e0f6c1fb8dab006a4b543af8395073a1bb40338d9b001600b403b8309138a022455d40778006318c1848a96807f002c61680250bd6183c4878867007e019e005832d021100fe0058c2d004a17ac307890d12c2366c01f8b37153e32045dd403f804a538c01f404786f60b3a01fc00b185a17ac307890f10ce0772012c00b007d007e24e91d08027180420987cb0bc2062c24e84551b1a))) (q (ReplayFast.packedGroup 6 0x363420982871202015c057818d000e49441ca80450045061607782ff0307070406941818e020082084c1230151001e6c68413050e240402b80af000e0c2c0488109280905de37993171252482c271896482eb1b74222920c82e7001412c95111e0905be405860a82cf13dc27f815881d7161461d80e90eee1f043de86670ca5019e03380208133034c17980e48127024c18282fb0131036603f809905e603aa03fc2e905fe01fa051c1c3014d02864058234812b15945ef4015802a02542b08b8c812b002404f8123014500560b38b31002a06ec3e987eb083606fc08b80a2802b2d2c0b38b3105e6005418280a1039203ac16180948143072406c93ed0141005620d896f27da106c18480f9002a0b0c574416782ce05bc5a582f307520c140b982c316f505ce630950f10ca254c69c8c3f1cf614ac8ba8139012231a439586bf06aa45dc266416f97122dfc9f68b4a82cf0da40e180ee802b0c1400a41659d9202b20b1c3eb25210586004808082bf40042c44053893a17dc02984de82a34814722414f8b16087a0a6d58b24fd052e31b944a8293174c8ad4147831e28420a1c7131d850506374936f07a6017435f8e4c827f0b94072413d817a0a5a09dc009019d04c614880228127024c17f8094801f07f4007412d8ab22d9c3878717214104a67ea82451df9049e05e84cd24be571a07ac0f502e5000e00184c8824b000c2ae41238006067208bc00311c5044e00192a28223000c15d410d80061fba084c0031a2503fe00193bc81e3000c5ae40ef80062e2a075c003196903960018b9e81b7000c5f640d98006333a06bc00318a1034e0018bce819f000c5d840cd80063412064c00313a1031e0018bf28187000c5e040b180062fea056c003168502a60018bf8814f000c5ed40a380062bc2050c0031979027e0018cd0813b000c62440998006331204bc00316e902560018c6e8127000c64e4089800632a2041c003181902060018aaa80ff000c67040778006334a034c4030be619244b288731b5a06b43af823e80cf1614730406184a609446aa404781e6073a01fc3f7022d00ee2ea88110c3d00e63e787d10c9500860018020806b000c4c380208063453444b925e805b173c1f087c7237250142408909117622f436086c710ce34e40a0832910be0204054884705e6224a015c0bd1c89009636a82e1004a15e42379058804b11ec826401b85e62c02008c7730841002e2fb85b88013000c1864007a73a2242001c009003600940e080110bd6000c012800b0036001c0cb8ba7175e02b427584551751000e012801b0056001c00184051765009600885eb004a002c2e1801b020a001c00189ab169e100c0168bb307da04f4a46816712062df2016c01b000e002c2e185eb0056041400182b70c12067c5be809d0c2213ac5d48455225a56c45d64025805a001c0128ba704aa2d3a016c007003600ac0018bb3174e067c072401b8062002c00d802d000e3b245be40318022002c00d807f005b001c0a6401b8016170c00885eb000e000c5d9814d09e229e41848b7d174e006c6b58047169d002e003800b166900960168bb4802300b45da8007806200d4012802b0022001c2b5803918860f5c0158003005a093401f857109d60614627803b171100fe01f810500062f640cb80b1013e09fc5e3948d170500fe01695a0807300c401a94e9004a00ac001802d17e217ac01c8beb08aa2f5c2758185189e00ec5c34039804a00b4018803529d22fc4082800b0006065c0d080ff04fe0954256948d170d00d601880250022001c015803f006a2f742b88038806b00ac01f80390b8600fc0168bfd0056065c01a8b5e807f20f4aad403b8d7e02ca018c007004a002c015803100762cec2b88148807700ac0058831165e443405e80608063002c59f8031007d00960088007004a00ec03480770106019c319832d0b8617ac04485d90a0e243c3b34089a9d22162033c5710bd615ac03f806718863b245c1407f8b8617ac00184f100fd020e03480070022009401d807729d217ac041832d0c6653a45538a99077e061455140838ad61504ab38c43154d01de2f58aad00ee0cb453c8b8c80ef2ab42a085712ab62f742e185eb0016000c3048a79061213c45c68bd10c2235ac486890f16be2584433818d1b3651745e1813901ae0eb4a708ecd105a1e440884069804a17ac00880db011201a4196800b13862cc2034c3e70b8217ac00589c309e20c246a28b310c222ce448680f1012d00ee0128011007601dc6408069056a17ac0058003062e082c03fc88f0c2101de0088025007601a42f5885b154901a65f38c81155900ee2f5800b168a216c59e40258022001c012809301de032401d832d005a3b245c7403b805a08c413c4035842200d48864011800600ec20380110056067c2ef88132b62537ca7184270ac60e54395800b00d2025417d8b712a162da2034cb2f00c30bec59840118076204c00194cf000e56c40308069065a40a4a7180770022177c2b1872b001601fc2f5808314f202565bf8b63041a2e1a041c15b15322a5c470878480ff00b45c782fb16f101de034832d005a020c55485eb14f22e22034c5e90ada01dc5538c8117c228e4033c56d170e29e45534061807656c4003800b0d9e0cb40538a92807f1b3c5a0403b813200ac2ef87cb0016000c30481f4806b) (q (ReplayFast.packedGroup 6 0x4148e5869d00b619dc0008195010a008c01084c5026e481426b81838a02299209bc195004212fc26284c700b6021401181050002472c34e8677017e2414400939d0306002409b81bf09ba14043f1857a832b09bc000867723961a7402682630a5e0c2418082f5032a3a9c0778b7b1702205c4674195a396000433b81950a5e04b40ce9283020a016c10489cf054a13649408501026a28741ec955704cd067600091cb0062110c0104195898e00820c1c13309ad01b60368022829f07340914025804a124c01640df820e287406f40938246206409292ed012504e600381d281c7071c04040118e820042070c1c3000d028e06980210146039415e80a785fe03ba051c08105e2034a04ac871035901a621183d880cf17642e783ed10ce42ec155819b22ea16bc474402d805a2f1c05381c500d22d540538ba901c6019c5ef87e70d1a1d7c04a80d129662ee4319836d16d9019e0718aa301462cec033949517ae008405380a3167603842278bdc81c3008405387cb102a4c3c21f874503064fac5cb85f71cc21274381851b028e399a034c0e300d22d5407083b301462cec0338bd71546364c5c1833f27d62e5a070c0a7102e256c5ef406996aa01a407088d717ba01a45aa80e1074a0c4c03380a3167634e409c942f0856191c5ef40e1814e028c59d880f01c210ac5ef40e1829e029a034c067014e028c59d8069027234e4070814f902a2f72070c0a31676019c03481391a72235c5ee406996aa029c2e8814f00d22f7c07087530b160ae2070cbb9014e20549f680e080d3053c5aa80a701462cec85e875917ba01a45ef4189801601640a0414f814e0ecc0a74109880e0a1c9b5833f14220abc1d8826f05ad019e43290b700ce04240c480a701462cec0108bd917ba3fdc5dc844f0129062605381c516a9042643290b7014e07145aa80a70fce2f7c8e480cb014e205c01087fb0d2a399a033c0a7102e019c05340e3839a029a070c1cd0c65028e05381cb178e00b6070802d146a0082016c02105e6042459d80e10566028c01680a7189633941fa80e307220ddc45e839503120c1466b813d18f1027e2c2809e805b00b414a90c7014e03842fc86fb004100b618480e1014e00b40e48aa2805b029c4f4802c8313029c5168194805b2cec0c4819d117a06840cf8aed050e0c1456e802d160e43540fc809113c60aba016c0a7145a00b20cecb3b033a068658f92ed199106760ce819fa5da038a0ced0bb014e39ec1c88b1a8313062493780e0832b15945dc40e181c22f7a0c4c0e1199636341ad83a0830305448e3814d1ccd038618280e103020c2456e41818042042459d818101c2029c18490f1146e2b320c0c0e10302062443288bb12a60c2417f91b9163e2bb41ca8c3f1a7214ac048832f052e2c1a0c4c365014d060607080a706120bfc4f78aec821300840c9802f014e17dc520810881c3008417f802f0146029c2e985f7093a0384623802b017a1b74ad482f3189603cc76a8a311085038624e80a70bee174c17f80e107be00bc1fb8365089e0bcc45d841f072a0c140c480f3011e399c376892902ba0604230871c8313339446a8cb0830306046338cc7296e28a20c0c19f032a28a468e40e181c2029a04ac095014d05de2c5853a821702b4067814501b5042617f8c170392431a016cbb916aa00b415980e183922cea016c2b307ea0bfc0c4802f020a00845c180bd2b520bcc5cb90cd175200b41ce856516da51dc5ef40d78e2e4292066c02f0015027e42e85d300410276a41896480e7203408840658b9e12cc0bb405783160c4c20891490f161dc4070838d0d2e027435d8057046605e4007834e801b07340e38073050e027c310800d080e03cc1d682d700ca0df2039c1c1001a0334084875f00e603c2066c779001901ce05680ef016209ec464400d875a07340068c1924ca020a006c073001a07340884073813a027c039400b8ba61274005409f881a4b2a04ec2cd01c1020e04b807785f603ba039c0730632008c047802080e710cc0e681c10dda10340e3800d07160e3411082d5059a057437583d912fe1f34000806500ee08643d28073253e16ec04b407781ae24a40664073920e042c077400d881a0c4c1d281c7118a07340918073027201dc4be90450a2a08ac04e82cd001a1cac94687a5010616ec08f86e9233a49e44bf875b23a5027603b81c100e618bc822840d11662a1a03bc1cd024623140e081c70eba06741c38181013e2cc404e842b101a01da006c22b06260d3c9b7800c833b01cc0e083a5081a50043bf805923f502263bf91fa80e723141898a51074a0c4c1a88371081a25f4115936f00e5020e044935d010506061d283131b3e073417d8096802706840de819d0026045c3e689f10eee18040c687f709aa157c2dc801f8bc20082009c1a118e6061400f95010026008200fc1a118e623942f187cb0c020634010849d08aa007c54183bd141e06020d0c021034206ac0c681af00d6036a0d7d4e9015906ae0c280ce834302a40ce810d102601120cec0070101065e0918080830f048c0b04185800e05820c1c6d91861060624e81072aa902be057902f206211dc81940af815e40dc236903c815f11c42359038808b075c003c00703820262003c109031a06040c186050376061486d8703015a00842e780071262033ca7480da800f) (ReplayFast.packedGroup 6 0x3ae40b94e08173008440880b9261e56c43f381cb039a533c07540f797e205145a340eb93de20442ef8d150126014a05cc0210172048c040810d1026020c16081d6817300844f780b916c603ac0e682ff16d502e601089ef0172053c17d8307153102e601089ef060a02e2075c02113de2a5c1808b6281d30a6c4d68aa081bb0c1c32b409b81362dac17c8b8081b33d3477280571e9d0346717850922b502ee3d98e60815f013c94f40a5ab16265204fcfeb2256370c8874093a40a262a046c08d15b60bbc57c408d860e28ea016c4730059022623a802c80bf017c016408789de00b2042c46f005901e6236802c80b311e4016405788fa00b2026c47b0059012e23b802c809300e4026404187da0a6201ac0bd2b5224c2013c46b0059003e04f801311364ca40038027001e0344010817103a5009e01380d101a5009e09f80ee801f03440138035001e0ed4020809305bd010601380d1001e0ed420a8124806b009c0b0400f804e0584007802701a204e46f68020801f115499487770082012437f86f902f230ec329803502da009c068800f2542012c15780d880971fe409287e9244e015c8ce400f801e0492024c7770082009c01a8c3b0bfe03443e688030ee20f1402587a72afe04940c2818703fa4abc46e812d00921b9c0a5913111fe20140e9404b805a1efc1a58f65015e03fc22f94208083009c01a85ff01a21ddc3d2804110060f14ab1883b255e0362020c0271876034432986ab024900d661d877700f20b7c1e286532ac64922013c7771016161401383c10aca17fc3d0861e804f1ddc4058585004e0f140748c3b0082012c01a868b0d5e1d440464041876a0102025c9f70f71010640580ea806326fc8858632803b04340404017850e101c1ec4015831e002a008c12b0b1e01640118011233a53dc2eb81bf23f600742fa80310f7d004600880590256163c2498023002a14cc3df80170dd606fc00e401580220054095858f02a6459449281cf0c320634249869900b2111c01184a5007222ba008c12b0b1e3d040258023032200440ab8155076a1d4c8b2801d0bf60e14020834512f630ec3bd84470072192c25388ae8083012c7a083b522ca04ac011819102560de40fe8a7d0262282200ec12b011205ea008cf41025600441d7801c802304ac008801d837e4fe2008c0110efe06fc7154011837e163c3df85d7009604ac011819123f617d4020815902ce00443a7845b007200743254041809647ec2fa858f0f7e175c095802300631d440c8845b0abe05e401c801d894e16e200ac817039600dc8ce40098042021400091cb003a19dc34e804d00620484020821d0012016c29780bb017a296c2638801025a021c2b480a509fe04bc099811901ba172400a8b95136e2ce45a98bd100ca2f4a00ac2ff002a2e3a052c4d92501021600091cb003a19dc34e804d0062048402d852f0c9602140108a5b098a14042dc84d9098e04b2042c69d0cee192c00091cb003a01340188121008208742d784bf0022114a018c041043a007400491cb0d3a016c2978677010217dc0188e6708a604b426f85af0d6a192c18d84a5004602140b5838314aa0a9c1044085863619dc2298421238a387c1048fdd07020a9a018c009010200048e58031008202140528987274502960428009010217dc33b91eb0002472c01884830c3e010410e801d0d3a016c32286b30d764d3c000815f063204cc03480dd1542073c54d82e5214e2a62042c009010217dc33b91eb0002472c0188041043a09bc34e8453010a1aec35c91710bb600041be40858c9613e44434041803a00240008677008200848e5869d009a016c26381210496020401185f7097a14042698e66808300740048001239619dc34e804d00b614bc09682cd05a601040408121004202f404792511001010600086770a5e472c00e812d23d617dc02087ed08a501062fb867723d600048e580310906187c297826f003a088409682d3059a016c02084551c8a287400587270a0201a452d942d14de073a020c001214e519ca958800803b007433b80012396002416a80410596067494192330d3a192c50880f30a02002c0404041803a0b440ce92830002472c33b869d0986135c5088501026a06d200ec001239600c422a819d0082000433b852f23964a0c042821d0d3a016c26b801d01ce008c28081830c96200435b856901170e6c13683ee803b00048e586770a5e09bc01882630012067494180850d3a135c241805b0116007439185030e3e1efa045c0810046040c0c181c51ff101062978040810b130c020c4dd0259002601080010cee472c34e804d0062021408a8105090609bc02d80410bc203dc4a78009003a022c0d281bf014a2214168821d2a2e0e2207bc0410002472c01884430cee02142978209032a53dc92040a594fa0692020c001239604dc4008009001600048e580310cee1a740268085026e200400491eb0bee120c30f8115020a010407b83150a02192c35b8069039e040405240f7800219dc8e5869d009a021408a805b004603dc000867723961a740268085022a016c011808b026e200408281cf2aae15a4916810f043904de00091cb0cee1a740268085022a041402d852f032a022c09b804115121c9c1ec9557103e073a0cad1cb0d3a013408a805b0046060c09bc11509ba136c25e812c810b)))) (q (q (ReplayFast.packedGroup 6 0x1dc018806501ca020ca4680ee80ef02b40098197015200840408077076204f407782e90e02039203bc097012a004c04092ed00ed025605880968107004c0cb80a90b9e0fb4010800701e2020436482e91f4e1524072407185fe034a02fc0c104b6090a022c01301c50006000830501a5000604b80130002065c40c4001800e008405381d30026020405e89d72482011440283d50002419a022c00700260204089817f1f861c3c38b8fcb1f8e280c44482731da900de00381d2802700dc09d810d102602a4001802100fe0f9c00980f1080617cc02280ad031601ac06d8e3712a6258474787f10fe603943af86ed080e230c0418c19232a030a022c0f1006e04140c9805f27d603bca4680e4806f034c086841b008a00dc40c404588360414022401586761634038801480370c2400d405180a2025474380571a95025602c804b1aa501460288d4e808b028c0eb4007806e001c04a80450026000a04ac081037a028c08b408d860a0232049c5d323dd01a624e8020807b00f4014c029251e196a028ce83009a3a7a020c45914b500d60798e66805b424c0269074804f009c82e9075010a3caa013c02720ae016478c4027804e00b4792401d8bb2008200ac1ff048d000e01a80c700820054061800327da03c2001c0350082031c00a80c31b36259485d88670042000c85680a9037a070405691750d7e02b41f685cf004205840cd81990122469c0854015806a005400e80f101c2363406b80e4803b069c0018035004242b40548041003a02040e893eb00a2039200ec0c9020a071c00680ad00ca0392001c03501de000c0e38123038202b405480f10b9e010400e800d0966039200ec0350082000c0e080f1018e4fb40614003800600d404080ef018e0104ad880a9003a03c49f593ed0106039499080c280bf0594040401d837a0592001c035010203bc06d801d037a03c401a80410fd603bc00a810d102602a41f585c70d921f64259895301ca25846d6875f000639dc041401d806a020400e881302ca02a200ec01d006b00842e981cb0bee205c1b38d15039a00d40498e6724fe562c4c54035838a073402f4015806a02e401a81cd038a072c01085d3093a01a447e88b1016604cc0a880a5002a45b43e886e280d300d401085f7039a07140e585d31cce05f434a818f0266002c289934f00721c1c6c280b3014900d601a81871026044201ac0c7004202a401a818d01c206f4040801d036205840568165019e03bc144807f012a039414391ed06f61c0c3928068812b057404a8a1f0185025618793cd013a47a201ac0c902fe03c401a8095020a071c00680ad01ca019403f409582fe008404081d100a20bd40724035818e03c42f8817f02ba03bc01a81c7001a02b407288c907fe025206bc2f5010102ce0108407050e02cc89f87248167073401081c50166002c099817c816716cc0c440478202011a043c71501ad017e00b80378fd601fa00bc021010e017c24e8e61006e160c00b81cf248202fc0ba8ffb221d005e1438021080e44fc392801700ba1c5474c4017802e002c09a836a810f017c1438021005e021c2fb8a41039e101c0a383d9001604d45084087805e017c01085d30bee12747308a41039e20b448f805b0282155202fc031004228e42e985f71cc2163c01780b31482017c07580cb1cce014c8fc915b0b16114202fc07b152a2d24043805f1e4903ae010920b23921bcc4398ba107222cca059c0211cc217dc2e983670b0a34540178a41039e0edc21383c90ba61274005898b12ae47e492a84510a06456ca4080528143050c02e407f806202840208073930601cc0e6808b00e617e4405802106ce261c05e81270dae1b7448b8529078e0ab492f8ef280e717e44058021130e1f340398e611482073c205868d0f46109a039c02101f2102c0e584bb1016261c2e9800f0166182a020c0a1006203ac077804100fe20342058d7f00e501060778041014f029c0694041804203dc37280a9082a003c06380f1101a071c0068d7f015a030c067830f008103dea58808105fa034a075c031014203ac0408e71021903ae97680b1012e52cc04c40b185de0392050c031014249bc058800701ca0204086880d05e6034a058c0a124de070c0e28266814302c405080ee816302c4050c4170042070c05089870ba6003c0df816f016705346c240b1800e00d61808080806300c45e980b101662e3c075810505e600d2075c03113cd00d601a8ba2816700c417f8bd2806302c40e58b47004203fc20380eb131e07341438bfd016600c435f8acf00ba24fc048806b01ee0ab45da8339067d03ae0758b8e81ff2e8c3ed81cd016103ae05880eb0162072c5a38ec901722ff2059cbf701662d842f880b103962d1c010898f17fa040c203828701fe00c41c880cb0d7e1b7443993f300ba3fdc4bf8bc482072ff45578b61016200845d189c726d903fe0598b6117ee101c143913f050e101c01080b1131e2ff40e58b4700620e4435f8a8910e601744bf954b222103ae0e68aae816707140584031804202c44c78bfd03962d1c86e90e7012221cc61f886f12be14ac39580eb0c5a2f1401080b3050e0abc74880b10396174c7fb80310bee12748ad845515060424436925e81d703ac05840358042174c55780bd01fe04842fb849d1de6361492584df0e0600d207fc0f3155d) (q (ReplayFast.packedGroup 6 0x3c1c025825f0345011602781a8806f00ac11c911d015e00dc01d8077004900de11c803701660024347804512c6123402f404782e63c2438b8128806b063c3748a5b028100260028008801b00e4222802e8013002411c869d006a3d741ba8d8d2562073c1d480130105002611c805b009a06a401a804500123d749588079005600340a080470b7600ca023c23900b601340d48035008a12740158483008e155448f404d847200ac02d8035008a447400b929f0049011e030816904be2532022c7b7016100d611c80451c5e08e4022802b016644740328cad001600d400b92b11eba103402d8079005600cc3cc8019007a013405a81cf008e02546059518809b04cc09a838c806b02cc332802b223a3d7402d803514b6140426940458472002402d825d00ea00ac02d81a9223a237c0364009801200da01fc017013500ee00b808e806f02cc6e180368053005c0478020803300ec00bc0450f6a1e8c3db806f010a021c03f805d005e00643f58005000625bc010839500e6005c520818d013a002c014805311fa06dc02680fd0eca247caa0813501460e4c0488331066600fc5db4073805e01cc0e7818b001600a4413814b017101ce024809680bb008401588d3008b008403980c100de021402287ab0f6202cc05b805d146a38445018089013a073a02ec045004201cc0598665010a01bc05b868b00721afc01b879f0f5603040539519151202fc02e831d039e002c5078e47013a041a05bc49d00f212ba053c0b3006e029c08d80b6808b01bc0428045123e09f40608005018601bc0428045123e3c32061c0dd152d0116027806f0c4e0114039c06f010e01cc91f955f00ee1eea039c085010e01bc226891f06b61a64228863b018602ec0c6853100e61e3a061c3d107961942060c085000502f60be817f06324c6205dc00b08a218ec31b80b9944e140a05bd5190129024e6048f091dfd00067f59283016e024c00040b38292000204fc09f000102c605d8000815b05dc0004017802e0002039c073000102a60c0800080230044000400b80160002053cef30001014e0298000807700ec00040a5889e0002051c98b000102861c88000813b28dc000409b90ba000204cc365000102567338000811f3984000408b8bea0002043c58b000102162c2800080f317dc000406f8b1e0002024c1bf0001010e0e2800080832044000403d902e0002019c61f000100ae2e980008053021c76340198c2e0002002c001004201040028e67006a021400c84570ba6046c6c280e700aa4474011812d1e7617dc01c84bd0306022a00cc0010042174c0028e670082046c88e811d00aa3cec01a8085025a17dc0828019005e12f4045802b00521c3c38b908f00b23cba014c0d90052407c83c80331e3900ae34e8a7b123d00a6386907100ae3c8200cc001004217dc03c40058002008400c8e45023e000401080191c8a00140798098800b000400c8049007a008401585d322b6127402081050d2a073430e95a301160314050802f010e01bc7bc8fc31e4a42140028043005100f600080211c8a00ac2e9915b093a010402881cd023600bc04580c500de00f438a87171e5a0164846403d820a3dd4002803d20ee3c7c02b906e807b1c4c01e8f1c80df00042fb925f0cee28c2024c0010042006472285d322b611140e6869508b200e452d818f0016140450e806e8033000401085d30d7e017400c8d85223a01249c64079805e01e2024c69500910066000808f00420104263806d017a1afc02e86950b0a162c93f8019012a209c28180cc813300040e6806e811f00040108041098e163c036407d800217dc50e8a2503d901b608f802480830004010807d00da17dc24e80350082006424684851daa0524332806509a600042e98a5b086647da036c0010132008403e808f0ba6026c73086fd058e1e943d9879901a21aac50e831d00da3b5405e8a5b03de088c8ad82752abe4714104409b80fa008401ac0350001026603e8021011300042e980f31cce122406887ab0f6216143db858b1e8a247c76a82752abe329405e941d029101f600080210ba601f4044807f0b1e162c3f58a032abe456a044c001004201f42fb8d71010a202c501802b011501f600080850042174c03e8e670d1e03b448e811b005e3cec8e3800b09fa2a240454085839a000203ec0210002399c242811b227901e606a92e280df008405e808a809b015403e804d00de021479180791e610216044808520f50136000849d0bee174c04c804d1d7e41ec760805901364242026c001093a17dc2e98057009a3a548398e97013715544c89584813300047918f311ac63594025800b1e5214642c2958480df418478b804d20a90106079808f00de010409040978002174c4c581812b16052c2334095800220443fd408381362a641098aa08103199433687be8027004c51e8020802700040098007039206fc4b7807f01024fb454f8309176d02065a78b5103c22d4a03bc61d000101c620a94c080cb19942584045806e0082009c18b050e10344bf80130042501c8758a1c806f44f40004013804202fc21e40078396000602280d30042001c0788037002602040328099060a03d404b800128ee00c2032c0ef00e2011602280378026065c05480ad006e01940678003004253a41eb80da80cb001c07880c90026065c05480ad0006) (ReplayFast.packedGroup 5 0x49c201bc079005e290401b403b800a00cc20d803a8027001401e8033002603ec00280330836073c05f8455014500f600280130066106c22a803b813a099a009c031000a00cc07d801300660bcc0028a9b004b027408080248027004c01d402580f2001493887030dfa12740158459139e0504012807d151211140594013800a00cc20d81cf000a00cc04c82ff12a6004c01e873527821afc02980cb24161bcc57f899d160100f60028a9880270014554803305fe4fb454c80050316000405f801321f21e2456c403b800a2a5201bc005053600ce00280231541006e002801b0de62adc56280a51601006e00282290bde1fcc4b2801b05e6028455b402da1f2004a014c0791311009e00b8080803b00749a84025831e009a011c03d0051006627d942c801f01e400c400980022daa001c0090006005c010802b013600b40078051004a01e424e8019144600dc22484fb008a008c01d803323dd011600280790042127400b802d001e0144012802b144616c400480370892000c02a8a3104cd00ee03c927f0b9649c201bc5b1017500ce00285b100f2028c2b384fb01be01545078467039e29040a5400f800a400a004c005200601a400483b5011600b400b8051001e059c511801f003a056a007c005001e005c0458009076e008401592410066073c3ce878708c2302a007c00500120edc074400d97a21b245c0400b800a35e2004c00d007a00b401080050116005c015807b00a20094017800f08c2002c035845f09fe13f42af8009008e471c05a81cf08a236348fc4009800a127401584df0b96361400480e8801b001403d800c806b00140e7402d8f6600a2013c7cf0a02002a006c017004e0034016803520fa0164799403580ae012c792402d804e00340168f2a801b023c7f940098056192c5448062800308e4004803b006e0114717800100aa116404a8035001a00140268f0c801b00dc0008239008a38bc22c8463001a118400484490cee383405d404d943a109402e40478cde134a01ac0790c7611442b3808700a10006002803b047200dc717804d08aa26fc2228457001a00d400580010a02192c0998483001201147868425093a3c2402e863d00e2287416c8975081a027c3c782410125000601b82391c5e013400480450886008c02784c70002011a027c037007608e4717802300120114786842527ae013c02d8c0b23ba08f40e7405d8472023202dc23905c5013e0738120809b00bc01b849d005600d402680870aaa02ea026c03b005e00d40058009047200dc0228f0d093a01e40028f07084a3c24026804f00b23bf404f925f148213ec60581ce809f407c12281a2809b))) (q (q (ReplayFast.packedGroup 3 0x4c8008017011e0104019841b0016006c024802708ae00442d8801d0071004603c80050d5a1154800849d005616e40558053146200a43a780191d9a0ebc0084027800a00040098ab310aa2b8200dc00500260004019841b039e005454b4003802600cc20d802f0006002c285400380620014554803b002e023c0208001006600dc00d891f0006009c5698ae127da51dc5884027800a17bc01983f7004e2ac405089651b361fcc56486ed27f9009e00293ed216a02942068aba800700140198017011e010455485ef002600ac05480030ebe4bd417f89651662019c579400380f2023c020814b104e000c0138a1d264e) (ReplayFast.packedGroup 2 0x84007809912a600045e8800d1702058c5e5400180f2001400b808f093a003c00389c900021d7c3c889510196137c1518a1d255a11240564001800210345b583af1cee005405e40118042062c00f801109fe118411b401180f212745354009800e008400480bf0059002e011803480070084015803f0006)) (q (ReplayFast.packedGroup 1 0x99a003c00501d1000e18480028003002c0038b530016000403f8003000e4fac5ca4001800a002c003807f002225bc9f68bb70016001c03f80110012) (ReplayFast.packedGroup 0 0x840008003004a000402180068007000402180048003000c0004005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42137 : (runProg 6 (evenMask 217) (s42137,get4 s42137 0) p42137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h66 h76 h80 h88 h94 h99 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s42137 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3261,Z7552,(R u1 Z3 1)⟩,⟨(R Z930 u66 66),Z4235,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u29 Z1568 29),Z5060,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),(R Z6370 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3493,(R Z7809 u104 104),(R u1 Z200 1)⟩,⟨Z1042,Z4667,Z1042,Z1042⟩,⟨(R Z1840 u35 35),Z5339,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u49 Z2579 49),(R Z6568 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3735,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4824,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u109 Z2128 109),Z5638,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2831,(R Z6805 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R Z562 u76 76),Z4007,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1403,(R (R Z4955 u12 12) u76 76),Z1403,Z1403⟩,⟨(R u124 Z2271 124),Z6078,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3037,Z7160,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3320,(R (R Z7611 u64 64) u104 104),(R u65 Z31 65)⟩,⟨Z967,Z4330,Z967,Z967⟩,⟨(R u80 Z1638 80),Z5127,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2490 49),Z6412,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z266,Z3564,Z7833,Z266⟩,⟨(R u24 Z1111 24),(R (R Z4740 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z1906 109),Z5373,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2652 u60 60),Z6632,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3771,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1307,Z4867,Z1307,Z1307⟩,⟨Z2172,Z5801,Z2172,Z2172⟩,⟨(R u113 Z2928 113),(R Z6859 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4062 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z4977 u12 12) u76 76),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2315 109),(R Z6140 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3087 124),Z7246,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3355,(R Z7722 u64 64),(R u1 Z91 1)⟩,⟨Z993,Z4399,Z993,Z993⟩,⟨Z1737,Z5203,Z1737,Z1737⟩,⟨(R u113 Z2512 113),Z6494,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u66 66),Z3618,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u24 Z1155 24),Z4766,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1960,Z5455,Z1960,Z1960⟩,⟨(R u56 Z2736 56),Z6668,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z476,Z3850,Z476,Z476⟩,⟨Z1342,(R (R Z4915 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨(R u124 Z2975 124),Z6903,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4085 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1477 29),(R (R Z4997 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),Z6192,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3103 124),(R Z7370 u104 104),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3428,Z7757,(R Z162 u12 12)⟩,⟨Z1009,Z4531,Z1009,Z1009⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5313,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2532 49),(R Z6538 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3677,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1200,Z4797,Z1200,Z1200⟩,⟨(R u56 Z2042 56),Z5537,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2781 u120 120),(R Z6712 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z525,Z3880,Z525,Z525⟩,⟨Z1370,(R (R Z4936 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u99 Z2232 99),Z6020,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3011,Z7042,Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4123,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),(R (R Z5022 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),Z6270,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3205,Z7520,Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3294,(R Z7556 u64 64),(R u1 Z8 1)⟩,⟨(R Z934 u66 66),Z4254,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u93 Z1582 93),Z5075,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z6378,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z227 65),Z3500,(R (R Z7816 u64 64) u104 104),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z4691,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1852 99),Z5345,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2600 u35 35),(R Z6608 u104 104),(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨(R u24 Z356 24),Z3741,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4829,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2150,Z5666,Z2150,Z2150⟩,⟨(R u56 Z2843 56),Z6812,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4023,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1407,(R (R Z4960 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2279,Z6086,Z2279,Z2279⟩,⟨Z3043,Z7175,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3325,Z7625,(R u1 Z38 1)⟩,⟨Z971,Z4343,Z971,Z971⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5142,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z6424,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z270,Z3581,Z7846,Z270⟩,⟨Z1131,(R (R Z4745 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1924,Z5410,Z1924,Z1924⟩,⟨(R u124 Z2668 124),Z6640,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z421 1),Z3787,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1317,Z4888,Z1317,Z1317⟩,⟨Z2177,Z5845,Z2177,Z2177⟩,⟨Z2942,Z6867,Z2942,Z2942⟩⟩,⟨⟨Z742,(R (R Z4067 u12 12) u76 76),Z742,Z742⟩,⟨(R u124 Z1443 124),(R (R Z4981 u12 12) u76 76),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),Z6150,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3091 124),(R Z7277 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3373,Z7730,(R u65 Z115 65)⟩,⟨Z997,Z4443,Z997,Z997⟩,⟨Z1755,Z5217,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6508,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3633,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1167,Z4772,Z1167,Z1167⟩,⟨(R Z1971 u104 104),Z5471,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u56 Z2749 56),Z6678,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z480 u12 12),Z3856,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1349,(R (R Z4921 u12 12) u76 76),Z1349,Z1349⟩,⟨(R Z2210 u35 35),Z5990,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u124 Z2983 124),(R Z6991 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 Z818 80),(R (R Z4095 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1491 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),Z6228,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7390,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3454,(R Z7765 u64 64),(R Z166 u12 12)⟩,⟨Z1023,Z4567,Z1023,Z1023⟩,⟨Z1818,Z5318,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6544,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,Z3710,Z331,Z331⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4801,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u56 Z2046 56),Z5558,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2785,(R Z6730 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z536 u12 12),Z3885,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1381,(R (R Z4940 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2238,(R Z6028 u64 64),Z2238,Z2238⟩,⟨(R Z3022 u60 60),Z7096,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z883,Z4155,Z883,Z883⟩,⟨(R u29 Z1508 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z6278,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3209 u94 94),Z7525,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3302 124),Z7582,(R u1 Z15 1)⟩,⟨Z944,Z4274,Z944,Z944⟩,⟨(R u93 Z1592 93),Z5087,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6386,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3506,Z7821,Z247⟩,⟨(R u93 Z1088 93),Z4731,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1859,Z5352,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R Z6616 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3760,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1278,Z4847,Z1278,Z1278⟩,⟨Z2157,Z5700,Z2157,Z2157⟩,⟨(R u56 Z2852 56),(R Z6840 u104 104),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4047,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1411,(R (R Z4966 u12 12) u76 76),Z1411,Z1411⟩,⟨(R Z2290 u76 76),Z6114,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3079 124),Z7202,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3331,Z7690,(R u1 Z42 1)⟩,⟨Z984,Z4378,Z984,Z984⟩,⟨Z1723,Z5163,Z1723,Z1723⟩,⟨(R u49 Z2503 49),Z6432,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z277,Z3589,Z277,Z277⟩,⟨(R (R Z1145 u88 88) u94 94),Z4751,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1943,Z5421,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z6651 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3799,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R (R Z4906 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2181,Z5862,Z2181,Z2181⟩,⟨Z2964,Z6872,Z2964,Z2964⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4073 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1450,(R (R Z4986 u12 12) u76 76),Z1450,Z1450⟩,⟨(R u109 Z2323 109),Z6160,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3095 124),(R Z7312 u104 104),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3384,(R Z7743 u104 104),(R u65 Z125 65)⟩,⟨(R u24 Z1001 24),Z4470,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5242,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u49 Z2524 49),Z6520,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z308,Z3641,Z308,Z308⟩,⟨Z1191,Z4777,Z1191,Z1191⟩,⟨Z1975,Z5501,Z1975,Z1975⟩,⟨Z2754,(R Z6686 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,⟨(R Z1356 u94 94),(R (R Z4925 u12 12) u76 76),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u99 Z2217 99),Z6004,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u124 Z2987 124),(R Z7011 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4101 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1495 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6244,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7493 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z177,Z3460,(R Z7799 u104 104),Z177⟩,⟨Z1030,Z4599,Z1030,Z1030⟩,⟨Z1832,Z5325,Z1832,Z1832⟩,⟨(R u113 Z2555 113),Z6550,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3719,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1209 24),Z4808,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u56 Z2050 56),Z5591,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 Z2792 56),Z6765,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z554,Z3979,Z554,Z554⟩,⟨Z1388,(R (R Z4945 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2247,Z6046,Z2247,Z2247⟩,⟨(R u124 Z3028 124),(R Z7127 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z905,Z4190,Z905,Z905⟩,⟨(R u29 Z1554 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R Z6290 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3234 u64 64),(R Z7540 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3314 u120 120),Z7594,(R u65 Z25 65)⟩,⟨Z958,Z4314,Z958,Z958⟩,⟨Z1604,Z5101,Z1604,Z1604⟩,⟨(R u80 Z2471 80),(R Z6400 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩⟩,⟨⟨Z262,Z3547,(R Z7826 u64 64),Z262⟩,⟨(R u24 Z1098 24),(R (R Z4736 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u45 Z1880 45),Z5361,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z6626 u64 64) u104 104),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z380,Z3764,Z380,Z380⟩,⟨(R u93 Z1292 93),Z4857,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2164,Z5723,Z2164,Z2164⟩,⟨(R u49 Z2895 49),(R Z6847 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4055 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1415,(R (R Z4970 u12 12) u76 76),Z1415,Z1415⟩,⟨(R u45 Z2306 45),Z6128,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3083 124),(R Z7214 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨Z61,Z3341,(R Z7706 u104 104),Z61⟩,⟨Z989,Z4386,Z989,Z989⟩,⟨Z1733,Z5181,Z1733,Z1733⟩,⟨(R u113 Z2507 113),Z6440,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z287,Z3613,Z287,Z287⟩,⟨(R u24 Z1149 24),Z4755,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1948,Z5433,Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z6658,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3842,Z459,Z459⟩,⟨Z1335,(R (R Z4910 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2185,Z5962,Z2185,Z2185⟩,⟨(R Z2969 u60 60),(R Z6880 u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z776,(R (R Z4078 u12 12) u76 76),Z776,Z776⟩,⟨(R u29 Z1471 29),(R (R Z4992 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z6180,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3099 124),(R Z7319 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3417,Z7748,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1005,Z4491,Z1005,Z1005⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5298,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2528 49),Z6528,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3670,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1196 u88 88),Z4787,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5521,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2777,(R Z6700 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z3876,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨Z1364,(R (R Z4930 u12 12) u76 76),Z1364,Z1364⟩,⟨(R u99 Z2224 99),Z6012,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2991,(R Z7021 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4115 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z5015 u12 12) u76 76),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2360 109),Z6256,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3182 u64 64),Z7499,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3467,(R Z7804 u104 104),(R (R Z191 u66 66) u76 76)⟩,⟨(R Z1038 u88 88),Z4618,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1836,Z5330,Z1836,Z1836⟩,⟨Z2574,Z6560,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z342 103),Z3729,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1213 24),Z4815,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 Z2115 109),Z5610,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2827 103),(R Z6798 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z558,Z3991,Z558,Z558⟩,⟨Z1396,(R (R Z4951 u12 12) u76 76),Z1396,Z1396⟩,⟨(R (R Z2267 u12 12) u60 60),Z6062,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 Z3032 124),(R (R Z7151 u64 64) u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z920,Z4215,Z920,Z920⟩,⟨(R u29 Z1564 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z6352,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3246,(R Z7544 u104 104),Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3263,Z7553,(R u1 Z4 1)⟩,⟨Z931,Z4246,Z931,Z931⟩,⟨(R u29 Z1569 29),Z5068,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6371 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3495,(R Z7810 u104 104),(R u1 Z207 1)⟩,⟨(R u29 Z1044 29),Z4671,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1846 99),Z5340,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u49 Z2586 49),(R Z6602 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z347,Z3737,Z347,Z347⟩,⟨(R u24 Z1218 24),Z4825,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z2133 u97 97),Z5645,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u103 Z2832 103),Z6807,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z563 u76 76),Z4011,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1404,(R (R Z4956 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2273,Z6080,Z2273,Z2273⟩,⟨Z3038,Z7165,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3321,Z7612,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z968,Z4331,Z968,Z968⟩,⟨(R u80 Z1642 80),Z5133,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2492 49),(R Z6418 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z267,Z3566,Z7835,Z267⟩,⟨Z1114,(R (R Z4741 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5375,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2662 124),Z6634,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z406,Z3773,Z406,Z406⟩,⟨Z1310,Z4869,Z1310,Z1310⟩,⟨Z2174,Z5802,Z2174,Z2174⟩,⟨(R u113 Z2933 113),(R Z6861 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4063 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z4978 u12 12) u76 76),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2316 109),Z6144,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3088 124),(R Z7247 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3357,Z7725,(R u1 Z99 1)⟩,⟨(R u24 Z994 24),Z4415,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1749,Z5206,Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z6496,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z295 u66 66),Z3619,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u24 Z1158 24),Z4767,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1967,Z5457,Z1967,Z1967⟩,⟨Z2742,(R Z6670 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z477,Z3852,Z477,Z477⟩,⟨Z1343,(R (R Z4916 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2193,Z5980,Z2193,Z2193⟩,⟨(R u124 Z2976 124),(R Z6909 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4086 u12 12) u76 76),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1483 29),(R (R Z5000 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),Z6214,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3104 124),(R (R Z7376 u64 64) u104 104),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3430,(R Z7758 u64 64),(R Z163 u12 12)⟩,⟨Z1017,Z4535,Z1017,Z1017⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5314,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2548,(R Z6540 u104 104),Z2548,Z2548⟩⟩,⟨⟨Z328,Z3679,Z328,Z328⟩,⟨(R u24 Z1202 24),Z4798,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2043,Z5541,Z2043,Z2043⟩,⟨(R Z2782 u120 120),Z6713,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z530,Z3881,Z530,Z530⟩,⟨Z1376,(R (R Z4937 u12 12) u76 76),Z1376,Z1376⟩,⟨(R u99 Z2233 99),Z6022,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3016,Z7057,Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4126,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),Z6272,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3206 u94 94),(R Z7521 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3296 124),Z7559,(R u1 Z11 1)⟩,⟨Z936,Z4258,Z936,Z936⟩,⟨(R u93 Z1583 93),Z5079,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2456 u64 64),Z6380,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3501,(R (R Z7817 u64 64) u104 104),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z4702,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1853 99),Z5347,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2602 113),(R Z6610 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z357,Z3756,Z357,Z357⟩,⟨(R u24 Z1222 24),Z4837,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2151,Z5675,Z2151,Z2151⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6817 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4027,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1408,(R (R Z4961 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u124 Z2280 124),(R Z6100 u64 64),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3044,Z7177,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3327,(R Z7626 u64 64),(R u1 Z39 1)⟩,⟨Z979,Z4347,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5146,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),Z6426,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z271,Z3582,(R Z7847 u64 64),Z271⟩,⟨Z1140,(R (R Z4746 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1936,Z5417,Z1936,Z1936⟩,⟨(R u124 Z2669 124),Z6644,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,Z4903,Z1321,Z1321⟩,⟨Z2178,Z5852,Z2178,Z2178⟩,⟨Z2946,(R Z6868 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4069 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1444,(R (R Z4982 u12 12) u76 76),Z1444,Z1444⟩,⟨(R u109 Z2320 109),Z6152,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3092 124),Z7280,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3375,(R Z7731 u64 64),(R u65 Z116 65)⟩,⟨Z998,Z4447,Z998,Z998⟩,⟨(R Z1759 u97 97),Z5225,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6512,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,⟨Z1186,Z4773,Z1186,Z1186⟩,⟨(R Z1972 u104 104),Z5472,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u56 Z2750 56),Z6680,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z483 u12 12),Z3857,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1353,(R (R Z4922 u12 12) u76 76),Z1353,Z1353⟩,⟨(R Z2211 u35 35),(R Z5998 u104 104),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u124 Z2984 124),(R Z6993 u104 104),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4097 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1492 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),(R Z6232 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7394 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3455,(R Z7767 u64 64),(R Z167 u12 12)⟩,⟨Z1024,Z4583,Z1024,Z1024⟩,⟨Z1829,Z5320,Z1829,Z1829⟩,⟨(R u113 Z2552 113),Z6545,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z332,Z3712,Z332,Z332⟩,⟨(R u24 Z1206 24),Z4802,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u56 Z2047 56),Z5570,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2786 u120 120),(R Z6740 u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z537 u12 12),Z3886,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1382,(R (R Z4941 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨(R Z3023 u60 60),(R Z7099 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z894,Z4163,Z894,Z894⟩,⟨(R u29 Z1509 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),Z6280,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,Z7527,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3303 124),Z7585,(R u1 Z16 1)⟩,⟨Z953,Z4294,Z953,Z953⟩,⟨(R u93 Z1593 93),Z5088,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6392,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z249,Z3517,(R Z7822 u64 64),Z249⟩,⟨Z1091,(R (R Z4733 u12 12) u76 76),Z1091,Z1091⟩,⟨(R Z1870 u104 104),Z5353,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2612 113),(R Z6620 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3761,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1281 93),Z4849,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2158,Z5701,Z2158,Z2158⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6841,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z671,(R (R Z4050 u12 12) u76 76),Z671,Z671⟩,⟨Z1412,(R (R Z4967 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z6118,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3080 124),(R Z7207 u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,Z7691,(R u1 Z43 1)⟩,⟨Z985,Z4379,Z985,Z985⟩,⟨Z1729,Z5164,Z1729,Z1729⟩,⟨(R u49 Z2504 49),Z6434,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z281,Z3591,Z281,Z281⟩,⟨(R Z1146 u94 94),Z4752,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1945,Z5425,Z1945,Z1945⟩,⟨(R u113 Z2708 113),(R Z6652 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3800,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1328,(R (R Z4907 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2182,(R Z5950 u64 64),Z2182,Z2182⟩,⟨Z2965,(R Z6873 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4074 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u124 Z1452 124),(R (R Z4989 u12 12) u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2324 109),Z6164,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3096 124),Z7314,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3385,(R Z7745 u104 104),(R u65 Z126 65)⟩,⟨(R u24 Z1002 24),Z4474,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5257,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u49 Z2525 49),Z6522,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z314,Z3653,Z314,Z314⟩,⟨Z1192,Z4782,Z1192,Z1192⟩,⟨(R Z1976 u104 104),Z5502,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2768,(R Z6688 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z504,Z3873,Z504,Z504⟩,⟨(R Z1358 u94 94),(R (R Z4926 u12 12) u76 76),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2219,Z6006,Z2219,Z2219⟩,⟨(R u124 Z2988 124),(R Z7013 u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4102 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1496 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6250,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,Z7494,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z186,Z3462,(R Z7801 u104 104),Z186⟩,⟨Z1031,Z4603,Z1031,Z1031⟩,⟨Z1833,Z5327,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6552,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3722,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4811,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2083,Z5593,Z2083,Z2083⟩,⟨(R u56 Z2796 56),(R Z6778 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z555,Z3983,Z555,Z555⟩,⟨Z1391,(R (R Z4946 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2253,Z6048,Z2253,Z2253⟩,⟨(R u124 Z3029 124),(R Z7145 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z906,Z4199,Z906,Z906⟩,⟨(R u29 Z1555 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),(R Z6291 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3235 u64 64),(R Z7541 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R Z7596 u64 64),(R u65 Z26 65)⟩,⟨Z959,Z4318,Z959,Z959⟩,⟨Z1606,Z5109,Z1606,Z1606⟩,⟨(R u80 Z2477 80),Z6406,(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨Z263,Z3550,(R Z7829 u64 64),Z263⟩,⟨(R u24 Z1099 24),(R (R Z4737 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1894 u39 39),Z5362,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2616 113),(R (R Z6627 u64 64) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3765,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1293 93),Z4859,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2165,Z5732,Z2165,Z2165⟩,⟨(R u49 Z2907 49),(R Z6856 u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4058 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1418,(R (R Z4972 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u45 Z2312 45),Z6130,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3084 124),Z7216,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨Z88,Z3351,(R (R Z7711 u64 64) u104 104),Z88⟩,⟨(R u24 Z990 24),Z4387,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1734,Z5186,Z1734,Z1734⟩,⟨(R u113 Z2508 113),Z6444,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z288,Z3614,Z288,Z288⟩,⟨(R u24 Z1151 24),Z4756,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1950,Z5441,Z1950,Z1950⟩,⟨(R u113 Z2720 113),Z6660,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z465,Z3843,Z465,Z465⟩,⟨Z1336,(R (R Z4911 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2186,Z5966,Z2186,Z2186⟩,⟨(R Z2970 u60 60),(R Z6882 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4079 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1472 29),(R (R Z4993 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,Z6182,Z2329,Z2329⟩,⟨(R u124 Z3100 124),Z7321,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3422,Z7751,(R u99 (R u65 Z130 65) 99)⟩,⟨(R u24 Z1006 24),Z4494,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u99 Z1799 99),Z5301,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2529 49),(R Z6530 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3671,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1197 u88 88),Z4788,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5522,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2778,Z6704,Z2778,Z2778⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z3877,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨Z1366,(R (R Z4931 u12 12) u76 76),Z1366,Z1366⟩,⟨Z2225,Z6014,Z2225,Z2225⟩,⟨Z2992,Z7025,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4117 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z5016 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),(R Z6262 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3183,(R Z7500 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3488,(R Z7806 u104 104),(R (R Z193 u66 66) u76 76)⟩,⟨Z1039,Z4619,Z1039,Z1039⟩,⟨Z1837,Z5334,Z1837,Z1837⟩,⟨Z2575,Z6564,Z2575,Z2575⟩⟩,⟨⟨Z343,Z3730,Z343,Z343⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4816,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u109 Z2116 109),Z5615,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2828,Z6799,Z2828,Z2828⟩⟩,⟨⟨(R Z559 u76 76),Z3994,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1400,(R (R Z4952 u12 12) u76 76),Z1400,Z1400⟩,⟨(R (R Z2268 u12 12) u60 60),Z6064,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z3033 124),Z7153,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z922,Z4218,Z922,Z922⟩,⟨(R u29 Z1565 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z6358,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3258,(R (R Z7545 u64 64) u104 104),Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3291 124),Z7554,(R u1 Z5 1)⟩,⟨(R Z932 u66 66),Z4247,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u93 Z1580 93),Z5072,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6372 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3496,(R (R Z7811 u64 64) u104 104),(R u65 Z221 65)⟩,⟨Z1065,Z4675,Z1065,Z1065⟩,⟨(R u99 Z1847 99),Z5341,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u49 Z2588 49),(R Z6604 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z353,Z3738,Z353,Z353⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4827,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2136,Z5646,Z2136,Z2136⟩,⟨(R u103 Z2833 103),(R Z6810 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z618,Z4013,Z618,Z618⟩,⟨Z1405,(R (R Z4957 u12 12) u76 76),Z1405,Z1405⟩,⟨(R u124 Z2274 124),Z6082,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3041,(R Z7169 u64 64),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3323,(R Z7617 u64 64),(R u1 Z36 1)⟩,⟨Z969,Z4334,Z969,Z969⟩,⟨(R u80 Z1651 80),Z5136,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2493 49),(R Z6420 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z268,Z3572,(R Z7836 u64 64),Z268⟩,⟨Z1127,(R (R Z4742 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5380,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2663 124),Z6636,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3774,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,Z4874,Z1311,Z1311⟩,⟨Z2175,Z5806,Z2175,Z2175⟩,⟨(R u113 Z2934 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4065 u12 12) u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1440,(R (R Z4979 u12 12) u76 76),Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6146,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3089 124),(R Z7265 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,(R Z7726 u64 64),(R u1 Z100 1)⟩,⟨(R u24 Z995 24),Z4422,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1750,Z5211,Z1750,Z1750⟩,⟨(R u113 Z2515 113),(R Z6502 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z296 u66 66),Z3620,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1160,Z4770,Z1160,Z1160⟩,⟨Z1968,Z5459,Z1968,Z1968⟩,⟨(R u56 Z2745 56),(R Z6672 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,⟨Z1347,(R (R Z4919 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2199,Z5986,Z2199,Z2199⟩,⟨Z2978,(R Z6951 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4087 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1489 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z6216,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,(R Z7382 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z164,Z3451,Z7761,Z164⟩,⟨Z1018,Z4547,Z1018,Z1018⟩,⟨(R u99 Z1811 99),Z5316,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u113 Z2549 113),Z6541,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z329,Z3707,Z329,Z329⟩,⟨(R u24 Z1203 24),Z4799,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u56 Z2044 56),Z5549,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2783 u120 120),(R Z6723 u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z531,Z3882,Z531,Z531⟩,⟨Z1378,(R (R Z4938 u12 12) u76 76),Z1378,Z1378⟩,⟨Z2234,Z6024,Z2234,Z2234⟩,⟨Z3018,(R Z7087 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4134,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2381,Z6274,Z2381,Z2381⟩,⟨(R Z3207 u94 94),(R Z7523 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3297 124),(R Z7560 u64 64),(R u1 Z12 1)⟩,⟨Z941,Z4262,Z941,Z941⟩,⟨(R u93 Z1590 93),Z5083,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2457 u16 16),Z6382,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z233 65),Z3503,Z7818,(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),Z4707,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1854 99),Z5350,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2603 113),(R Z6612 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3758,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1254,Z4840,Z1254,Z1254⟩,⟨Z2152,Z5688,Z2152,Z2152⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6833,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4042,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1409,(R (R Z4964 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u124 Z2282 124),Z6106,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3045,Z7185,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3328,(R Z7629 u64 64),(R u1 Z40 1)⟩,⟨Z980,Z4367,Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5158,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2500 49),Z6428,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z273,Z3585,(R Z7848 u64 64),Z273⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z4749 u12 12) u76 76),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1937,Z5419,Z1937,Z1937⟩,⟨(R u124 Z2674 124),(R Z6649 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R (R Z4904 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2179,Z5855,Z2179,Z2179⟩,⟨Z2952,Z6869,Z2952,Z2952⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4070 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u124 Z1446 124),(R (R Z4984 u12 12) u76 76),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2321 109),Z6154,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3093 124),Z7285,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3380,(R Z7741 u104 104),(R u65 Z117 65)⟩,⟨Z999,Z4450,Z999,Z999⟩,⟨(R (R Z1760 u66 66) u97 97),Z5229,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2522,Z6514,Z2522,Z2522⟩⟩,⟨⟨Z302,Z3637,Z302,Z302⟩,⟨Z1187,Z4774,Z1187,Z1187⟩,⟨(R Z1973 u104 104),Z5493,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2751,Z6682,Z2751,Z2751⟩⟩,⟨⟨Z491,Z3861,Z491,Z491⟩,⟨(R Z1354 u94 94),(R (R Z4923 u12 12) u76 76),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2212,(R Z6000 u104 104),Z2212,Z2212⟩,⟨(R u124 Z2985 124),(R Z7009 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4098 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1493 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6238,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7396 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z173,Z3456,(R Z7797 u104 104),Z173⟩,⟨Z1025,Z4587,Z1025,Z1025⟩,⟨Z1830,Z5321,Z1830,Z1830⟩,⟨(R u113 Z2553 113),Z6546,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3716,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1207 24),Z4803,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2048,Z5572,Z2048,Z2048⟩,⟨Z2787,(R Z6747 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z550,(R (R Z3974 u12 12) u76 76),Z550,Z550⟩,⟨Z1383,(R (R Z4942 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2243,Z6034,Z2243,Z2243⟩,⟨(R Z3024 u60 60),Z7104,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z903,Z4183,Z903,Z903⟩,⟨(R u29 Z1510 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z6284,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3232 u64 64),(R Z7530 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3306,Z7586,(R u1 Z18 1)⟩,⟨Z954,Z4306,Z954,Z954⟩,⟨(R u93 Z1594 93),Z5091,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6396,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z256,Z3519,Z7824,Z256⟩,⟨Z1095,(R (R Z4734 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1871,Z5357,Z1871,Z1871⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6622 u104 104),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3762,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1286 93),Z4850,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,Z5715,Z2159,Z2159⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6842,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4051 u12 12) u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1413,(R (R Z4968 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z6120,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3081 124),Z7209,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3337,(R Z7696 u64 64),(R u1 Z44 1)⟩,⟨Z986,Z4382,Z986,Z986⟩,⟨Z1730,Z5176,Z1730,Z1730⟩,⟨(R u49 Z2505 49),Z6436,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z282,Z3595,Z282,Z282⟩,⟨(R (R Z1147 u88 88) u94 94),Z4753,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1946,Z5426,Z1946,Z1946⟩,⟨(R u113 Z2713 113),Z6654,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3823,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1329,(R (R Z4908 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2183,Z5954,Z2183,Z2183⟩,⟨(R Z2967 u60 60),Z6876,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4075 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u124 Z1454 124),(R (R Z4990 u12 12) u76 76),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2325 109),(R Z6168 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3097 124),Z7317,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3386,(R Z7746 u104 104),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1003,Z4478,Z1003,Z1003⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5267,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2526 49),Z6524,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z317,Z3656,Z317,Z317⟩,⟨Z1193,Z4783,Z1193,Z1193⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5508,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2769,Z6690,Z2769,Z2769⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z3874,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R Z1359 u94 94),(R (R Z4927 u12 12) u76 76),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u99 Z2220 99),Z6008,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2989,(R (R Z7015 u64 64) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4103 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1497 93),(R (R Z5012 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z6252,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),Z7495,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z3463,(R (R Z7802 u64 64) u104 104),(R (R Z188 u66 66) u76 76)⟩,⟨(R Z1036 u88 88),Z4614,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1834,Z5328,Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6554,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z340,Z3724,Z340,Z340⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4812,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u45 Z2084 45),Z5599,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2802,Z6793,Z2802,Z2802⟩⟩,⟨⟨Z556,Z3986,Z556,Z556⟩,⟨Z1394,(R (R Z4947 u12 12) u76 76),Z1394,Z1394⟩,⟨(R (R Z2265 u12 12) u60 60),Z6050,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 Z3030 124),(R Z7146 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z907,Z4206,Z907,Z907⟩,⟨(R u29 Z1556 29),(R (R Z5045 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),(R Z6292 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3237,(R Z7542 u104 104),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3318,(R Z7605 u104 104),(R u65 Z28 65)⟩,⟨Z960,Z4322,Z960,Z960⟩,⟨(R u24 Z1611 24),Z5113,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u80 Z2480 80),Z6408,(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨Z264,Z3559,(R Z7831 u64 64),Z264⟩,⟨(R u24 Z1107 24),(R (R Z4738 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5368,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z6628 u64 64) u104 104),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3767,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1299 93),Z4861,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,Z5777,Z2170,Z2170⟩,⟨(R u113 Z2921 113),(R Z6857 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z696,(R (R Z4059 u12 12) u76 76),Z696,Z696⟩,⟨Z1424,(R (R Z4973 u12 12) u76 76),Z1424,Z1424⟩,⟨(R u109 Z2313 109),Z6132,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3085 124),Z7224,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,Z7712,(R u1 Z89 1)⟩,⟨Z991,Z4394,Z991,Z991⟩,⟨Z1735,Z5192,Z1735,Z1735⟩,⟨(R u113 Z2510 113),(R Z6446 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z289,Z3615,Z289,Z289⟩,⟨(R u24 Z1152 24),Z4757,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1956,Z5449,Z1956,Z1956⟩,⟨Z2731,Z6664,Z2731,Z2731⟩⟩,⟨⟨Z466,Z3845,Z466,Z466⟩,⟨Z1337,(R (R Z4912 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2187,Z5974,Z2187,Z2187⟩,⟨(R Z2972 u60 60),(R Z6893 u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4082 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1475 29),(R (R Z4995 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2330 45),Z6184,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3101 124),(R Z7352 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨Z141,Z3424,(R Z7753 u64 64),Z141⟩,⟨(R u24 Z1007 24),Z4510,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u99 Z1800 99),Z5302,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2530 49),(R Z6532 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3672,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R Z1198 u88 88),Z4789,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5523,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2779,(R Z6706 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,⟨Z1368,(R (R Z4932 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u99 Z2229 99),Z6016,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2997,Z7029,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4118 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R Z6264 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3195,(R Z7514 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z194,Z3489,(R (R Z7807 u64 64) u104 104),Z194⟩,⟨(R Z1040 u88 88),Z4651,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1838,Z5335,Z1838,Z1838⟩,⟨(R u49 Z2576 49),(R Z6565 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3732,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1215 24),Z4817,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2121 109),Z5616,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2829 103),Z6800,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z560 u76 76),Z4002,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1401,(R (R Z4953 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2269,(R Z6070 u104 104),Z2269,Z2269⟩,⟨(R u124 Z3034 124),Z7155,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z924,Z4219,Z924,Z924⟩,⟨(R u29 Z1566 29),(R (R Z5056 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6360,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3259,Z7546,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3293,Z7555,(R u1 Z7 1)⟩,⟨(R Z933 u66 66),Z4251,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u93 Z1581 93),Z5073,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),Z6376,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3498,(R (R Z7814 u64 64) u104 104),(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),Z4687,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1848 99),Z5342,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u49 Z2590 49),(R Z6606 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z354,Z3739,Z354,Z354⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4828,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2146,Z5652,Z2146,Z2146⟩,⟨(R Z2835 u120 120),Z6811,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4015,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1406,(R (R Z4959 u12 12) u76 76),Z1406,Z1406⟩,⟨(R u124 Z2276 124),Z6084,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3042,Z7174,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3324,(R Z7622 u64 64),(R u1 Z37 1)⟩,⟨Z970,Z4335,Z970,Z970⟩,⟨(R (R Z1654 u88 88) u94 94),Z5141,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2494 49),Z6422,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z269,Z3575,Z7844,Z269⟩,⟨Z1128,(R (R Z4744 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u109 Z1917 109),Z5385,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2664,Z6638,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z414 1),Z3780,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1316,Z4887,Z1316,Z1316⟩,⟨Z2176,Z5838,Z2176,Z2176⟩,⟨(R u113 Z2939 113),Z6863,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z724,(R (R Z4066 u12 12) u76 76),Z724,Z724⟩,⟨Z1441,(R (R Z4980 u12 12) u76 76),Z1441,Z1441⟩,⟨(R u109 Z2318 109),Z6148,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3090 124),(R (R Z7271 u64 64) u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3372,(R Z7729 u64 64),(R u1 Z102 1)⟩,⟨(R u24 Z996 24),Z4430,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1752,Z5212,Z1752,Z1752⟩,⟨(R u113 Z2517 113),(R Z6504 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z298 u66 66),Z3632,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1161,Z4771,Z1161,Z1161⟩,⟨Z1969,Z5467,Z1969,Z1969⟩,⟨(R u56 Z2748 56),Z6674,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z479,Z3855,Z479,Z479⟩,⟨Z1348,(R (R Z4920 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2205,Z5988,Z2205,Z2205⟩,⟨Z2979,Z6953,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z817 80),(R (R Z4094 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1490 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2335 45),Z6224,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7387 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3452,(R Z7762 u64 64),(R Z165 u12 12)⟩,⟨Z1019,Z4551,Z1019,Z1019⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5317,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2550 113),Z6542,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3708,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1204 24),Z4800,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2045,Z5557,Z2045,Z2045⟩,⟨(R Z2784 u120 120),Z6724,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z533 u12 12),Z3883,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1380,(R (R Z4939 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u99 Z2235 99),(R Z6026 u64 64),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R Z3021 u60 60),Z7089,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4151,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),(R (R Z5027 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,Z6276,Z2382,Z2382⟩,⟨(R Z3208 u94 94),Z7524,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3300,Z7562,(R u1 Z14 1)⟩,⟨Z943,Z4266,Z943,Z943⟩,⟨(R u93 Z1591 93),Z5086,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6384,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z244,Z3505,Z7819,Z244⟩,⟨(R u93 Z1083 93),Z4730,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,Z5351,Z1858,Z1858⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z6614 u104 104),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z360,Z3759,Z360,Z360⟩,⟨(R u29 Z1255 29),Z4842,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z5697,Z2156,Z2156⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6838 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4043,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1410,(R (R Z4965 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u124 Z2285 124),Z6108,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3051,Z7186,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3329,(R Z7689 u104 104),(R u1 Z41 1)⟩,⟨Z981,Z4374,Z981,Z981⟩,⟨Z1712,Z5159,Z1712,Z1712⟩,⟨(R u49 Z2502 49),Z6430,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z276,Z3586,Z276,Z276⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4750 u12 12) u76 76),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1940,Z5420,Z1940,Z1940⟩,⟨(R Z2677 u120 120),(R Z6650 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3797,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1323,(R (R Z4905 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2180,Z5856,Z2180,Z2180⟩,⟨Z2953,Z6870,Z2953,Z2953⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4071 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u124 Z1448 124),(R (R Z4985 u12 12) u76 76),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2322 109),Z6156,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3094 124),Z7307,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3382,(R Z7742 u104 104),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1000 24),Z4467,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5237,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u49 Z2523 49),Z6516,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z305,Z3639,Z305,Z305⟩,⟨Z1190,Z4775,Z1190,Z1190⟩,⟨(R Z1974 u104 104),Z5494,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2752,Z6684,Z2752,Z2752⟩⟩,⟨⟨Z492,Z3866,Z492,Z492⟩,⟨(R Z1355 u94 94),(R (R Z4924 u12 12) u76 76),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2214 u35 35),Z6002,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u124 Z2986 124),(R Z7010 u104 104),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4099 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1494 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),Z6242,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7490,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z174,Z3458,(R Z7798 u104 104),Z174⟩,⟨Z1029,Z4595,Z1029,Z1029⟩,⟨Z1831,Z5322,Z1831,Z1831⟩,⟨(R u113 Z2554 113),Z6548,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z334,Z3718,Z334,Z334⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4806,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u56 Z2049 56),Z5575,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u56 Z2789 56),(R Z6763 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z551,(R (R Z3975 u12 12) u76 76),Z551,Z551⟩,⟨Z1386,(R (R Z4943 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2244,Z6038,Z2244,Z2244⟩,⟨(R u124 Z3026 124),(R Z7106 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z904,Z4187,Z904,Z904⟩,⟨Z1553,(R (R Z5040 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z6288,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3233 u64 64),(R Z7539 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3309 124),(R Z7587 u64 64),(R u65 Z24 65)⟩,⟨Z957,Z4310,Z957,Z957⟩,⟨(R u93 Z1595 93),Z5092,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2468 80),(R Z6398 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z261,Z3546,Z7825,Z261⟩,⟨(R u24 Z1096 24),(R (R Z4735 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z1879 45),Z5358,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2614 113),(R Z6624 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3763,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1287 93),Z4852,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2161,Z5718,Z2161,Z2161⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6846,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4054 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1414,(R (R Z4969 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u45 Z2303 45),Z6126,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3082 124),Z7211,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3339,(R Z7705 u104 104),(R u1 Z45 1)⟩,⟨Z988,Z4383,Z988,Z988⟩,⟨Z1731,Z5177,Z1731,Z1731⟩,⟨(R u113 Z2506 113),Z6438,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z283,Z3596,Z283,Z283⟩,⟨Z1148,Z4754,Z1148,Z1148⟩,⟨Z1947,Z5432,Z1947,Z1947⟩,⟨(R u113 Z2714 113),Z6656,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,⟨Z1330,(R (R Z4909 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2184,Z5958,Z2184,Z2184⟩,⟨(R Z2968 u60 60),(R Z6877 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4077 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u124 Z1457 124),(R (R Z4991 u12 12) u76 76),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2326 109),Z6170,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3098 124),Z7318,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3413,(R (R Z7747 u64 64) u104 104),(R u65 Z128 65)⟩,⟨Z1004,Z4487,Z1004,Z1004⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5279,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2527 49),Z6526,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z321,Z3665,Z321,Z321⟩,⟨(R Z1195 u88 88),Z4784,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5511,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2770,Z6694,Z2770,Z2770⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z3875,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨Z1360,(R (R Z4928 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u99 Z2223 99),Z6010,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2990,Z7019,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z4114 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u93 Z1498 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6254,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3181 u64 64),Z7498,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3465,(R Z7803 u104 104),(R (R Z189 u66 66) u76 76)⟩,⟨(R Z1037 u88 88),Z4615,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1835,Z5329,Z1835,Z1835⟩,⟨(R u113 Z2558 113),Z6556,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3726,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1212 24),Z4814,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2110 109),Z5608,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2805,Z6795,Z2805,Z2805⟩⟩,⟨⟨Z557,Z3990,Z557,Z557⟩,⟨Z1395,(R (R Z4950 u12 12) u76 76),Z1395,Z1395⟩,⟨(R (R Z2266 u12 12) u60 60),Z6058,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z3031 124),(R Z7147 u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z908,Z4211,Z908,Z908⟩,⟨(R u29 Z1557 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6350,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3242,(R Z7543 u104 104),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3319,(R Z7606 u104 104),(R u65 Z29 65)⟩,⟨Z962,Z4326,Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),Z5114,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2482 u104 104),Z6410,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z265,Z3563,(R Z7832 u64 64),Z265⟩,⟨(R u24 Z1108 24),(R (R Z4739 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1905 109),Z5371,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2628,Z6630,Z2628,Z2628⟩⟩,⟨⟨(R u80 Z390 80),Z3769,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1304,Z4866,Z1304,Z1304⟩,⟨Z2171,Z5800,Z2171,Z2171⟩,⟨(R u113 Z2927 113),(R Z6858 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4061 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z4974 u12 12) u76 76),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2314 109),(R Z6138 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3086 124),Z7225,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3353,(R Z7717 u64 64),(R u1 Z90 1)⟩,⟨Z992,Z4395,Z992,Z992⟩,⟨Z1736,Z5194,Z1736,Z1736⟩,⟨(R u113 Z2511 113),(R Z6448 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3616,Z293,Z293⟩,⟨(R u24 Z1154 24),Z4761,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1957,Z5452,Z1957,Z1957⟩,⟨Z2734,Z6666,Z2734,Z2734⟩⟩,⟨⟨Z469,Z3847,Z469,Z469⟩,⟨Z1341,(R (R Z4914 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2188,Z5976,Z2188,Z2188⟩,⟨(R u124 Z2973 124),(R Z6900 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4083 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1476 29),(R (R Z4996 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2331 45),Z6190,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3102 124),(R Z7361 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z160,Z3427,Z7756,Z160⟩,⟨(R u24 Z1008 24),Z4527,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5312,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2531 49),(R Z6537 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3675,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1199 u88 88),Z4794,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5531,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2780,(R Z6708 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z524,Z3879,Z524,Z524⟩,⟨Z1369,(R (R Z4935 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u99 Z2230 99),Z6018,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2999,(R Z7033 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4119 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z5020 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2363 109),Z6268,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3201,Z7516,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3491,(R Z7808 u104 104),(R u1 Z195 1)⟩,⟨(R Z1041 u88 88),Z4655,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1839 u35 35),Z5338,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u49 Z2577 49),(R Z6567 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3733,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4819,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u109 Z2122 109),Z5620,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2830 103),Z6804,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z561 u76 76),Z4006,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1402,(R (R Z4954 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2270,(R Z6072 u104 104),Z2270,Z2270⟩,⟨(R u124 Z3035 124),(R Z7157 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z927,Z4231,Z927,Z927⟩,⟨(R u29 Z1567 29),Z5057,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z6364,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3260,(R Z7551 u64 64),Z3260,Z3260⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42137 ok42137)
