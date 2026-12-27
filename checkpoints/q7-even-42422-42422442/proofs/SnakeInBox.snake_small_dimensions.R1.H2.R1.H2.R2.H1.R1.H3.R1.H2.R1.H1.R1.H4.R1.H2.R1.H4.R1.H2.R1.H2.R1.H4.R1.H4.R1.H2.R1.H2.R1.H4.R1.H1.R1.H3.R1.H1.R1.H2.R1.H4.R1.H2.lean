import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s13019 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 15570763880) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 62128917192777) (lf 3424565) (lf 963882476215304236)) (node (lf 12282159239) (lf 1024093) (lf 3539325) (lf 112156629106740)) (node (lf 130853696299150) (lf 59930162339885) (lf 6442975267) (lf 1080976068271931468)) (node (lf 1026932878448541828) (lf 140204444672183) (lf 100063880069136) (lf 12349472780))) (node (node (lf 4765048839) (lf 12544200349672228290580) (lf 3211591) (lf 819750793317351470)) (node (lf 1351843) (lf 1990887) (lf 10939531280) (lf 9150503894947532996662)) (node (lf 1387172460461703188) (lf 17114734831) (lf 1144026466477916236) (lf 1144031961553010774)) (node (lf 44535120437257) (lf 1121530463204868280) (lf 1080976068271767568) (lf 936849887092932622))) (node (node (lf 1006739467) (lf 1777753) (lf 3408225) (lf 1116988373153087534)) (node (lf 8486322024707295297670) (lf 15369543845) (lf 117653516083244) (lf 963882476215304256)) (node (lf 516139) (lf 1085497268139327664) (lf 136350381604984) (lf 1507355)) (node (lf 8560226109437932765320) (lf 3162371) (lf 783718698434543656) (lf 1098975077108449316))) (node (node (lf 44531361898505) (lf 16644776150) (lf 3457393) (lf 1080963973643681844)) (node (lf 7181017131) (lf 136905372803241) (lf 10939531316) (lf 131949717749824)) (node (lf 2621505) (lf 16443654372) (lf 900815587817930768) (lf 11812274184)) (node (lf 129756131049668) (lf 3490073) (lf 131948911951916) (lf 1507504)))) (node (node (node (node (lf 1335431) (lf 8560181070686570725444) (lf 1335431) (lf 1335431)) (lf 12396716465226405969936) (lf 3359035) (lf 112158508154924)) (node (lf 1543675913) (lf 8523604055) (lf 3441023) (lf 136347495694388)) (node (lf 11879694504) (lf 131957302051044) (lf 131952334995520) (lf 9150666036628746534988)) (node (lf 12027736550504384708614) (lf 9372063017957968363702) (lf 117653516058640) (lf 1441804))) (node (node (lf 13355786375) (lf 103367511432038939215151174) (lf 3457357) (lf 95663954493486)) (node (lf 92370051022980) (lf 8929278100447367282850) (lf 8322048016) (lf 1080963973644025910)) (node (lf 11437260579116744491030) (lf 17114718439) (lf 1144031961552699459) (lf 136347764326496)) (node (lf 99135754527527676485861384) (lf 1711436586065756252) (lf 117654187327504) (lf 114361021104148))) (node (node (lf 42332338626565) (lf 66526963769431) (lf 3514795) (lf 9371864819434403758126)) (node (lf 1333088032240467976) (lf 7986798631) (lf 10939760684) (lf 112158508154944)) (node (lf 11585104751532353863706) (lf 16577880275) (lf 95660598984720) (lf 96766150148104)) (node (lf 13758980235) (lf 3449251) (lf 92365419708456) (lf 114360215797796))) (node (node (lf 1225023080250834952) (lf 761931) (lf 3277175) (lf 112155286831156)) (node (lf 59926403915789) (lf 16040960235) (lf 139648916504628) (lf 8855355999663247949896)) (node (lf 680003) (lf 69827109511255) (lf 1116988373152940048) (lf 7305793433487435923464)) (node (lf 16040648847) (lf 3309863) (lf 100062001020972) (lf 1107999869354557520)))) (node (node (node (node (lf 2483200005) (lf 134154378182736) (lf 2483200005) (lf 2483200005)) (lf 131955422757064) (lf 3408193) (lf 131948912312364)) (node (lf 153937533648916) (lf 1585320401457348688) (lf 10939105296) (lf 1144046255204073524)) (node (lf 7717953587) (lf 69826572574767) (lf 8322023459) (lf 9372062994310682837068)) (node (lf 1646665) (lf 66528440393817) (lf 8322023440) (lf 792723703900438542))) (node (node (lf 13356032135) (lf 135804250415255) (lf 3391829) (lf 1144009971319865390)) (node (lf 1368103) (lf 7852630117) (lf 918826693899681832) (lf 9372026953419035902006)) (node (lf 101167352037526) (lf 62129856946257) (lf 10939760736) (lf 1144050653250683000)) (node (lf 128106595147913) (lf 14093884496544902529086) (lf 131948912312336) (lf 1441812))) (node (node (lf 1215997189164187654) (lf 8120967257) (lf 3260771) (lf 1116988373153349678)) (node (lf 101716705222823) (lf 16040911015) (lf 95668451377198) (lf 1117010363385823296)) (node (lf 4228309039) (lf 68727597867061) (lf 117653515894800) (lf 96766150213640)) (node (lf 59928551661581) (lf 3244303) (lf 95661001654316) (lf 11812519974))) (node (node (lf 172051) (lf 778267) (lf 3539321) (lf 136347495432244)) (node (lf 1433647) (lf 68726792478765) (lf 100066497658934) (lf 1117002666804510792)) (node (lf 1728707) (lf 69826975260727) (lf 6442876944) (lf 8560181037701221892104)) (node (lf 130855843971214) (lf 3391789) (lf 112155286831148) (lf 15839133804)))) (node (node (node (lf 13221798021) (lf 16309215443) (lf 3522881) (lf 1144046255204073516)) (node (lf 1237135) (lf 1892581) (lf 4496818192) (lf 100062001102902)) (node (lf 64324987412501) (lf 140203907735787) (lf 1117002669690388552) (lf 1144031961552781398)) (node (lf 57729796874311) (lf 1121531563521933528) (lf 1117002666804314128) (lf 936845489046421518))) (node (node (lf 92368171745412) (lf 1108004270019068102) (lf 3490135) (lf 9371765740242601426990)) (node (lf 100617059377319) (lf 15906676933) (lf 10939170860) (lf 109957605818432)) (node (lf 136901614297257) (lf 1085498367919587536) (lf 1117024657037197379) (lf 10066550806)) (node (lf 119311039013001) (lf 17114775790) (lf 1144046255204073488) (lf 11812388886))) (node (node (lf 1171591) (lf 6510288969) (lf 3211625) (lf 1116988373421981742)) (node (lf 6789194545579406164104) (lf 108807751488355205487820872) (lf 10939269172) (lf 136347495694400)) (node (lf 21475369022) (lf 8389566517) (lf 139646432804880) (lf 91268592222216)) (node (lf 100344827939109294114897932) (lf 3522833) (lf 95665833492524) (lf 107764488994884))) (node (node (lf 5838659603) (lf 1720522) (lf 3416479) (lf 1080973869248479284)) (node (lf 11142328850567594852366) (lf 68727060930605) (lf 109955995164736) (lf 1117002667073142856)) (node (lf 125907840344261) (lf 140204444672243) (lf 139646432870416) (lf 101164599328780)) (node (lf 44535388905489) (lf 3359023) (lf 136347495432236) (lf 13154844740))))) (node (node (node (node (node (lf 1106053) (lf 16376070260) (lf 1106053) (lf 1106053)) (lf 53331750363153) (lf 3506485) (lf 112156629106732)) (node (lf 14429642887) (lf 8389369933) (lf 3359103) (lf 1117004865827602484)) (node (lf 1071953480082833550) (lf 68726792233005) (lf 10939531328) (lf 1117004865827766348)) (node (lf 1630279) (lf 136905775440055) (lf 1144014369366392848) (lf 114361021104140))) (node (node (lf 9597689991) (lf 12544308438262711205908) (lf 3293511) (lf 95661807009838)) (node (lf 1368227) (lf 1990891) (lf 136350381572112) (lf 918834387863830582)) (node (lf 1499191) (lf 140203907735727) (lf 117654187327555) (lf 1117024657037197408)) (node (lf 57729259970569) (lf 1024123) (lf 1117004865827602448) (lf 12349194254))) (node (node (lf 2885804043) (lf 6510288983) (lf 3440993) (lf 95665833639982)) (node (lf 1384489) (lf 7047274567) (lf 6442999852) (lf 112156629106752)) (node (lf 516123) (lf 7986913395) (lf 1144050653250650179) (lf 891820483057057819)) (node (lf 8560262142083443769480) (lf 3293443) (lf 92365419610152) (lf 11812503588))) (node (node (lf 44531361882121) (lf 136354006221000) (lf 3482023) (lf 100063880069172)) (node (lf 24741897609229) (lf 132506789159081) (lf 6442999860) (lf 1144046255204073536)) (node (lf 565315) (lf 16645005540) (lf 918829986595848208) (lf 936849886690279432)) (node (lf 129756332400836) (lf 3326245) (lf 136347495333932) (lf 13154779204)))) (node (node (node (node (lf 7158066364012550996100) (lf 8560226106682844512324) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 14027432137) (lf 3391803) (lf 1144026463994478636)) (node (lf 5972877333) (lf 12986944728738600517712) (lf 3473791) (lf 8322285620)) (node (lf 16107577518) (lf 131957302051020) (lf 131948912074816) (lf 1080976069077368908)) (node (lf 14430052551) (lf 9372063017957968232630) (lf 6442975248) (lf 114361557975052))) (node (node (lf 11208351879) (lf 103366625961301253300994070) (lf 3490125) (lf 1080959575597154350)) (node (lf 125355601207458) (lf 7315726437) (lf 139648916504592) (lf 1116992771199860790)) (node (lf 11437512784544503578646) (lf 17114718383) (lf 131948912312355) (lf 1144050653250650208)) (node (lf 119310502125765) (lf 1711436586065690716) (lf 1080981565829988368) (lf 118759067680788))) (node (node (lf 42334217707533) (lf 6510288983) (lf 3539297) (lf 8855401021365870575662)) (node (lf 1333122667058069512) (lf 6912794663) (lf 139648916504620) (lf 1144026463994478656)) (node (lf 4362592311) (lf 2007157) (lf 4295327760) (lf 101164196659208)) (node (lf 1663115) (lf 3482023) (lf 92367298756648) (lf 134151425392676))) (node (node (lf 1543675923) (lf 761883) (lf 3408249) (lf 117653516058676)) (node (lf 1351104630041640972) (lf 1941613) (lf 139646432993332) (lf 9150503904843137646664)) (node (lf 1614019) (lf 69827109511223) (lf 95665833492496) (lf 7674728314962298044424)) (node (lf 130855844004038) (lf 3326247) (lf 1116992771199516716) (lf 13960085584)))) (node (node (node (node (lf 4630814725) (lf 134154915053656) (lf 4630814725) (lf 4630814725)) (lf 1728595) (lf 3440961) (lf 136347495694380)) (node (lf 153937533648904) (lf 1585320401457315920) (lf 10939170832) (lf 136347764326452)) (node (lf 3691405331) (lf 69826438324271) (lf 10939760704) (lf 1144026463994871884)) (node (lf 44535120453701) (lf 1693419988264583256) (lf 139646432968720) (lf 792724803412082702))) (node (node (lf 1122313) (lf 135804116164807) (lf 3424597) (lf 819750793988456494)) (node (lf 30239724216359) (lf 7852564517) (lf 92369916264488) (lf 1144014369366966326)) (node (lf 135252279746710) (lf 1657386792662171728) (lf 8322285635) (lf 882780298318929928)) (node (lf 114912455598217) (lf 14093884496544902398014) (lf 8322285584) (lf 828753600967917590))) (node (node (lf 1171595) (lf 794713) (lf 3309923) (lf 95665833902126)) (node (lf 101716705222793) (lf 16577781959) (lf 95665833664558) (lf 117656066375744)) (node (lf 8523341879) (lf 8121131061) (lf 131948911886352) (lf 101164196724744)) (node (lf 100344827939109294114947140) (lf 3408145) (lf 95661806960684) (lf 12349390886))) (node (node (lf 434197) (lf 614427) (lf 3187075) (lf 8322023476)) (node (lf 61026049777679) (lf 59930564993069) (lf 1080963973643788342) (lf 109959485063240)) (node (lf 1613893) (lf 69826975162455) (lf 131948911951888) (lf 8560226073697495678984)) (node (lf 130855441318030) (lf 3457325) (lf 117653516058668) (lf 15973351534)))) (node (node (node (lf 1543626759) (lf 14430134419) (lf 3547567) (lf 136347764326444)) (node (lf 1228942) (lf 1925349) (lf 117653515821072) (lf 100063880151094)) (node (lf 64324987297813) (lf 16175194347) (lf 1080976071694614604) (lf 1080981566635507798)) (node (lf 44535120453641) (lf 1121531563521933496) (lf 109959484866576) (lf 1044931880103510030))) (node (node (lf 109960357789828) (lf 972895731106496662) (lf 3391835) (lf 918829986595995694)) (node (lf 6715398561535624495238) (lf 15906676901) (lf 4295327779) (lf 1117002666804314176)) (node (lf 12416630952) (lf 1085498367919587504) (lf 131952335093872) (lf 96768029392923)) (node (lf 128107132035209) (lf 17114775790) (lf 136347764326416) (lf 134150485868566))) (node (node (lf 1433743) (lf 8120967257) (lf 3244399) (lf 1144009971320455214)) (node (lf 8560118009301034123428) (lf 108807751488355205487820840) (lf 4496818228) (lf 8322285632)) (node (lf 21475369022) (lf 7852564533) (lf 95661001654288) (lf 101166882029576)) (node (lf 1062963875027697860) (lf 3391763) (lf 1144009971319816236) (lf 108864000622662))) (node (node (lf 5838659591) (lf 794717) (lf 3441021) (lf 1117002666804314164)) (node (lf 97318524477583) (lf 62129722466349) (lf 112155286831139) (lf 1144024264971616328)) (node (lf 112713432342661) (lf 136905775538391) (lf 100059853537296) (lf 11811323916)) (node (lf 62128917192781) (lf 3440943) (lf 8322023468) (lf 1044949475108126800))))) (node (node (node (node (node (lf 1204357) (lf 16510287990) (lf 1204357) (lf 1204357)) (lf 62127843385361) (lf 3359031) (lf 1080976068271767596)) (node (lf 14429905047) (lf 6510338135) (lf 3383707) (lf 117654187327540)) (node (lf 130853629116558) (lf 132507057873101) (lf 6442999872) (lf 112158508318796)) (node (lf 12027736542807803314182) (lf 136905775308983) (lf 109955995140112) (lf 127555160834060))) (node (node (lf 10134560903) (lf 1761367) (lf 3457353) (lf 900815587817979950)) (node (lf 29140078370853) (lf 1925283) (lf 136347495456784) (lf 9371864823832450269238)) (node (lf 65424633258023) (lf 16175194287) (lf 1080981565829988419) (lf 131949717749856)) (node (lf 57729796874249) (lf 1040507) (lf 112158508154896) (lf 96767089754132))) (node (node (lf 42332338626571) (lf 5973401673) (lf 3473761) (lf 1144009971319963694)) (node (lf 22542605918217) (lf 7986864231) (lf 131952334995500) (lf 1080976068271767616)) (node (lf 1007679) (lf 16577896691) (lf 139648916504700) (lf 972885277557686299)) (node (lf 1663051) (lf 3350935) (lf 819747497601056808) (lf 1044936279626416164))) (node (node (lf 1225023080250851340) (lf 16644776136) (lf 3228023) (lf 1144014369366392884)) (node (lf 59926403964965) (lf 136904835670185) (lf 131952334995508) (lf 136347764326464)) (node (lf 581699) (lf 2023543) (lf 963865983540641808) (lf 972878683709308936)) (node (lf 16040730827) (lf 3211559) (lf 139646432870444) (lf 13288996934)))) (node (node (node (node (lf 2483134469) (lf 8560226107782356140102) (lf 2483134469) (lf 2483134469)) (lf 16174948557) (lf 3350935) (lf 117654187327532)) (node (lf 5972877321) (lf 12986944728738600517712) (lf 3506559) (lf 139646433230900)) (node (lf 16107577512) (lf 131957302001868) (lf 136350381572160) (lf 9372026965513663807564)) (node (lf 15503909063) (lf 9372063017957162926262) (lf 131948912050192) (lf 1507340))) (node (node (lf 13355835527) (lf 103367511432038939215151126) (lf 3539277) (lf 1116988373152989230)) (node (lf 1026913085091496068) (lf 7047258181) (lf 92369915838504) (lf 100063880413238)) (node (lf 101717107859607) (lf 9372026984762366017710) (lf 131948912312387) (lf 139646433460320)) (node (lf 110514274869385) (lf 14020088513050675347548) (lf 117656066375696) (lf 129754184122388))) (node (node (lf 1171471) (lf 8120901719) (lf 3162467) (lf 9150548926545760272430)) (node (lf 97318121824421) (lf 16577847527) (lf 95668450885678) (lf 117654187327552)) (node (lf 4362592303) (lf 68727329415221) (lf 109955994976272) (lf 792711608869699592)) (node (lf 1679437) (lf 3514795) (lf 92367299018792) (lf 101166882275366))) (node (node (lf 82814444134824463330082835) (lf 778323) (lf 3424633) (lf 6442975284)) (node (lf 1351139264859291684) (lf 68727060930667) (lf 100066497396790) (lf 918844283468480584)) (node (lf 1630403) (lf 66528440148023) (lf 1144009971319816208) (lf 8560172030501967134728)) (node (lf 114362766901390) (lf 3457321) (lf 1144014369366392876) (lf 14496956504)))) (node (node (node (node (lf 11074084997) (lf 134155988795496) (lf 11074084997) (lf 11074084997)) (lf 712787) (lf 3473729) (lf 8322285612)) (node (lf 153937533632520) (lf 1585320401323098192) (lf 100066497314832) (lf 900819985864589366)) (node (lf 29140480991253) (lf 69826438291503) (lf 8322048064) (lf 1117010363385905238)) (node (lf 57729259987013) (lf 1693419988264484952) (lf 918844280247222288) (lf 101166882078734))) (node (node (lf 2751602697) (lf 135804116164759) (lf 3359063) (lf 7896026214343152943150)) (node (lf 88859811120685952419553314) (lf 6778560549) (lf 1080956280485314600) (lf 918844280247222336)) (node (lf 1107986675685179542) (lf 132507192107185) (lf 139648916504672) (lf 891787497707888648)) (node (lf 119310502109321) (lf 14093884496544365527102) (lf 1117024657037197328) (lf 936845489583292438))) (node (node (lf 11745222795) (lf 729161) (lf 3342691) (lf 1144009971320225838)) (node (lf 128105521225897) (lf 15503777959) (lf 1144009973803499566) (lf 1144031961552699456)) (node (lf 8523341871) (lf 8389566565) (lf 136347495268368) (lf 792716006916276232)) (node (lf 100344827885064449117683724) (lf 3457297) (lf 918829986595848236) (lf 127554489745446))) (node (node (lf 1237015) (lf 104576584825608356753915930) (lf 3219847) (lf 139646432968756)) (node (lf 11142112669538808283150) (lf 68727060930661) (lf 100066497888310) (lf 1144024264971386952)) (node (lf 5167980613) (lf 69826975031351) (lf 136347495333904) (lf 134149546344456)) (node (lf 1712209) (lf 3506477) (lf 6442975276) (lf 16376004724)))) (node (node (node (lf 2617368583) (lf 5973254165) (lf 3195205) (lf 1144050653250650156)) (node (lf 303139) (lf 1990885) (lf 117658683621392) (lf 7527172402059630149686)) (node (lf 1387137825643986964) (lf 140203907735783) (lf 1117004868713644108) (lf 9372026971011221946454)) (node (lf 57729259986953) (lf 9187586568371679461560) (lf 1144024264971190288) (lf 1107982274886811662))) (node (node (lf 109962438189190) (lf 1108004270018969750) (lf 3318163) (lf 963865983540789294)) (node (lf 8486322024707362447522) (lf 16443547845) (lf 10939269164) (lf 109959484866624)) (node (lf 16644513974) (lf 1085498367919390896) (lf 131949717749827) (lf 96768030105636)) (node (lf 128107668906121) (lf 2089206) (lf 139646433460240) (lf 101166882258980))) (node (node (lf 9346855575561) (lf 136903762043081) (lf 3285391) (lf 900819985864507444)) (node (lf 8560118009301034123400) (lf 108807456308923179341512744) (lf 112161125400628) (lf 139646433230912)) (node (lf 21475369022) (lf 136355885498596) (lf 819750793317302288) (lf 936845488643768328)) (node (lf 114362968260804) (lf 3375385) (lf 4295393324) (lf 114361558761552))) (node (node (lf 5838921751) (lf 6510321741) (lf 3473789) (lf 109959484866612)) (node (lf 131403384938639) (lf 68726792429645) (lf 112161125400640) (lf 8855401037858544992332)) (node (lf 125907840311429) (lf 136905775538359) (lf 900819985864507408) (lf 96768029392908)) (node (lf 53331750395921) (lf 3457327) (lf 139646432968748) (lf 13960151120))))) (node (node (node (node (node (lf 1335429) (lf 7674737355146901635140) (lf 1335429) (lf 1335429)) (lf 62128917192721) (lf 3424567) (lf 1117004865827602476)) (node (lf 963870385950048390) (lf 8523620447) (lf 3408255) (lf 131948912312372)) (node (lf 132503030849705) (lf 132507057823949) (lf 13087014976) (lf 1144026463994642508)) (node (lf 98531217821732469624815622) (lf 140204310192311) (lf 112155286831120) (lf 134152230699020))) (node (node (lf 11208302727) (lf 65426780905495) (lf 3391821) (lf 918829986595897390)) (node (lf 88255274414894044026257412) (lf 1990819) (lf 10939760656) (lf 963870382258569270)) (node (lf 65424633159703) (lf 17114718443) (lf 117656066375747) (lf 1144046255204073568)) (node (lf 99135164195684672269221896) (lf 1711436586065756268) (lf 1144026463994478608) (lf 96768029392916))) (node (node (lf 24740152582149) (lf 729175) (lf 3490145) (lf 918829989817319470)) (node (lf 57727112241189) (lf 7449927719) (lf 136350381572140) (lf 1117004865827602496)) (node (lf 417835) (lf 16443662547) (lf 139646433460291) (lf 972886377069330459)) (node (lf 1679563) (lf 3416479) (lf 918826688061112360) (lf 12349374500))) (node (node (lf 1225023080250851336) (lf 778333) (lf 3252619) (lf 109955995140148)) (node (lf 59926403964941) (lf 7449976939) (lf 10939760692) (lf 139646433460288)) (node (lf 614467) (lf 69827109511271) (lf 1080959575597105168) (lf 12349145096)) (node (lf 16040730767) (lf 3227943) (lf 100059853537324) (lf 1044949474571255888)))) (node (node (node (node (lf 4630618117) (lf 134153707094086) (lf 4630618117) (lf 4630618117)) (lf 16174948553) (lf 3375425) (lf 1144031961552699436)) (node (lf 5972860937) (lf 1585320401457348696) (lf 92369915805712) (lf 131949717749812)) (node (lf 3691421747) (lf 1957999) (lf 136347495456832) (lf 1117004866096398412)) (node (lf 8486466154191170060422) (lf 2039929) (lf 136347495432208) (lf 16375513100))) (node (node (lf 13355901063) (lf 103367511432038939215052822) (lf 3211601) (lf 95665833541678)) (node (lf 125355399856260) (lf 7047258149) (lf 92369916002344) (lf 1144014369366736950)) (node (lf 135802102669463) (lf 1974385) (lf 136350381572192) (lf 1144046255204171888)) (node (lf 119310502125705) (lf 2089087) (lf 1144031961552699408) (lf 134152230699028))) (node (node (lf 25839664226311) (lf 6510288969) (lf 3195235) (lf 9371909855430677545006)) (node (lf 101716168335525) (lf 16040911047) (lf 95668451147822) (lf 1080981565829988416)) (node (lf 8523358271) (lf 8389599349) (lf 112155286667280) (lf 828740405888663560)) (node (lf 44535388872717) (lf 3547567) (lf 1144006672785342504) (lf 936845490657034278))) (node (node (lf 14094090387) (lf 778315) (lf 3449251) (lf 131948912050228)) (node (lf 1351139264859291660) (lf 68726792478797) (lf 100062001020963) (lf 9371864833728054919240)) (node (lf 1663171) (lf 69826975260759) (lf 4295393296) (lf 7674737322161552801800)) (node (lf 130855844003982) (lf 3375405) (lf 109955995140140) (lf 1099008063262589036)))) (node (node (node (lf 13221568645) (lf 679955) (lf 3506497) (lf 139646433230892)) (node (lf 221203) (lf 106994141370981130044981282) (lf 10939269136) (lf 918834384642506806)) (node (lf 64324987412517) (lf 13503521126143666995246) (lf 139648916504640) (lf 117656066457686)) (node (lf 40136939708425) (lf 136905775325369) (lf 1080973869248479248) (lf 882802293517877262))) (node (node (lf 4899086345) (lf 135804116066455) (lf 3424599) (lf 819750796135940142)) (node (lf 88859811120682653817520134) (lf 16443613413) (lf 92369916493864) (lf 963880277192015936)) (node (lf 135252212498582) (lf 132507191877809) (lf 1117024659922944112) (lf 972852292208517128)) (node (lf 128106595131529) (lf 115457101795695841518534718) (lf 131949717749776) (lf 972874286602321942))) (node (node (lf 11745222791) (lf 991321) (lf 3178857) (lf 1080959576402952238)) (node (lf 128105521160329) (lf 1908841) (lf 100066497314868) (lf 131948912312384)) (node (lf 21475369022) (lf 68727329300533) (lf 8321859600) (lf 828753600028393480)) (node (lf 100344827939109294114947084) (lf 3490065) (lf 95663954444332) (lf 134151559610406))) (node (node (lf 3691175955) (lf 1728715) (lf 3391869) (lf 109957605818420)) (node (lf 11142328850567594852390) (lf 68727060930637) (lf 1144014371850010678) (lf 1080973870054113352)) (node (lf 97926681079912863791333380) (lf 113038991888536552793096246) (lf 8321925136) (lf 96766552817676)) (node (lf 53331750395977) (lf 3522861) (lf 131948912050220) (lf 16510222454)))) (node (node (node (lf 4764917767) (lf 12544308438262711205956) (lf 3162439) (lf 139646433460268)) (node (lf 319523) (lf 1876131) (lf 117653516083216) (lf 918834385984782390)) (node (lf 1387172460461703204) (lf 16175194343) (lf 112161125793868) (lf 1117010363654537302)) (node (lf 57729796874309) (lf 1121531562716496056) (lf 963882476215304208) (lf 11812323342))) (node (node (lf 109962438189188) (lf 1108003719927611542) (lf 3375457) (lf 95663954591790)) (node (lf 8486285992611741450374) (lf 16443547813) (lf 4496818220) (lf 1144024264971190336)) (node (lf 16644513960) (lf 1085498367650955440) (lf 1144046257687216240) (lf 1441819)) (node (lf 8560262142083443769540) (lf 2089198) (lf 92363272060968) (lf 1062946280089419812))) (node (node (lf 44531361898509) (lf 14564376776) (lf 3408241) (lf 100062001020980)) (node (lf 3154485291) (lf 136905372803273) (lf 6442876963) (lf 1117024657037197376)) (node (lf 21475369022) (lf 16645005554) (lf 95661806960656) (lf 972874285662797832)) (node (lf 129756332400842) (lf 3424537) (lf 6442876972) (lf 118759605272664))) (node (node (lf 14429642899) (lf 8389402717) (lf 3506557) (lf 1144024264971190324)) (node (lf 96768768655502) (lf 68726792429613) (lf 117653516083264) (lf 9371909871923351961676)) (node (lf 1026930679425286276) (lf 140204444672215) (lf 918834384642424848) (lf 96768163627020)) (node (lf 62127843418129) (lf 3391797) (lf 1144024264971190316) (lf 14497022040))))))
set_option maxRecDepth 524288 in
private def p13019 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11b201fc175083e00fa138c27101ed08ce03283cd07e90166170810880a70164029405788da071c02c823280ab015c02a4821869e095c410405380a6002a447c3e1082d223617c860287770dfc1dd488b879a105a443c14d110d22261eb8468910f052c31b48858046026a441c4690e452206413810a90630c0c418487f87020ef243ec5df10ef0be443b4481909220fc2408141083121ee13b81da90a70bdc429487987060eaa43bc28107550e0e24083cf02c10df61be8383055120c602580ee88eb0c6c18f82a88603012c1804177840a05da231c3a508e90fa60aa8830812f071c1f4406d812e01b2215c15308c502b6140842a80330064056487584fa07ec14844638512118a439c37d07062172438c289029e0da408042f385f60bca437c05b013508ce0f5827905a608cc0b6486d850e0a3a1f4c3e903b921ae042809a84e3120c1da83b104e20494204486984960a4a433c28f10cb0f8c1d9486383aa0a42430c321077d0de610681de863b0efc1de831d06f120a6105830a85ab20a41d5403180620b521d6c073075920ae415830890bf093c128859890bb0c1418382a8901b09fc40e4449841e062c02d8448880f052c094808382b6101c209407f80fe020c005444d850e116c1f1828e860300d403442f386020bcc226480b850a0a1c36a445b82a6116a3b9c29300ca0f661ec844a88db0834211419790161dcc0cb880c875b0a041ac83ad08da216a226c44d05b9216e10a8247044521661bf83bc90af0dfc1af447386fe20ba213c27d08e6109a09ac0b90269215619183be8203056414a83b281a304040688104886709fc20d40bb81be20fa015c02b01750a8e219847a85430a84151485385060eaa428c7c30fe202ae15d80aa909f012c0eb484d84ce0eaa22dc28708b5212e1818283075921261418426908f0c3c1da44338866088a409c29d102511e614484789073053c1d9442b86b20ea2116c42b045920c618883b490470f5c1d44821850210e61c98439075120760ac881d0755100620083a8817b0b4405e448589060ed2238c3cf08e111e61b483b288e711fc212828a88031004090446985020d3c1d4446386ea0eca22ec15308b70dac1d94439879211ea215c43909190afe15f80aa883b11f420681d682ef07fc0bb40fd805603f21f7c40907de03ba0bbc41d02ed0f4615e816a85ab0b5405f418787a2061a160c1b9000502b616080ac8153005405440fd81fa10aa0c7c28f031e110222ac27703dd114e41182d888a3071c0ed443d88260582007c00f0879112619281f0888f071c0ee43e98572077a0c0c18100430fa4010443d839e20e221dc27703d910ae16880be862f116c18b403d874600f2214c023108d109e1d18830875b0e8c1d640a7813a029a0c3c165030d02d604f80b487630e941d843b7874a0eda1d9c3a50765106e1d1882087530e8c1d4418982ca06221d5c3a307550ed61d283b487b3106c1ec44258892111a20fc44908550f8622483e0830b10f40c2440d88c610a2205c46308490fb623183ec87ab118c1ea418f88f2063a0a4c479029101b623c806c880b11e421343db890a10121e1c45d08d100062398000852f115414b43c188a60a5a13ac451052d063e21d82748293102c0a4406d87b601b2000c3c1000106161e180008043008420f41818042061205fc0a3017d02f605180bc815f028405740ab814202aa056c0a1015902ee05180ba82d705ac0c0416d82da063a054c0a1015100be169802e818300c406043eb881a0faa423c0d30071077e0e381de908b021c002803890831104218c479086102de04f80b680ab0154005482f86560eea11bc3eb052e103422a402f82da00bc11b818e88eb0a1c4174467838e09e222dc46708b5102624284090291107620e847500422102421c2770471108e0e381ee87d30fa4211437986f20aa2227c475089e0a5a420c4210309107e04f82cb016d0fa621e83e885470a8c19643d1883e115a0bfc16d035a05fa1b1c46707a10d7e19083b8861b0e041dd430b838e07b214ec363053a0d7a14dc30d05360c2a41fc3a30506012c418830301de0fce23e846307e50fde20d83f6907b037c07c438d85320a6c196438b87160a841c6446f82561224203c46f080d06161658165030920ee0b28021030d11de10f846d88f610ce237843288bf0e8c22f417f802e05fa1a4c2a9069209e21e3c477078e110414743c9879211b20bbc16302ed107e239841e874f0e8c1d3483982c60ab40cf8176868f0d1c13c483783b20a3a41ac387077920ce0a6815c90630c0c1d54269852207660ae81d5888e112420b403f83aa09a40ec403d85060bdc22f4003807e000c01e482f85220ed41f1c483087d0f7e23783de878b0f141f1482d80b60402415c2a306b920a64128290904f0cac1df40c181460b540604435890a10d21f8c47907e1209640c84408873112421c4437879210da411c41d08ea1162410c35107511186174830888031004237847a87970f2c23043ff8296206a1ebc81d02b10f361e683d682e311e41ff416f82de05c413c481f87460d440ac83a7103b2064208481b821e04aa20cc159079f0f3c20c43fd88c60ff21fcc48507f1117e19983ab08be206623c847689071214241444d852e115c239844c902f057414ac483090a103a149c29504ce0a4a0afc14b02bd) (ReplayFast.packedGroup 6 0x58404fc4111032041a021c05900e204e400ec09f02c2103c20884831032007434585df05f22134021401d82c2104440c840f090602e43e98123029e010c1338289003a02d638b8051810a21ba00ec01d0755010e05c814f10720ed41b2830f026a0264082401d81e2120c09880b507ce0d8c3a083a505ea0bb417c84c300b604543d18111003a01440218408813f02e43e98123029e0e94343872502b6103c2088483026203c405a83e5103205c4296809f0e8218440ed83a706ae0d3407680e10229076e17f82f101ca113a098c2c705920ec208ac09f046e02d2072c111069a0394204407180b205842088819022a0164038810b02c2103c2088819020e045e18887f3065a1fc408b82f9015a177a08bc3a50d5a185406f8270822b18a40568652820f1a1c081c0ad0e4901c609c810b0fc1016602c80710d321b7436c836b0cda1b6c1a8813d100a200c1c483450d4d01c61c680cd00e1035e1b28398819b041c4164071871a19b436d80590d32043c36e8071061e107c36680d7019a18fc28185070bea037c081831f038e217410c8278820717d433686db022a1b0a066c38d0cda016434c810f0dba0b840a980cd0681036e1bd82190471035e33686db0c7e0cd419b85f501be04540ef86c280e318fc336810f02a617d406f80cd022a1b0c170833905d619b408785030a0e0c1418381c703d601c41d686cd01ae06341cc834710b9033631f85f501be0e9406640d78cda0d6403982cd022d03360fa820d0d860a0c181827280e30b4c1a44059871a016403880af8172041c0814071815e036c36d80cd05c6035c03840cd8cda1b641a880cc81bb0d941c940cd8c7e140c28385f501be20fc3fa86c3041a0de419f83070199036e33686d90dba1b6c1a885f50c7e037c41f86c3038e0834281850706f20bac19a83a703d611ec1e48369031a21741a38774815f19b436c86db06a20a744014059871a016400ac2e10272041c05c80dd01b6005405782bb067501661c680590db6076c361863f0bea037c09841db8cda076c3bb40598db617d431f80df02621b0c336805903b70bac09c843b111904c6336811586b20fca058c1f900d101661c6866d02720b841068059016204541cd8385111904562818507022903de039885a81630e342fa82f105fe18fc38c813905c21b741d281db07360e841b2838504821b3414480b1067a0c3c1db84870e821182058c6cd051218fc2fa80df02720b8409185050a0219b4197833d061e02c41db81310912122c03a83df086e0ff4049822f01ee00dc0c041db871a140c283833d066e04560ed80cd838e0d1c23a40b18512044409c838f0162033407b83fb07fa0f7c24583b706ca0dcc099839f089e01d4120845901220b6c08a87c486770c9419d446181be05221f0c351074d0b361f0812083df1bc40f74273809609ca08bc24104ba0b3404a40ed87e2052408b80ec865b1184174832c8eeb1fd43c7880301a61dd41668063041620420f3c1e710d50da61b486d8871b0e3436d866d1132224c34c489990de1b6c36b85f505f219b4042888d875a1b321c6c5f50db61b5c36e863f02160e32195c32b05ee2232195c32b0c21224e087840088df053c44d441f82a6107c1ba807d08dd101e087840685cb0b9406c440186b20a04039840081ff043c07f474d815a1ab220fc2890e990da620f86cd06d20e4a415c34103ce0cea3fbc0a10146036a3d0c1e701350a8634686290d0e0c4432f86890fe60dac150432d85320cb2201c07d080501de39280770e2d1946328872306221fca150c2a10fed1e2e0a5814f0d5d1d8e073840887130d141c44719829a055436e411f8622120c1fc807701f2224c34240e581ca047a07fc3db10de016c03a80ff016204a2201c15306ea11bc21543e187c2100a15bc2b710551c0617c88508107020c1ff46a785320d721b6c36d0d4e1aba1b6c7010e560db438c470186d60dd438a405d8f161d8c02e87a08de307cc0c5821087170e2c402461384aa095c378460d8bea184c30b88710c190cae181870081a30c3c068402f80b621bc0e3832b105e07bc44c820b005d03060c580c08207016c19281029137205c1da474d86ea0eda3a4c7490e9a0174030878291270134435405780ae0ee2442c0030ec1107e36c824d0d990fbe10d827885cb0b9401d422d85120dd42158247042a01f4116438d86220fbc1c687f287eb09943ff43ef85f20c443f884610fe5076e0e381da84e703bc1f783f504e6107c0eb427182aa0fe4138484b829e0572011c02300710cf61068059867a016419c43f390960fcc4184777841a0b841a042bd841e224a0edc2bd03b51d3e031874e818b1d843e880c50f851dbe03a886e8ebb0cac08246ab80b60412353c6ab06d21a9a0cac1950edd01c603886b8804b0094442474d8e9a1ddc03187988e931d343a4805f0eb922660e381f2912b062c0f54845912a1e323d9c15508f10b3601b86b8810f009404342a1859a0a841c442b58f6605de012884480270ad4009817687bb0f6c1ee407785120fa2038c0370ec101b603b807100d910ee1c28085026507c601b8255012900ae05e802a818310ec11d402b818200ac0f8482d864a20b201fc3f503f200fa44bc78900ba1e7a44ac05d0ecd224e16f81c2863b0bec3824319877e0c6418e4891831607c21e6c32500b6)) (q (ReplayFast.packedGroup 6 0xef41df88610fea00741f0403b81b200ea074c7a70ef603a43d640d9853e0a9c05087c306ba1ec43fa811b07b2139c16984e8803b048c097809b0f421f440f4801c8077131c2a0852f04fe058424084110a3a20641d582ed05d60de429b401385ca03643fb80a3000e0024050803b037a0b8c0db81b10376128c0098536837b03643fb8007001200ec0de82570fbd004e3ec87db0f7a1f3400987dc86630ed4198829087c71e1c07487c087c3139429b83510a750f6629784e106a214c21ebc4c51092146a172c0a3000e002405082e50fed0dd61ba881a878f053c18b43b789ce0be427241d583aa0582165c2cb0a9e154c17b85568763019c1ec8290875b062c41443a784060a4a1cfc3d900cd0e6e125828e87330a1416d422386a6088a0eac1d5051d0e36445806886530d4421c432786520c9c15442e9800a1282167c2e9059e0aa21c4c17b03b9085610a8285045505be0b7847480a705bc029405582de015218cc16f06310e160b7887286fb05bc1be407f82de01fa1bdc16f10b90aa60b782a8801705bc00541a584fe0a1c0d24271850209c2071c0e30821015e190805686d3081c134436784a6091c3664363840e06ca1abc27b106d0d361e7815e8693081c14942ad82b609f4431400f855a003a1a3c28707d10d1610382b382aa0aca1a0c25108990bfe14382fe8347068c22d433d87b20a3219dc25305250cde1298772834b0f1c1d54199833206943b44335850208540398270865b054c231429985320a4a15dc2f706650ade15d81fb056d06760ce876a865702541ef841302b50c761ac87ae862f0f5c0564115829e0452083c10708810bfe0fe829083470f8c14540d581aa11fa0cac1a303290bd61378290801f003c0cf845285bb0abc16e42ed85f209fc1d542db84f60a3a16ac1fd0e110b4e12d81d8804f009c01c42cd86ee0b9c18b8464858f09fc0dc402180420b1a11cc1fb05ee08e2165c2cb0b6e0c0c2d042cb85f60be42d242c990da07540af41d9829e09fc0ec42b38622118a053c2f90471004600882b3014d0b1e165883a857f053c144810081cb0a1c072883885770aec2cb81f70b410aee10181fd0dd1076e14381da856f080410385948547043c20141d983b221b2150c2f910390a6619983cb088909ce0ad80d5082d09261428249051d09c60568359054509ae0aa8114847309fc16a423782a618ca117c14b101902fe14380bf051d08760a7814d029618e2102c43f0906116a0f3c8490a95078e12c85fe82db0a640b640e581ca12320edc865052102fe242843e817b0a1c41c4081817a02fc040809a83730a1c0a7826883670a4c0c0c1d502c105260aa8462826b053c2314121806e024a088c1350222048409541358b321674226857c82631aec34a844d0d7d04ae2d381f70b3904860fb844d0afd047e0fe82030233096c37541118222166208bc14f10450456143886681b3028406c411183ee168a081c58501ff07f435a40d981460362078c27f075103b613f827d0d91039e10186ec81cb109414840e390322122070c251049e1aea06bc7b70ebe02243d540d5884a0a4a055c259006e080c0d34087803202ac0f14059869e0d4c34540258ffa1e340318766803b1fac02c87e4800b007406a83bd000a1f8409e8835025e1ee43d8808b04c21fb2002c0d5003a0ef400287b90f62022c3f083970fd9001604c80d5003a21fc42c879f112e1e243d8876100be009404387eb000a00ec0dc81b30fda08743f140d591020072069c8450f45020e0a58082816b02942e44043902e10aa00ec043003a043434685cf0c2e029439387010e59010e02180b50d0e1a2c0a785df02ae104440c8876816b010c00e814f02ba104440c810d074a040c05a80d1815a185205ac73f016a173405287c310a21e2415f80e70fea1ec408c8148816b206417c8851074e046c3d840438cda00742e4810d0dae17d4052885105f21b6a00ec0c300860e3400e868d0e4e1cac0b084111032185c39682f907c10076061801c80ef04f43f04059840a060200ec0590086058420784110906206400e87e101a201dc05a813c80ef053c03b86290542177c06f811e80ef120c06987f100ee045c32982f90bad034e15b832d0fea19443f983510622194a03bc2eb01c602b4329831100ee077c0f387f281a30584208881911061c9200ec059008605842088819003a1a2c2348688803b0164021810b003a0584207841110320f6c05686ad0e520dac437807507fd007602c80430216034c0b0840f0906104400e80b5829e206405a80d100a2183205ac72908f202d2069c10b01e20584208881902e2103c241814f074a1a1c295852d0e4a1c8c308881f08360bfc178826704d6117441c80e50d520d9c00e80b903b6045406980d508b21f543ac803705b9010e02180590d1a1cb404fc16100e3041c208404380b2010c03880d7013e053c0b0840f09061f842088819022203fc07686ac813f1aa404f815e81af016407081610822206406b811190fa1a2a071c32b063a185206bc05900e2010c0b0841307be104440c8171081e0f6c0a780e301aa1d34087886f00e601d4090809102560d2c12080d6820f206405640ed9032053c2f480d185f2016c1d5826701a20ed2071c161082220640b8840f029e0e943a0874d021e1024056861500e61e34071811c81c3) (q (ReplayFast.packedGroup 6 0xf342cf83030249063e014827f029e0a8424d8117037220cc40681d90562103c1788303090620e41da82c50686113c2178259041103a6234882501d105fe207815a82db0d2c1ce416982de212a0b3c391075105960c581c7041607aa0b1c40f01bb120c05140298052141406e85328287082c0e383ad04f20e2410d805281bb00a404f84e281b70a2423740a383160ed41d9830f06ca0bfa04bc1c70416225404b80a281430be443c402984a600a2044c0db037e05e40504029805203740448143074a09fc0b6828702c605a40b28167031e0a3c22084450862102c10f81d90a1e126405584f904ba062c3a3416d850e05fc27f414381ba022428a828704f6050a044c08901bb00a40d680dd0a6600a40d680dd0a8e1454254836310c214f206ec0dd093e14a40d7852281bb0374174854281bb0c640b6850f043e0d3c218846b01ba0ef20b6c16d036a0d8c4308538836b05b413f8363036a1044209841710320f2421283ab05260bac0fa830906be0c841b2833905ae0e520dac15f077a0e1c43084f2835b00a40d681b50a2a141427f81e910ae142a0f4c37f07720c3c24c820705320be425f41b5836a14cc293837f10ae14f4254834908960f3c417883309a506d60da8859093d06d60b68859035f06bc4308524835f0d24220881905da13020b6c16d09c506b6198854682ff09fc1d1816902ce0b6a0b6c2810639051613f81e90835050e0b48167106e050c0a2818e805308a401480898a6614141e384e2805308a4144822502c6059413d832900521d143a1825f035e0224399402984520ca413d8289044a05940b6825f0e8e00a4044873682db08a4194827b051205940b68089851e058c0b48165087e110421a843104560224110416d82da1d1c0da873482db06ac0d68736805300a40b6817e865309ec14483a502d2059c0c74229865208a2198c281063a13aa194c281063a0e8c0b4816709b6138c14282db85b6063c2258143083108a60b481650a66151c14282db087e10d4114832786ca0ef210fc16302d2087a035c06b02410c760b18169015a0d6423b4319894a0ba42544317806e0caa184c53905d214f20e5c365010701f40414039839606fc0e1801700710bfe421889485d3058c0b4834f050211dc234421f869e0a0410f4095806a02520d9c25b03650b3e073870484e3094c056827108fe09b400e405980b21a241ac8728855309f417f42338096037c119883082df105c212840f0906053c143827f06622032003c007059d028e00383268143001c0b74053800e014a02ac00700a9023e003831880ff001c1c24071800e0df201cc00700fd004e003837a8017001c15440098016001e00980c300e2028c0038009014200e2045c08b011e1d52009c0710026123c25784b304f612dc256848109620584208881907560bb4175837909690b9612981d885a7096c41b42a590021f4c06387c680e301c4152832501461aaa152c07105d20a9428982e50a8a016c16942e581460a1c0a7815d081e016c241884702090b4e051875c854b0b4c24b850905d20a9416984bd0a2e0a1c10a42d385d201c4152816104fe104440c83ab05a60be424884cb040e06e2169c4111032103c241827f07ae14fc143814f03720ed40fa830f00b6108a168c27f040e0be422f42a5904e01c2093c2eb067101c6038850300e2144c2668071092e01c408584bd017613f443083790a2e0bac092c253034903e612980be80e303e4038810b0212134443082a509aa057414382e5081e0c3c24240f980e2042c084814d02ba103c24180f9099221842658287108e0b9207cc14d02ba104440c80710216042407c8125024e09fc424881d05d621841bc8520824f21842a24125829a05742078483050e0ed418782e5094e11b416940f981be05340ae840f07f2120c038810b0212028c026809901ea03e418782d1074a02f41b2813705ca13d409281270e721022172c15d081e120c05e8411103209fc07881d9103a06e41c882eb03ea0ce417082e30946080c28c42d18216218425582d10a8901c629884cf106601c427042d38a3e09f40fe81b885a3120443082a50a4214d413f881d054f0bac1bc4215840e029a035c3df0879006e06c8160800301ac00d8000833f0a1c23741958486085207ec19f0329020607e80808023046c0084057841a015a040c2d10101031612d81a4807300e406242a5829e053426a429f882e109419d4251840e0cea0f4c825049106ee0ae80d9882e0076212812e8027007425081bb01b2007400980a3094e096c13f813d0926106c194847f06ca109409b8249010a12720ddc0d9003a128a074c25105b503660098139003a124c24a810f0802129a00ec013003a036428984d90272224c27640d981b20a7c153836081b3004c00e8139037607a406c84d70972139c0a58481101a13741758379076d036606c84f500e60c7206cc2a5053e02840a5810f01d2057c20780d910c20c22074c3170991036606c80e902361cf439d877d0ec61efa0f4c4e109e214c40a583168377004c00e8139037606f427484f7112615120dec14f02b6105c21281b083771384298878b062d06c6143812f84a60b6a01dc39308e2058200ec01d027a004a00ec01d09b2143414f82a70a260d741a887f4803b004c061801d007503661f187ee803b0a7c153835d0146) (ReplayFast.packedGroup 6 0x5d636485910bf605d435e40bb90b200f2027c6e705661b8201ec0ed007a013c0d482870522110440c80bb02d31b2407486c6817721ac02680bb0dca163c11985f8817721ac02680bb005216440258336817717ec21985dc815703b405581690b1a02ec37041a98672164a027c0470af6164c027858e807b20d402383bf10c2161c2c8830f007a16320d1c047055a158a0c4c0e10ad105d602580b082d31b2c15986c482270a1c01440f186062032070c25b04e502ae2fb82b30bf901b617d833280cb116c14a8832809f096c14381a2808f05a40f28047009e01b402580ab046e0ebc13e82a908c6111418783d500ca013405880e1041e2242055c16903ca218419c406d808e07940b486c70d2e096c43086cb040a0a4a027c5f90bce17c412d827d089a21842fe404782d2215c0f28339046e0a1c05580ed06aa076c2318291087e111424183d5005a011c025802901621af2023c28701da0a4422283d5088220641b882c5044a13ec31d86c90d6a0c4c07883ab006e0ac41d88069041601040278047030a044c03640ab90ae089425d85e70be2174c2fe827d02a20a1c15481db08c610fc2208445058a0dc4187831309061014205802d0bde00dc12c83b1009a013c0ba80ab0352060c0c481f3084207140f482ab03a507960f781e484230d2410881b9069e12040d9873084230d0c16381b30c3907be43081688067215c389861f0096055c20a83d500d202c401941e5843a0a7c0ab41d7853e057a0b4c1d702d2042c07683550fd6079419c823703b6118c1b5864106221b7a0f2c3bd05e608c416b41d782d2216408580ed06aa1fac19c832d042208dc0ed830f031609741b28843047a02640f741698216075c0f2829b06921fc417b835d069e05a419d41e582161fac17983bd077e08d40f2827883af216410e810b05361fc40eb827d05ef0bdc0a0848103721cba17bc27d0372186417b861e83af0d840ab84111032075c38682ed0e250d86302860b0c1205bc2ea435f8ba6012c31d435d83661c221aac5e70d361a5c05d8632869f06cc388434984fe09f419d43438366186a19dc1b30e1d0ce637386450bfa02ec36543318b8e172c05d85c08223217c088432386461f220b5c01702d50ca62dc81fb0b4d0c963c8879b018e1e4a191c7cf018e1f9a18ec1fd040e1c2c1a782d4823f07f4101811f04e21a7422686ea83870e840df831d03850c86103870a863b005c1e8413184fe09f432340338df600cc0c5825d057903860708130863306fc00b81c28613052c0a6855c85ff15f40fb857e859f07f413881d9059d028e12080a285eb0c840b241eb838e08340f5408984ba08340c582df01120592179c7a1077d0bc62c681fb0b0d0b5610382d485d3081c0fe86c485cb01cc3b7809085b70e7c149419d8d961c444448712832f065c07e819d100d0b5e12987ec846f055411b4271840607f4377423f80e609c211dc277112903fe10180fe803b00742464115847608fc120836502290b3616280f107560da41a182cc815705d405542d18d9202b433442c1829e0a1c115402d84ba00b2094c0b302510a5e19183ba84eb168c0fd85b4805b083c0514009805a002212bc25304ae1c520f8c157111e07c2133c365007508ae129883683af09ec0dc4141840e09f402582fb045621d413781d7085a0f3c1fb81408457110422583f1079e0506115814102ad0946103833b08860f7c437807504a601cc048422b80960bec077422984fa06e210fc035012500a613f8291104a2122000c0290001086e01482f2841700a41e041e98052113a0d7c029052d06160148184833f037c41840b1806e02c2093c1270e2e1b3404f8684824f06bc0928127033e082c0fe81e9079a086c1d7821e83d32184114822b0822206413f81e8845720cc425864e845304940fe821b85ca1bfa105c12504fe086c24081b90416087e1e68325077e1bfa10dc20b04fe06e442a860e8417218413f81b9035a193a0cfc1af024e049410581f5040e07f437e821b0c96016c01784230e3a0c3c0cf421b829a203410bc2eb03bd082e0d781270436049413f81b901421c7424086fd005e082a050c27f0141082e09281b304fe06e4105827f05420b440a6814b061e085c327421b824e04940d7821f045208ac13f81b5043508ae0178600845309fc413821b0706214a10fc20b036a049210dc1b90e39085e1dc864d070218d2105c64b035b0a7c4194127824a06bc13f8127035a0f3436085f303fa2124181804b08fa11fc206842505ea075a0d6c27f0d9e081c2f9821505da0be4137880b08fa00bc206884f0d81049e0d7812504fe049c36781ad040e17cc17c845f04130c3c1df412790c218f40d7812510161b540aa85f301761b0410482030d6e083413f812f01d21b4416f8126841309fc1488441103207a615383aa80db00a41a18355069e09d41e083c3030a0ddc10b806c835f049436981af0e3606d60b08417084a09420d7c6d3037a218439041ad8daa18f41a286ce824f10fc220848310320ed41d5830f024d063e3ff876705821ff2092c5ad031e04942b2418f904e06b2092c1250b1206b443085ab04ce063a0d6c1250b5e0a1c2d441258b5204942d785ad04fe162443085ab0472167c0178565031f0534150855082df05bc41941258b5a09fc2a88589029e0a842d5818f0aca)))) (q (q (ReplayFast.packedGroup 6 0x10a050c04d107901b60c2837306de082a035c7f90f1a073c3fe406584b60752019c27b0065005613d8014807b0f7410f4015807a005400e812701aa011a027c24b03b1011e142839a802b005413e803d803a00cc0934015802a09f400e803d03fa049c142824b051a11042228819079621840fe80471092082403640478bf617dc10482ba807b0074092824b04fa049414280b0807305440944015802a007401c812703fa06044344039803a0054092827d00670a1412581d4802b0074093824b101600542c981fd0dce109c2fe4015802a0074093880b04fa092c01981fd055202ac079804f088a1b842fd82a300720f5417d83010d360a642e5805b061e02e408240338a9616340328590802b007409380c9101601ac154843f090610ac22283d5088220640fe824b008e03cc0198015007a109c060403d84960aa421f84830856110440c8047002a110c1ef80bd0b7d00ce019803983fa0d7c32180390ba500ce1258033055210fc241842b08822064023844507aa0fc40fe827d04d60dbc1b980a10096109c19880df0a2205d409c82e101de00f4107821b0ff5028606285fa80670aa422283d503fa09f418085d3006617ea035c01d024e0324154843f090610ac220881903fa092c405804700d6038405080ed01e71774213867281db051405785ca81c317e421386e481930074093880b04fa092c058c28f0882206405840bd806a0452050c7b30c461ecc0a2864280d7030c01a813f031d00ce0a4828f088220641d4828b08860f7c22283ed006a02541d8811b01e60322014c14f03b2212c0bf8411090620640b380bc803b00740708473005200cc07c80ed00d609ec1158287014101ae014803301f203b400e827b10de112403a8253106e0a1c03540ed829e052c35240e784020a4a070c01d104e00a4019801d10de01d407680e708920384050c7130c16028438640e184b6053c0ec80e106421692073c25b01ce01ae2d3806b0ddd039e12d814f03b2038407385a481db00a401980f9003a168c38786a10c0e1c4413f80a102960a1c134811f08921c22019c0290be2161c00e80330d9203b4362821508e60a1c36540ed8052161c00e80ed089203fa076c029003a00cc14b86cb050e03b414880d588822064168403380521b1c12d801d0b0e00cc1748293087e120c07c869708b6209c36540338052007402880ed0066215436540338d8e0d0434b4029803a209c00e8029006607d40fe80d506520adc02d828711220c3c23740d58066007406a844902050356014801d006607f413e8051022200b417f8253059100ce014801d006604ac02880d5022605040eb86b08227014408c40d58ab206d430c4033822600a400e80510256035424082110d66052c01940d582560074014805104fa17b40af80d5082e109401681e3052504ae1148028822700a4089801c8233075c2c1411380a208a42ac85bd0b060c0c1174029822600a40fd81fd0b19044e01481f703fa04440168584822307f413e801d00a211240884029803a0464089827d050e0a44014844307be094c1728672823307142fd41158ede024a089c6e70b26012c01c40f980a20072078c287029e0b4a06ac0d50c3a17b40a580e081ab0a1c0a7829101c2112c1a685ea81830c042e540b183ce1642055c029047217da051c6931092178a032c1fb084d00f612c833d016100ee10380d505d900e613e803c805b083c01c401d84a600b4055803b00ca040c143801d01820d5a032c065005a07d401c825d02160b5a032c01d015600ec0168065020603c416781d90b49019601680ab003a00ec06081f503160194042827b033a03e408a830f04750196055801d0076030401681f502b6028c13f81310e1e1c4c03286a28147105c212840f0906067414380a310d903c612c81188077216400e802d10c20ef4078829b02160d9412d803b0fe20c74165410384e204aa078c2d504e902ae0e680aa81cb090c1cc40c5848e0cd205dc15300fa0dd2055c0bb005a07f40fb801d0b361584055854c817702ec016801d04ba07d401c885903f607f40fa856701ca0ca4419828702c502ee01681fd003a0314430827d01ca02ec14382d30b7615a405585548177039405d85bc81cb05340a7856c818b00b40fd81fd003a16dc2b380ab0aa503060a6814f0c910076016801d01fe161c016801d03ee040a00ec0c5005a07d401c82e9003a03042c340c5805a03940d4828702d207f42c8854b0b1e0c0c062403984ba062c16f82bd0072070c0df8319085205ac15c882a818307f443080f08073062c12e82df03da00e4060401d805a0ba4078863b0d961b14143801d068d03c60fd858c81cb218401682e905e102ae0a680f080db1b8403685fa808f1a6c42485e6805b089401680ab026206b40c480470246044c0d1814f050e04d407280e10522209416641a38c9212042ed41138a92158c089856c808f011c184856d050e068a0c4c835015600b4023830910b206220d6c1310c8e15ac2ec81410372195c430865a817703c42ac40ab835a00b6076802d0c76190c2af85d306be00f60148849060609bc20e402d81da00f405d81a9050e05541598291015610fc2208445090620641ea802d02ea074c01483a906b219a20e9c0ed017606a41438291088a0f540aa803d056602ac21f8483005a05d40e2c23f0bb9) (ReplayFast.packedGroup 6 0xfbc13c831b063e0864009800b0236001a055c1f100ad025e00280a680b3037c1e3808880af03b405180e9007e02fa010c05301ce015c1e380a0803f029c0028059053a00cc09e813f024602143dd809701860cbc112819103160b8c4078815003e008416180ab0fae033c3e5409784ca025c06ec0591025029e08380a7013e0372071c0e302b5046e0be887a807f012c181803f033d03f608d819701fa066208dc197023606840c9877082371db40cd88088203053c08040b3814602cc07b40ab830e0b7200ac0150155016600a8058823300543c54115802a221a089c01509dd044600a85b0821700543824107802a162a082c0150e05040e00a863681ff005432f40f9802a1a7a07bc0150d3103d600a86ac81e7005435740f1802a1b32077c0150e2d03b600a86da81d3005436140e7802a1ae2072c01509bd038600a85de81bf005434040dd802a15c206cc0150cd9035e00a868881ab005434540d1802a1a32064c0150c29030600a8602817f00542fa40bd802a170a05cc0150b8902de00a85c8816b00542e640ad802a173a053c0150b65028e00a863e81430054379408d802a1b72044c0150e0d019600a872c80c7005430b4057802a1bd2029c0150ced00f600a803c808f005434680ad0e5900f606885de8067005414e808c805f1d6c3ee80630f01007600a85f5016a19b2002c0150009006e1b68015802a00741e68253005e0a1c00d803c805f011c01e802f00660d8c3484047807a00cc01781bd0af100f601e8033008e0a1c33782070ce6029c2ee4047805e19d201ec56f0067005401983cd003900ce023803d005e00cc129802f06c608fc397403d807a011e143801d04a6011c097403d802a00741e6803d005e007412886e2808f110c1ef82e4807b00bc2c9401d80a609ec01e82c100a60074017804680a7014c143812f00a60a1c0aa843f09060ed4187844b079e212c00a8065009e049c1b38056809f07ac0e3818d04f20864027405780a60a1c0aa843f09060ed4187801503d6060c236804d003a112c1e7884b06260c541d9844307be1104218843507f2015c151836f047e09ec28885fb00e6065442d80df012a01ec1ad80f5035e0fac05b406580a610fc241801d08960f3c4258347047e1b8202bc05302aa0a1c00e825306ae0192029c01d047e015c00e802f01121b9c029814d106609ec129807304da0a1418b8411024e1bec218802d04461cc2044c057005e1b9c0da872e80af00bc2de4053805e1b9c0a681ba808f08fc32d403d803a08fc3214033847e16f2017c033003a00bc00a403390c208fc01e80470066049c00a8161082e10940608053036a1bda023c03d0b6e058420b8425002a0394023812700a6166a01ec05710b200f2032c23f0b21015e1b3812700ae218400a81c708ce084c1428065002a09ec1478445079611042188073044205cc10383bf061e0ccc17581e080af015c2c8403d847e005401e80a1007a1b940a6815b082e109404480150b7603040a186f88113005404480a1805e1962044c6e50e3e092c142814d06ad00f600a825b007a20d40a1813d07e900f60448126807300f401c4089850a04bc13d8353108203da016c089005900c61e68030812f094c3094077803a18a2032c6e100af041c072405388ce086404b404f80260de201dc20d08a100a60bd8446800300043da401d803a00a4311401d805215bc014805300ae007433885dd0cde096c01d8672803b19c4339801d009e049a02bc053005215bc2ee867304fe21843378207042a0be4142845f0cd60c3c1dd405380ae00a433a867100a619ca02bc02900ad00c6018808103d5015e2b7867500ae02e433740578ade19d400a820d02aa19cc13f80570cd6092c10b81a480af08340e382870112199c1298037040602fc13c83b1061e013422a4053850e03a2023c24f01cd00a601480470ba1013e14280e8808f00a431780290ab6013c31684810c4e09fc03281b3050a080c09381430c4900a6023804f0aea15dc13f80290af20ef41b28820808f013c0238833082e109402980e5024e20d400e810b00ed007600e82f500ad014e00a827b1066105c21280c1081e0fe40a6824901e2049c2f2867f075a02840b240479066105c21284111032028c349868304fe030402380530cf502e613d8344809f013c05e80b90ab609fc0b7814d10660a8420b8425008e049c42c8558817b013c00a85770c5e081c4198417084a030443480530cf902e60da804f809e15dc02780bd0d1e00cc00a8127017221ac12c80370406013416d40bd809e02f42db8581019221842de40c9850e03640af40bd809e02f434740538286049a003c20d00a60de4236830b060e001a05ec0bd08960f3c0af8662817b005406080e50173049c044867c809f02e4027862b029a09fc419840f082e0fe421280470362049c43585e10d220134186830f1079013e05e855b017a02e443f8631009e053c143827f024e06e40ae883703ea080c207824101ba189205ec14d0179030612c83a6817309fc05c86210cc220cc00a8417084a011c09388610112199432e825903b102e605c814b017b203415380148173052c13f8573002a056420b8425008e049c12982930286080c33c408d80b2200a045c0d701161e9404687508163091c12b40ab8caa1abc05985ce81430c3c0504043829e)) (q (ReplayFast.packedGroup 5 0x5e00180170033013c0864017814e00dc44240158006083404b4011817a0f1c05a4003800e000a005c2df012d000e0538127003600d4008813f0016005c001806704c61d92005c011027e029c00d8035024e0054074810510e20064005875a8033006c06f8011018202940828127014e03a4438801501521f0c005c10900b2002a00bc01b002204fc04b820f014e00d43b3806b036e005c00c802705490046053801b006a049c00a801f01b2037c0108011008e07fc044804b01c10046072838f065e21fc06a80d10506053c15f884b00a20dbc1b980db022e207420a82e705fa0fb40d781e9078a1164123808506560044065402181be029c01a806700ee21fc06a80d10506053c15f884b103a022420a841303a2102c1ef8053044e025200fc0a70036049c01080e902c2104c1ef801e8043049c0538021014e00ac0b084111032120401e402b818a03b200dc0b500c202da00ac015016e02f405c8161081e0f6c00381270176020c19380ac802b001c04b8127014e04ec00a886f00b605dc0694015814e00ac021813b0036005410780d901ee028c033810f0071010e01a804d00ea01ec03e807910de03dc08980f902060a0c4198411082a218440c83d501e60eac03482bf05fa0bbc022804900d900ae026813b014e07d4015801b00fa031407f402b90de016c0bb805c8037029c01a813b0056005405982b50ead005601a811502ae104c1ef809501260904430804d00360b7c00a80f301f20afc141836502da045a00ac04301a20054203406380c602b405280d0812b019c01b8092804303b401080b4811b1d240534089871a0582042c19105b1014e0d3805280ef07e40294067848a014a030c09f017900de01b805280bb0174030874f0ef1006e00d838a80c3018402f874a80b3037c044824d06a2099c1de4057838203f4029c0e700a6027c0504051829e038a027c3cd021100fe046803f01ed013607a80ed01aa0134151806503960ef2026c00701dd011e0028110807f0a8c00380f0805b038442480de804303540b0841307be001c093801f80e6091c04a400b800a02bc00280ed0192002c1e6810a8027001c093400b8096120406a80b502c2029420883f102e203ac0a380730239001e00f809710c200b4053800710de014403a800b004200dc001813b0ea6004c03980d8802704640ab841307be0954090400b812e0334003c007003e025c430802d014e002c042802100ae045400980d500ee037c01f80e0802701cc055400b814e001c00f809710c200b404d804d004200dc02b800b00ce07e402c810a80170f5420a83d3103205740a78046800f025c10681c7009e) (q (ReplayFast.packedGroup 4 0xc06c886101a2053c00080d91112035a000c00301b2218406882810002053c1708139103a057408b82eb081e10441a584831032001c09382bf05120d941da839d061e097c016803b035607aa001c01300560004039809f000621840b0841307be001409c8065000e049c12382890122040403a83650265001600380b104c20372001c861009a000c0028893009900161e380f28007218401f4001814e001400c80a7002a003c3c180090f32010400180870f86005c00e801b027e002c3f382af001a1ea409d886b024e0e3c04e81df065e0c1c047807f00c61fa4008837306460214096800108ad003e0048003014e005400c80870f86007400d813f002e002c0ef8097060e023c00780630f0a004406380310efd003e0048019002e000c0538015010e1f0c00e801b027e002c02f879b027621ac093838f011a077c1978307011e01fc031879d00220dcc192800f004e05ec3cb401b8f021f7402f87948033006400140098006005400b80290132000c00b80150046007c0ee827700de0154084801b0042072400440218016015a00fc0030046026400a801703be029c0bc801f0036016c017813b0016022c1cb8005067e020409b401f814e0434084830501f6007c010813b0049006e00d80a6804301c409b401f827e00ca00dc13f005d) (ReplayFast.packedGroup 0 0x4b88610006034400080ff045a004a000c00301aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13019 : (runProg 6 (evenMask 217) (s13019,get4 s13019 0) p13019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h42 h64 h72 h76 h78 h79 h80 h94 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u94 (R u93 (R u78 Z1532 78) 93) 94)
  have u86 := (R u94 (R u93 (R u78 Z1534 78) 93) 94)
  have u126 := (R u94 (R u93 (R u78 Z1536 78) 93) 94)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13019 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z7722 u28 28) u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,Z2047,Z3566,(R Z5475 u86 86)⟩,⟨(R u79 Z555 79),(R u45 (R u42 Z2335 42) 45),Z3879,(R (R Z5620 u90 90) u112 112)⟩,⟨(R (R Z1198 u85 85) u95 95),Z2753,(R (R Z4533 u96 96) u112 112),(R Z5807 u112 112)⟩,⟨(R Z1763 u106 106),Z3032,(R (R Z4847 u72 72) u126 126),(R (R (R Z6971 u24 24) u28 28) u70 70)⟩⟩,⟨⟨(R u1 Z104 1),(R u42 Z2158 42),Z3644,(R Z5509 u90 90)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u113 Z2512 113),(R (R Z4030 u72 72) u112 112),Z5677⟩,⟨(R (R Z1330 u28 28) u30 30),(R u103 Z2821 103),Z4618,(R Z5862 u126 126)⟩,⟨Z1831,(R Z3104 u128 128),(R Z4872 u72 72),(R Z7120 u28 28)⟩⟩,⟨⟨(R u1 Z195 1),Z2242,Z3759,(R Z5539 u96 96)⟩,⟨Z988,(R u113 Z2558 113),(R Z4347 u86 86),(R Z5719 u96 96)⟩,⟨(R u29 Z1474 29),(R Z2892 u128 128),(R Z4722 u126 126),(R (R (R Z6529 u28 28) u64 64) u128 128)⟩,⟨Z1867,Z3317,(R Z5329 u96 96),(R Z7509 u24 24)⟩⟩,⟨⟨Z360,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3829,(R Z5594 u90 90)⟩,⟨(R u29 Z1051 29),Z2672,(R (R Z4450 u90 90) u112 112),(R (R Z5748 u96 96) u126 126)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R Z2997 u90 90) u106 106) u126 126),(R Z4816 u72 72),(R (R (R Z6828 u24 24) u64 64) u128 128)⟩,⟨(R (R Z1975 u70 70) u110 110),Z3437,(R (R Z5439 u86 86) u90 90),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7735,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z2053 u39 39),Z3589,(R (R Z5479 u86 86) u126 126)⟩,⟨(R u12 Z567 12),(R u45 Z2394 45),Z3883,(R (R Z5644 u90 90) u112 112)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u96 96),(R (R Z2782 u86 86) u126 126),(R Z4538 u96 96),Z5811⟩,⟨(R Z1791 u39 39),Z3047,(R (R Z4853 u72 72) u96 96),(R (R (R (R Z6981 u24 24) u64 64) u70 70) u128 128)⟩⟩,⟨⟨(R u65 Z118 65),Z2210,Z3675,(R (R Z5516 u90 90) u112 112)⟩,⟨(R (R Z930 u86 86) u90 90),(R u113 Z2521 113),(R (R Z4043 u72 72) u126 126),(R Z5698 u112 112)⟩,⟨(R Z1381 u28 28),(R u103 Z2830 103),Z4691,(R (R Z5866 u112 112) u126 126)⟩,⟨Z1844,(R (R Z3181 u30 30) u64 64),(R (R Z4889 u72 72) u112 112),(R (R Z7230 u24 24) u74 74)⟩⟩,⟨⟨Z260,Z2248,Z3763,Z5558⟩,⟨(R (R Z1010 u24 24) u28 28),(R u49 Z2590 49),(R (R Z4362 u86 86) u126 126),(R (R Z5723 u96 96) u126 126)⟩,⟨(R (R u29 Z1483 29) u30 30),(R u113 Z2933 113),(R (R Z4799 u72 72) u86 86),(R (R Z6719 u24 24) u70 70)⟩,⟨(R u109 Z1906 109),Z3333,(R (R Z5368 u96 96) u112 112),(R (R Z7545 u64 64) u128 128)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R u45 Z2299 45),Z3855,(R (R Z5599 u90 90) u96 96)⟩,⟨Z1114,(R u113 Z2708 113),(R Z4466 u90 90),Z5757⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3005,(R Z4823 u72 72),Z6839⟩,⟨(R u103 Z2022 103),Z3505,(R (R Z5449 u86 86) u112 112),(R Z7665 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z7816 u64 64) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z2082 u72 72) u112 112),Z3615,(R (R Z5499 u86 86) u112 112)⟩,⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z3990 u72 72) u86 86),(R Z5649 u90 90)⟩,⟨(R u29 Z1261 29),Z2796,(R (R Z4545 u96 96) u126 126),Z5815⟩,⟨Z1818,Z3055,(R (R (R Z4857 u72 72) u96 96) u126 126),(R Z7083 u24 24)⟩⟩,⟨⟨(R u65 Z130 65),Z2225,Z3708,(R Z5520 u90 90)⟩,⟨Z936,(R u49 Z2527 49),Z4278,Z5704⟩,⟨(R (R Z1407 u89 89) u95 95),Z2843,(R (R Z4702 u112 112) u126 126),(R Z5872 u126 126)⟩,⟨Z1854,(R Z3233 u64 64),(R (R Z4894 u72 72) u112 112),(R (R (R (R Z7237 u24 24) u64 64) u74 74) u128 128)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R u42 Z2254 42),Z3771,(R Z5578 u112 112)⟩,⟨Z1020,(R u113 Z2614 113),(R Z4414 u126 126),(R Z5740 u96 96)⟩,⟨(R u29 Z1564 29),Z2959,(R (R Z4807 u72 72) u86 86),(R (R Z6752 u24 24) u74 74)⟩,⟨Z1943,Z3385,(R (R Z5418 u86 86) u90 90),(R (R (R Z7577 u24 24) u64 64) u128 128)⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R u45 Z2305 45),Z3864,(R (R Z5605 u90 90) u96 96)⟩,⟨Z1148,Z2743,(R Z4494 u112 112),(R Z5780 u112 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3012,(R (R (R Z4833 u72 72) u90 90) u112 112),Z6850⟩,⟨(R (R u103 Z2028 103) u111 111),Z3528,(R (R Z5455 u86 86) u96 96),(R (R (R Z7681 u24 24) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 Z2121 109),Z3619,(R Z5505 u86 86)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u113 Z2506 113),(R (R Z4007 u72 72) u96 96),(R (R Z5658 u96 96) u112 112)⟩,⟨Z1317,Z2815,Z4578,(R Z5856 u112 112)⟩,⟨Z1824,(R Z3099 u128 128),(R Z4865 u72 72),(R Z7110 u24 24)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z2236 u111 111),Z3722,Z5531⟩,⟨Z967,(R u113 Z2554 113),(R (R Z4318 u86 86) u90 90),(R (R Z5712 u96 96) u112 112)⟩,⟨Z1448,(R Z2887 u128 128),Z4711,(R (R Z6289 u64 64) u128 128)⟩,⟨Z1862,(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z4900 u72 72),(R (R (R Z7342 u24 24) u64 64) u128 128)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R u12 Z2260 12),Z3794,(R Z5584 u126 126)⟩,⟨Z1036,Z2649,(R (R Z4426 u90 90) u96 96),(R (R Z5744 u96 96) u112 112)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R u42 Z2965 42),(R (R Z4812 u72 72) u86 86),(R (R Z6817 u64 64) u128 128)⟩,⟨Z1950,Z3399,(R (R Z5429 u86 86) u126 126),(R (R Z7633 u24 24) u28 28)⟩⟩,⟨⟨(R u12 Z516 12),(R (R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111) u125 125),Z3875,(R Z5613 u90 90)⟩,⟨(R Z1172 u24 24),Z2749,(R Z4515 u96 96),(R Z5786 u126 126)⟩,⟨Z1750,Z3026,(R (R Z4837 u72 72) u90 90),(R (R Z6890 u28 28) u70 70)⟩,⟨Z2043,Z3536,(R (R Z5461 u86 86) u96 96),(R (R (R Z7696 u28 28) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,Z2048,Z3569,(R (R Z5476 u86 86) u112 112)⟩,⟨(R u79 Z556 79),(R u45 Z2337 45),Z3880,(R Z5622 u90 90)⟩,⟨(R Z1199 u95 95),Z2754,(R (R Z4534 u96 96) u112 112),(R Z5808 u112 112)⟩,⟨Z1765,Z3034,(R Z4848 u72 72),(R (R Z6974 u24 24) u70 70)⟩⟩,⟨⟨(R u65 Z115 65),(R u42 Z2159 42),Z3649,(R (R Z5510 u90 90) u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2515 113),(R Z4038 u72 72),(R Z5678 u126 126)⟩,⟨Z1360,Z2822,(R Z4675 u112 112),(R Z5863 u112 112)⟩,⟨Z1834,(R u45 (R u29 Z3115 29) 45),(R Z4873 u72 72),(R (R (R Z7127 u28 28) u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),(R u42 Z2243 42),Z3760,(R (R Z5540 u96 96) u126 126)⟩,⟨Z989,(R u49 Z2578 49),(R (R Z4351 u86 86) u112 112),(R (R Z5720 u96 96) u112 112)⟩,⟨(R u29 Z1475 29),(R u49 Z2895 49),Z4727,Z6533⟩,⟨Z1869,Z3325,(R (R Z5347 u90 90) u112 112),(R (R (R Z7511 u24 24) u64 64) u128 128)⟩⟩,⟨⟨Z366,(R (R Z2293 u76 76) u112 112),Z3830,(R (R Z5596 u90 90) u126 126)⟩,⟨Z1101,Z2673,(R (R Z4451 u90 90) u112 112),(R Z5749 u96 96)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z2998 u90 90) u106 106) u126 126),(R Z4817 u72 72),(R Z6831 u28 28)⟩,⟨(R (R Z1976 u70 70) u110 110),Z3496,(R (R Z5440 u86 86) u90 90),(R (R (R Z7651 u24 24) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7742,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u103 Z2057 103),Z3591,(R Z5480 u86 86)⟩,⟨(R u12 Z569 12),(R Z2456 u64 64),Z3884,(R (R (R Z5645 u90 90) u112 112) u126 126)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u96 96),(R (R Z2784 u86 86) u126 126),(R Z4539 u96 96),(R Z5812 u126 126)⟩,⟨(R u103 Z1796 103),Z3048,(R (R (R Z4854 u72 72) u96 96) u112 112),(R (R Z6984 u28 28) u70 70)⟩⟩,⟨⟨(R u65 Z126 65),Z2211,Z3677,(R Z5517 u90 90)⟩,⟨(R (R Z931 u86 86) u90 90),(R u49 Z2523 49),(R Z4046 u72 72),(R Z5699 u112 112)⟩,⟨(R Z1383 u28 28),(R u103 Z2833 103),(R Z4693 u112 112),(R Z5867 u112 112)⟩,⟨Z1846,(R (R Z3182 u30 30) u64 64),(R Z4890 u72 72),(R (R Z7231 u24 24) u74 74)⟩⟩,⟨⟨Z263,(R u12 Z2249 12),Z3764,Z5573⟩,⟨(R (R Z1015 u24 24) u28 28),(R u49 Z2591 49),(R Z4366 u86 86),(R Z5724 u96 96)⟩,⟨(R u29 Z1554 29),Z2946,(R (R (R Z4802 u72 72) u86 86) u96 96),(R (R Z6720 u28 28) u70 70)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z3335,(R (R Z5371 u96 96) u126 126),(R (R Z7565 u64 64) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),(R u45 Z2301 45),Z3859,(R (R Z5602 u90 90) u96 96)⟩,⟨(R (R Z1116 u24 24) u30 30),Z2734,(R Z4467 u90 90),Z5758⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3006,(R (R Z4824 u72 72) u126 126),Z6840⟩,⟨(R (R u103 Z2024 103) u111 111),Z3506,(R Z5451 u86 86),(R (R (R Z7666 u24 24) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z7831 u64 64) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,Z2083,Z3616,(R (R Z5500 u86 86) u112 112)⟩,⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z3998 u72 72) u90 90),(R (R Z5650 u90 90) u126 126)⟩,⟨(R u29 Z1266 29),Z2802,(R (R Z4546 u96 96) u126 126),(R Z5816 u126 126)⟩,⟨Z1819,(R (R Z3075 u28 28) u64 64),(R (R Z4858 u72 72) u96 96),(R Z7095 u24 24)⟩⟩,⟨⟨Z141,Z2229,Z3710,(R Z5521 u96 96)⟩,⟨Z941,(R u49 Z2531 49),(R Z4294 u112 112),(R Z5707 u126 126)⟩,⟨(R (R Z1409 u89 89) u95 95),(R (R Z2864 u24 24) u64 64),(R (R Z4703 u112 112) u126 126),Z5989⟩,⟨Z1857,(R Z3234 u64 64),(R (R (R Z4896 u72 72) u112 112) u126 126),(R Z7321 u28 28)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R u42 (R u12 Z2255 12) 42),Z3773,(R (R Z5579 u112 112) u126 126)⟩,⟨Z1032,(R u113 Z2615 113),(R Z4415 u126 126),(R (R Z5741 u96 96) u126 126)⟩,⟨(R u29 Z1566 29),(R u42 Z2962 42),(R (R Z4809 u72 72) u86 86),(R (R Z6753 u28 28) u74 74)⟩,⟨Z1945,Z3393,(R (R Z5420 u86 86) u96 96),(R (R (R Z7587 u28 28) u64 64) u128 128)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R u45 Z2310 45),Z3866,(R (R (R Z5606 u90 90) u96 96) u126 126)⟩,⟨Z1167,Z2744,Z4499,(R (R Z5781 u112 112) u126 126)⟩,⟨Z1712,Z3016,(R (R Z4834 u72 72) u90 90),Z6857⟩,⟨(R (R u103 Z2029 103) u111 111),Z3531,(R (R Z5458 u86 86) u96 96),(R (R (R Z7684 u24 24) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u109 Z2122 109),Z3620,(R (R Z5506 u86 86) u126 126)⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u113 Z2507 113),(R Z4025 u72 72),(R (R Z5661 u96 96) u126 126)⟩,⟨Z1327,(R u103 Z2816 103),Z4606,(R Z5858 u126 126)⟩,⟨Z1825,(R Z3100 u128 128),(R (R Z4866 u72 72) u126 126),(R Z7112 u24 24)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z2237 u111 111),Z3735,(R Z5533 u96 96)⟩,⟨Z983,(R u113 Z2555 113),(R (R Z4325 u86 86) u96 96),(R Z5714 u96 96)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R Z2888 u128 128),(R Z4714 u126 126),(R Z6353 u24 24)⟩,⟨Z1863,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R Z4901 u72 72) u126 126),(R (R Z7396 u64 64) u128 128)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R u12 Z2261 12),Z3821,(R Z5586 u126 126)⟩,⟨Z1037,Z2650,(R (R Z4427 u90 90) u96 96),(R (R (R Z5745 u96 96) u112 112) u126 126)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u42 Z2966 42),(R (R Z4813 u72 72) u90 90),(R (R Z6818 u24 24) u28 28)⟩,⟨(R Z1971 u110 110),Z3403,(R Z5430 u86 86),(R (R Z7634 u24 24) u28 28)⟩⟩,⟨⟨(R u12 Z521 12),(R u45 (R u42 Z2330 42) 45),Z3876,(R Z5614 u90 90)⟩,⟨Z1180,Z2750,(R Z4517 u96 96),(R Z5788 u126 126)⟩,⟨Z1751,Z3028,(R (R Z4838 u72 72) u96 96),(R (R (R Z6905 u24 24) u70 70) u74 74)⟩,⟨Z2044,Z3539,(R (R (R Z5462 u86 86) u96 96) u126 126),(R Z7706 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7732 u28 28) u64 64) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,Z2049,Z3572,(R Z5477 u86 86)⟩,⟨(R u79 Z557 79),(R u45 Z2383 45),Z3881,(R (R Z5638 u90 90) u112 112)⟩,⟨(R (R Z1200 u85 85) u95 95),Z2763,(R (R Z4535 u96 96) u112 112),(R (R Z5809 u112 112) u126 126)⟩,⟨(R Z1788 u39 39),Z3035,(R (R Z4849 u72 72) u96 96),(R (R Z6976 u24 24) u70 70)⟩⟩,⟨⟨(R u65 Z116 65),Z2189,Z3656,(R Z5511 u90 90)⟩,⟨Z894,(R u113 Z2517 113),(R Z4039 u72 72),Z5679⟩,⟨Z1375,(R u103 Z2823 103),Z4679,(R (R Z5864 u112 112) u126 126)⟩,⟨Z1837,(R u45 (R u29 Z3121 29) 45),(R (R Z4874 u72 72) u126 126),(R (R Z7176 u24 24) u74 74)⟩⟩,⟨⟨Z251,(R u42 Z2244 42),Z3761,(R Z5541 u96 96)⟩,⟨Z992,(R u49 Z2586 49),(R Z4354 u86 86),(R Z5721 u96 96)⟩,⟨(R u29 Z1476 29),(R u113 Z2921 113),(R Z4730 u126 126),Z6541⟩,⟨Z1871,Z3328,(R Z5358 u112 112),(R Z7516 u28 28)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z2294 u76 76) u106 106) u112 112),Z3853,(R Z5597 u90 90)⟩,⟨Z1102,Z2674,(R Z4454 u90 90),(R (R Z5750 u96 96) u126 126)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z2999,(R Z4820 u72 72),(R Z6832 u28 28)⟩,⟨(R u103 Z2006 103),Z3500,(R (R Z5442 u86 86) u90 90),(R (R (R Z7659 u24 24) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z7770,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u103 Z2059 103),Z3613,(R (R Z5494 u86 86) u112 112)⟩,⟨(R u12 Z574 12),(R Z2457 u16 16),Z3885,(R (R Z5646 u90 90) u112 112)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u96 96),(R (R Z2786 u86 86) u126 126),(R Z4542 u96 96),Z5813⟩,⟨(R u103 Z1808 103),Z3050,(R (R Z4855 u72 72) u96 96),(R (R (R (R Z6991 u28 28) u64 64) u70 70) u128 128)⟩⟩,⟨⟨(R u65 Z127 65),Z2212,Z3679,(R Z5518 u90 90)⟩,⟨(R Z932 u86 86),(R u49 Z2525 49),(R Z4254 u86 86),(R (R Z5700 u112 112) u126 126)⟩,⟨Z1394,Z2835,(R Z4695 u112 112),(R (R Z5868 u112 112) u126 126)⟩,⟨Z1848,(R Z3183 u30 30),(R (R Z4892 u72 72) u126 126),(R (R Z7233 u24 24) u74 74)⟩⟩,⟨⟨Z300,(R u12 Z2252 12),Z3765,Z5574⟩,⟨Z1016,(R u113 Z2612 113),(R Z4378 u96 96),(R (R Z5738 u96 96) u112 112)⟩,⟨(R u29 Z1555 29),Z2953,(R (R Z4803 u72 72) u86 86),(R Z6736 u24 24)⟩,⟨Z1924,Z3337,(R (R Z5410 u112 112) u126 126),(R (R Z7567 u24 24) u28 28)⟩⟩,⟨⟨Z429,(R u45 Z2302 45),Z3860,(R (R (R Z5603 u90 90) u96 96) u112 112)⟩,⟨(R (R Z1117 u24 24) u30 30),Z2736,(R Z4470 u96 96),(R Z5759 u126 126)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3009,(R Z4825 u72 72),Z6842⟩,⟨(R (R u103 Z2025 103) u111 111),Z3512,(R Z5453 u86 86),(R (R (R Z7672 u24 24) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z7841 u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u45 (R u42 Z2084 42) 45),Z3617,(R (R (R Z5501 u86 86) u112 112) u126 126)⟩,⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z2461 u16 16) u64 64),(R Z4002 u72 72),(R Z5653 u96 96)⟩,⟨Z1315,Z2805,(R (R Z4547 u96 96) u126 126),(R Z5854 u112 112)⟩,⟨Z1821,(R (R Z3077 u28 28) u64 64),(R Z4859 u72 72),(R (R Z7107 u24 24) u28 28)⟩⟩,⟨⟨(R u12 Z158 12),Z2231,Z3716,Z5526⟩,⟨Z958,(R u49 Z2532 49),Z4298,(R Z5708 u96 96)⟩,⟨(R Z1410 u89 89),Z2870,(R Z4706 u112 112),Z5993⟩,⟨Z1859,(R Z3235 u64 64),(R Z4898 u72 72),(R Z7335 u24 24)⟩⟩,⟨⟨(R u103 Z342 103),(R u42 (R u12 Z2257 12) 42),Z3774,(R Z5580 u112 112)⟩,⟨Z1033,(R u113 Z2617 113),Z4418,(R Z5742 u96 96)⟩,⟨(R u29 Z1568 29),(R u42 Z2963 42),(R (R Z4810 u72 72) u86 86),(R Z6767 u24 24)⟩,⟨Z1947,Z3395,(R Z5422 u86 86),(R (R Z7622 u64 64) u128 128)⟩⟩,⟨⟨Z512,(R u45 Z2312 45),Z3868,(R (R Z5607 u90 90) u96 96)⟩,⟨(R Z1169 u24 24),Z2745,(R Z4506 u126 126),(R Z5782 u112 112)⟩,⟨(R u42 Z1723 42),Z3018,(R (R Z4835 u72 72) u90 90),(R (R Z6882 u64 64) u128 128)⟩,⟨Z2030,Z3533,(R (R (R Z5459 u86 86) u96 96) u112 112),(R (R (R Z7686 u24 24) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u42 Z2151 42),Z3633,(R Z5507 u86 86)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u113 Z2508 113),(R Z4026 u72 72),Z5663⟩,⟨(R (R Z1328 u28 28) u30 30),Z2818,Z4610,Z5859⟩,⟨Z1828,Z3102,(R Z4867 u72 72),(R Z7116 u24 24)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z2240 u111 111),Z3756,(R Z5536 u96 96)⟩,⟨Z984,(R u113 Z2556 113),(R (R Z4326 u86 86) u96 96),(R (R Z5715 u96 96) u126 126)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),(R Z2890 u128 128),(R Z4715 u126 126),(R Z6355 u24 24)⟩,⟨Z1864,(R (R (R (R Z3260 u95 95) u111 111) u125 125) u128 128),(R (R Z4903 u72 72) u126 126),(R (R Z7501 u24 24) u28 28)⟩⟩,⟨⟨Z354,Z2276,Z3823,(R Z5588 u90 90)⟩,⟨Z1040,Z2651,(R Z4434 u90 90),(R (R Z5746 u96 96) u112 112)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R Z2994 u90 90) u126 126),(R Z4814 u72 72),(R Z6821 u24 24)⟩,⟨(R (R Z1972 u70 70) u110 110),Z3432,(R (R (R Z5432 u86 86) u90 90) u96 96),(R (R Z7635 u24 24) u28 28)⟩⟩,⟨⟨(R u12 Z522 12),(R u45 Z2331 45),Z3877,(R (R Z5615 u90 90) u126 126)⟩,⟨Z1193,Z2751,(R Z4518 u96 96),Z5803⟩,⟨Z1757,Z3029,(R Z4839 u72 72),(R (R Z6947 u24 24) u70 70)⟩,⟨Z2045,Z3540,(R (R Z5463 u86 86) u96 96),(R (R (R Z7711 u28 28) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z7733,(R u65 Z22 65),(R u65 Z22 65)⟩,Z2050,Z3575,(R Z5478 u86 86)⟩,⟨(R Z562 u76 76),(R u45 Z2385 45),Z3882,(R (R Z5643 u90 90) u112 112)⟩,⟨Z1234,Z2772,(R (R Z4536 u96 96) u112 112),(R Z5810 u112 112)⟩,⟨Z1789,Z3044,(R (R Z4850 u72 72) u96 96),(R (R Z6979 u24 24) u70 70)⟩⟩,⟨⟨(R u65 Z117 65),Z2209,Z3672,(R Z5512 u90 90)⟩,⟨Z908,(R u113 Z2519 113),(R (R Z4042 u72 72) u126 126),(R Z5693 u112 112)⟩,⟨Z1380,(R u103 Z2827 103),(R Z4687 u126 126),(R Z5865 u112 112)⟩,⟨Z1840,(R (R Z3180 u30 30) u64 64),(R Z4875 u72 72),(R (R Z7203 u24 24) u74 74)⟩⟩,⟨⟨Z259,(R u42 (R u12 Z2246 12) 42),Z3762,(R Z5557 u126 126)⟩,⟨Z993,(R u49 Z2588 49),(R Z4358 u86 86),(R Z5722 u96 96)⟩,⟨(R u29 Z1477 29),(R u113 Z2927 113),(R Z4731 u126 126),Z6573⟩,⟨(R u109 (R u103 Z1899 103) 109),Z3331,(R Z5364 u96 96),(R (R (R Z7521 u28 28) u64 64) u128 128)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R u45 Z2297 45),Z3854,(R (R Z5598 u90 90) u96 96)⟩,⟨Z1105,(R u49 Z2682 49),(R (R Z4462 u90 90) u126 126),(R (R Z5752 u96 96) u126 126)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3004,(R Z4822 u72 72),(R (R (R Z6838 u28 28) u64 64) u128 128)⟩,⟨(R u103 Z2013 103),Z3501,(R (R Z5443 u86 86) u96 96),(R Z7661 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7795 u64 64) u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u103 Z2062 103),Z3614,(R Z5498 u86 86)⟩,⟨(R u12 Z580 12),(R (R Z2458 u16 16) u64 64),(R Z3986 u72 72),(R (R Z5648 u90 90) u126 126)⟩,⟨(R u29 Z1255 29),Z2787,(R Z4543 u96 96),(R Z5814 u126 126)⟩,⟨Z1815,Z3052,(R (R Z4856 u72 72) u96 96),(R (R (R Z7035 u64 64) u70 70) u128 128)⟩⟩,⟨⟨(R u65 Z129 65),Z2214,Z3690,(R (R Z5519 u90 90) u126 126)⟩,⟨(R (R Z934 u86 86) u90 90),(R u49 Z2526 49),(R Z4270 u96 96),(R Z5701 u112 112)⟩,⟨Z1396,Z2840,(R Z4698 u112 112),(R Z5871 u126 126)⟩,⟨Z1853,Z3211,(R Z4893 u72 72),(R (R Z7235 u24 24) u74 74)⟩⟩,⟨⟨Z306,(R u42 Z2253 42),Z3767,Z5576⟩,⟨Z1017,(R u113 Z2613 113),(R Z4402 u112 112),(R Z5739 u96 96)⟩,⟨(R u29 Z1557 29),(R u42 Z2958 42),(R (R Z4804 u72 72) u86 86),(R Z6737 u28 28)⟩,⟨Z1937,Z3339,(R Z5411 u112 112),(R Z7570 u24 24)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),(R u45 Z2303 45),Z3861,(R (R Z5604 u90 90) u96 96)⟩,⟨(R (R Z1119 u24 24) u30 30),Z2742,(R Z4493 u112 112),Z5760⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3011,(R (R (R Z4827 u72 72) u90 90) u96 96),Z6848⟩,⟨(R (R u103 Z2027 103) u111 111),Z3527,(R (R Z5454 u86 86) u96 96),(R Z7679 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u45 (R u42 Z2090 42) 45),Z3618,(R (R Z5502 u86 86) u112 112)⟩,⟨(R u45 (R u29 Z637 29) 45),(R u49 Z2505 49),(R (R Z4006 u72 72) u96 96),(R Z5654 u96 96)⟩,⟨Z1316,(R Z2810 u39 39),(R Z4550 u96 96),(R (R Z5855 u112 112) u126 126)⟩,⟨Z1822,Z3088,(R Z4864 u72 72),(R Z7108 u24 24)⟩⟩,⟨⟨(R u12 Z159 12),Z2235,Z3719,(R Z5527 u112 112)⟩,⟨Z960,(R u113 Z2553 113),(R Z4306 u126 126),(R Z5711 u96 96)⟩,⟨(R (R Z1412 u89 89) u95 95),Z2876,Z4710,Z6001⟩,⟨Z1860,Z3237,(R (R Z4899 u72 72) u126 126),(R Z7336 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),(R u42 (R u12 Z2258 12) 42),Z3793,(R Z5582 u126 126)⟩,⟨Z1035,Z2628,(R Z4422 u90 90),(R (R Z5743 u96 96) u112 112)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u28 28) u30 30),Z2964,(R (R (R Z4811 u72 72) u86 86) u126 126),(R Z6807 u28 28)⟩,⟨Z1948,Z3397,(R (R Z5426 u86 86) u112 112),(R (R Z7631 u64 64) u128 128)⟩⟩,⟨⟨(R u12 Z515 12),(R u109 Z2322 109),Z3874,(R (R Z5612 u90 90) u112 112)⟩,⟨(R Z1170 u24 24),Z2748,Z4510,(R Z5784 u126 126)⟩,⟨Z1735,Z3023,(R (R (R Z4836 u72 72) u90 90) u126 126),(R (R Z6889 u24 24) u70 70)⟩,⟨Z2041,Z3534,(R (R Z5460 u86 86) u96 96),(R (R (R Z7687 u24 24) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u42 Z2157 42),Z3642,(R (R Z5508 u86 86) u126 126)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u113 Z2510 113),(R Z4027 u72 72),(R Z5675 u112 112)⟩,⟨(R (R Z1329 u28 28) u30 30),(R u103 Z2819 103),(R Z4614 u126 126),(R Z5860 u126 126)⟩,⟨Z1830,(R Z3103 u128 128),(R Z4870 u72 72),(R (R (R Z7117 u24 24) u64 64) u128 128)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z2241 u111 111),Z3758,(R (R Z5537 u96 96) u112 112)⟩,⟨Z985,(R u113 Z2557 113),(R (R Z4327 u86 86) u96 96),(R Z5716 u96 96)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),(R Z2891 u128 128),Z4718,(R (R (R Z6489 u24 24) u64 64) u128 128)⟩,⟨Z1865,(R (R (R (R Z3261 u95 95) u111 111) u125 125) u128 128),(R (R Z5316 u86 86) u96 96),(R Z7507 u24 24)⟩⟩,⟨⟨Z357,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3827,(R (R Z5593 u90 90) u112 112)⟩,⟨(R u29 Z1044 29),Z2671,(R (R Z4449 u90 90) u112 112),(R Z5747 u96 96)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R Z2995 u90 90) u106 106) u126 126),(R (R Z4815 u72 72) u96 96),(R Z6822 u24 24)⟩,⟨(R (R Z1974 u70 70) u110 110),Z3434,(R (R (R Z5438 u86 86) u90 90) u112 112),(R (R Z7636 u24 24) u28 28)⟩⟩,⟨⟨(R u79 Z551 79),(R u45 Z2332 45),Z3878,(R Z5616 u90 90)⟩,⟨(R (R Z1195 u85 85) u95 95),Z2752,(R Z4531 u96 96),Z5806⟩,⟨(R Z1762 u106 106),Z3031,(R Z4840 u72 72),(R (R Z6959 u24 24) u70 70)⟩,⟨Z2046,Z3564,(R Z5472 u86 86),(R (R (R Z7717 u28 28) u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13019 ok13019)
