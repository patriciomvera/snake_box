import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s23204 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139647641436176) (lf 57349) (lf 57349)) (node (lf 15637733541) (lf 1130500273425743892) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874249) (lf 130855843250256) (lf 57729796874249) (lf 57729796874249)) (lf 1067481769849749676)) (node (node (lf 9731907719) (lf 139648580960286) (lf 9731907719) (lf 9731907719)) (node (lf 91277957943850287122169894) (lf 1071946881670430756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1071978771065159822) (lf 2105591)) (node (node (lf 11745222795) (lf 9371765731446508404766) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 1130531063107223622) (lf 65424633159703) (lf 65424633159703)) (lf 1558297153620230170) (lf 3359007)) (node (node (lf 100615985488019) (lf 1130533257969762312) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523358271) (lf 91268994875406) (lf 8523358271) (lf 8523358271)) (lf 7315693605) (lf 3375457))) (node (node (node (lf 1409359877) (lf 7527046280379342618640) (lf 1409359877) (lf 1409359877)) (node (lf 828759099600830600) (lf 792718756635082774) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490495625) (lf 8560226106682844512324) (lf 13490495625) (lf 13490495625)) (lf 1144045712696983726)) (node (node (lf 42333143932939) (lf 105565196386356) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369121227842879504) (lf 1130533259983028262) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 7718215763) (lf 2089087)) (node (node (lf 44533509398537) (lf 7527172396562072010796) (lf 44533509398537) (lf 44533509398537)) (node (lf 12416639157) (lf 1130533264412213352) (lf 12416639157) (lf 12416639157)) (lf 15101305037) (lf 3375405)) (node (node (lf 1302683) (lf 882790748511567884) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 127553281785876) (lf 17114325151) (lf 17114325151)) (lf 7047274567) (lf 3342697))) (node (node (node (lf 11074183301) (lf 7379562399781945344016) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 11141341222) (lf 26941055082509) (lf 26941055082509)) (lf 59928551661581) (lf 16443662549)) (node (node (lf 112709673787525) (lf 1638472) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282405043) (lf 1130533260654116912) (lf 12282405043) (lf 12282405043)) (lf 16443416773) (lf 3219847)) (node (node (lf 936845489248256136) (lf 7379562419573154644020) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 2056381) (lf 81372987424776) (lf 2056381) (lf 2056381)) (lf 17114587351) (lf 3473723)) (node (node (lf 999886538786652302) (lf 1130485979371716622) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940565911115702276) (lf 107763280150566) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16577781927) (lf 3309941))) (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486564) (lf 15973179502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8707854109071898132620) (lf 17114783987)) (node (node (lf 25840603766799) (lf 7895918118056491204636) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 1130538758749208632) (lf 134702591025317) (lf 134702591025317)) (lf 16577650887) (lf 3326217)) (node (node (lf 117108525670547) (lf 1130481580922486792) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094074925) (lf 7674737322161552801800) (lf 4094074925) (lf 4094074925)) (lf 942183) (lf 3227975)) (node (node (lf 125905692565637) (lf 1130531059349127182) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736550504451858438) (lf 127555697705016) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040943819) (lf 3539325)))) (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (node (lf 12416508041) (lf 1130512368053829652) (lf 12416508041) (lf 12416508041)) (node (lf 13490512069) (lf 130857453863016) (lf 13490512069) (lf 13490512069)) (lf 1957999)) (node (node (lf 13490004101) (lf 105564659515436) (lf 13490004101) (lf 13490004101)) (node (lf 131403384971407) (lf 140748495478820) (lf 131403384971407) (lf 131403384971407)) (lf 53331750395977) (lf 2007273)) (node (node (lf 11745353871) (lf 112160789856286) (lf 11745353871) (lf 11745353871)) (node (lf 135801968320663) (lf 1098987171132375110) (lf 135801968320663) (lf 135801968320663)) (lf 2056413) (lf 3178789)) (node (node (lf 118208171532423) (lf 1130538755527983112) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 114358739402766) (lf 4228243487) (lf 4228243487)) (lf 15906709733) (lf 3514795))) (node (node (node (lf 2483134469) (lf 7379481334988652527632) (lf 2483134469) (lf 2483134469)) (node (lf 1044936280432230536) (lf 1130511268676403222) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 7181279307) (lf 13651122103080490516530)) (node (node (lf 42333143932933) (lf 139650057355316) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318524526737) (lf 1130537658029604902) (lf 97318524526737) (lf 97318524526737)) (lf 16309215443) (lf 9445881521099734106334)) (node (node (lf 97316511015053) (lf 139649520484396) (lf 97316511015053) (lf 97316511015053)) (node (lf 1515703) (lf 1130537662458789992) (lf 1515703) (lf 1515703)) (lf 14832738461) (lf 3178801)) (node (node (lf 1279055281468424204) (lf 1130517865075179532) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1441187619047702576) (lf 91269531746326) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449927719) (lf 3244397))) (node (node (node (lf 1006706695) (lf 7527172381168909221904) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238059478307651596) (lf 16845832248) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 130305886871693) (lf 1103514964915290292)) (node (node (lf 95118293049477) (lf 1671244) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308953267) (lf 1107982275759226928) (lf 16308953267) (lf 16308953267)) (lf 121510330671253) (lf 3293443)) (node (node (lf 3422740499) (lf 117659824472116) (lf 3422740499) (lf 3422740499)) (node (lf 2056383) (lf 91268592222216) (lf 2056383) (lf 2056383)) (lf 17114587295) (lf 3375425)) (node (node (lf 1351717) (lf 747682759824424974) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 129753513033766) (lf 125908377247941) (lf 125908377247941)) (lf 1621353597059760200) (lf 3252619))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 16846340214) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16040730827) (lf 17114783959)) (node (node (lf 9961448974183116652550) (lf 94568469331996) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759956) (lf 1130517868833275972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 135804116066455) (lf 3244303)) (node (node (lf 954848892909928580) (lf 10402988040) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 499757) (lf 78074720927756) (lf 499757) (lf 499757)) (lf 1990885) (lf 3457353)) (node (node (lf 1324114369164197927) (lf 1098963530759962638) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 14430036103) (lf 114362363281476) (lf 14430036103) (lf 14430036103)) (lf 7315742797) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 6715326490739862650896) (lf 1138821) (lf 1138821)) (node (lf 11879620745) (lf 1130533258775068692) (lf 11879620745) (lf 11879620745)) (node (lf 114912455614601) (lf 17181802604) (lf 114912455614601) (lf 114912455614601)) (lf 1648386740300103726)) (node (node (lf 1006739467) (lf 139649520484396) (lf 1006739467) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 882796796832153638) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1513262256791027728) (lf 2105529)) (node (node (lf 26939175854093) (lf 6641611587432091074604) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076626847213796245654) (lf 140750777180230) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056415) (lf 3309861)) (node (node (lf 963857191810515078) (lf 1130484879725854732) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575599) (lf 135249460641806) (lf 12953575599) (lf 12953575599)) (lf 15906676901) (lf 3228003))) (node (node (node (lf 4630814725) (lf 6715425569931664982032) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 1044920335768289302) (lf 11745468587) (lf 11745468587)) (lf 13758980235) (lf 9224480056519836713138)) (node (node (lf 86321394720907) (lf 1490998) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879686289) (lf 882802294390292528) (lf 11879686289) (lf 11879686289)) (lf 64327135043605) (lf 17249067233)) (node (node (lf 97316510998665) (lf 7896026214343152943150) (lf 97316510998665) (lf 97316510998665)) (node (lf 1581241) (lf 1130534364192292972) (lf 1581241) (lf 1581241)) (lf 6510338079) (lf 3195187)) (node (node (lf 990895282651873428) (lf 1071941932861472780) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 135249997512726) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040927463) (lf 3244399))) (node (node (node (lf 1543626759) (lf 112159850332176) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511141) (lf 16845946950) (lf 103915728511141) (lf 103915728511141)) (lf 130306960662733) (lf 69826975162455)) (node (node (lf 6346382602072256233604) (lf 1753174) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325255864371) (lf 891813891691561016) (lf 64325255864371) (lf 64325255864371)) (lf 65426781003799) (lf 3416479)) (node (node (lf 14161207443) (lf 139650191573046) (lf 14161207443) (lf 14161207443)) (node (lf 1400987) (lf 108860778528776) (lf 1400987) (lf 1400987)) (lf 193520556818512) (lf 3547567)) (node (node (lf 10773348927599370608644) (lf 1130504671069667342) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 954875284611965060) (lf 101166881374256) (lf 954875284611965060) (lf 954875284611965060)) (lf 197919140266056) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 95668115193886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060971) (lf 792723704772952100) (lf 61026184060971) (lf 61026184060971)) (lf 16040681671) (lf 140204310421719)) (node (node (lf 87420906365063) (lf 109961632350236) (lf 87420906365063) (lf 87420906365063)) (node (lf 1499191) (lf 1071964473856475204) (lf 1499191) (lf 1499191)) (lf 1761493) (lf 3162391)) (node (node (lf 1237015) (lf 1130504670667014152) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 114358605185036) (lf 12953559197) (lf 12953559197)) (lf 133056612319460) (lf 3490125)) (node (node (lf 12282290311) (lf 140747018035214) (lf 12282290311) (lf 12282290311)) (node (lf 57729259987013) (lf 17181474884) (lf 57729259987013) (lf 57729259987013)) (lf 7315693613) (lf 94567664025616)))) (node (node (node (node (lf 1204363) (lf 86871082516496) (lf 1204363) (lf 1204363)) (node (lf 15637717129) (lf 1130538756333289492) (lf 15637717129) (lf 15637717129)) (node (lf 14027399365) (lf 17181868148) (lf 14027399365) (lf 14027399365)) (lf 16040943791)) (node (node (lf 11476787339) (lf 116559910174766) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622125) (lf 936839992360697894) (lf 35737416622125) (lf 35737416622125)) (lf 14027399313) (lf 2056435)) (node (node (lf 44533509398543) (lf 7822230229749414133804) (lf 44533509398543) (lf 44533509398543)) (node (lf 1405158271937331252) (lf 1071971070926241872) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 1728667) (lf 3227943)) (node (node (lf 1269787) (lf 747682759690207244) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 101165002326036) (lf 12819292319) (lf 12819292319)) (lf 9003074085041038983332) (lf 3211625))) (node (node (node (lf 13221568645) (lf 98965710602256) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981860438154) (lf 1130537656955863062) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 44535388921925) (lf 64329148440629)) (node (node (lf 112710479093899) (lf 117660629778496) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466419) (lf 936845489918836784) (lf 1466419) (lf 1466419)) (lf 134704470319301) (lf 141304291655872)) (node (node (lf 792713258540826760) (lf 112161863598126) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1564861) (lf 1130538762373087342) (lf 1564861) (lf 1564861)) (lf 1843423) (lf 3277113)) (node (node (lf 10551960965571011592206) (lf 1107970729880502284) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 108862657576996) (lf 1613893) (lf 1613893)) (lf 16577847527) (lf 3482023))) (node (node (node (lf 4764917767) (lf 139647641436176) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577741) (lf 16846225512) (lf 130304007577741) (lf 130304007577741)) (lf 130306960629901) (lf 13798732086116386390070)) (node (node (lf 7527046286980775231620) (lf 6641539521041959993372) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 1130531062167699512) (lf 64325255864341) (lf 64325255864341)) (lf 16577650899) (lf 3211529)) (node (node (lf 29139004465157) (lf 116561923440716) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362575925) (lf 17180983304) (lf 4362575925) (lf 4362575925)) (lf 1153045214564942032) (lf 3293509)) (node (node (lf 12148056197) (lf 1130512367651176462) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 135251742343216) (lf 1630279) (lf 1630279)) (lf 1908965) (lf 3391869))) (node (node (node (lf 9740205138888510980100) (lf 112160789856286) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 891802896575283236) (lf 25841409253391) (lf 25841409253391)) (lf 16040648847) (lf 9372058511608756486326)) (node (node (lf 10671497359) (lf 95668115193886) (lf 10671497359) (lf 10671497359)) (node (lf 65424767508519) (lf 1130538759554515012) (lf 65424767508519) (lf 65424767508519)) (lf 1745097) (lf 3375389)) (node (node (lf 47832447049751) (lf 1130512367248523272) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 7674584201973245181964) (lf 1564735) (lf 1564735)) (lf 7047258181) (lf 3424599)) (node (node (lf 1035927981531652230) (lf 738675560972320788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259986953) (lf 130855172161606) (lf 57729259986953) (lf 57729259986953)) (lf 130307900154029) (lf 105562780467216))))) (node (node (node (node (node (lf 90117) (lf 5829873768000938803216) (lf 90117) (lf 90117)) (node (lf 12416589991) (lf 1130504671472320532) (lf 12416589991) (lf 12416589991)) (node (lf 12101424440460528091144) (lf 134154378182736) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 130307833036972)) (node (node (lf 110510650499207) (lf 95669054717996) (lf 110510650499207) (lf 110510650499207)) (node (lf 91277957943850287122169870) (lf 1098968479434702884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1071978771065127054) (lf 2023657)) (node (node (lf 96217938911367) (lf 105563719991326) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 1130533262130511942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827037) (lf 3408159)) (node (node (lf 118208171532435) (lf 1071941932593037320) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 96766553096206) (lf 4228309039) (lf 4228309039)) (lf 7852564549) (lf 3408225))) (node (node (node (lf 2483101701) (lf 94567664025616) (lf 2483101701) (lf 2483101701)) (node (lf 1044936280432230564) (lf 1130500273559961622) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128106595131529) (lf 1153049061109858372) (lf 128106595131529) (lf 128106595131529)) (lf 1990771)) (node (node (lf 24740957921293) (lf 109963242962996) (lf 24740957921293) (lf 24740957921293)) (node (lf 1369129474381430800) (lf 1071947981182058534) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 14430150867) (lf 1720444884563509310)) (node (node (lf 10035389090457605750796) (lf 109962706092076) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12416639157) (lf 1071984265065775208) (lf 12416639157) (lf 12416639157)) (lf 15101304989) (lf 3457325)) (node (node (lf 1269907) (lf 891797947766325260) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 134150351650836) (lf 1581121) (lf 1581121)) (lf 7047274535) (lf 3506539))) (node (node (node (lf 13221666949) (lf 7527136352371890192400) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 16845684774) (lf 59926672416805) (lf 59926672416805)) (lf 12249124497688531386380) (lf 16443662517)) (node (node (lf 95118293082253) (lf 139651399532616) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170899) (lf 1071953478740197424) (lf 12148170899) (lf 12148170899)) (lf 14295802005) (lf 3227907)) (node (node (lf 936845489248239752) (lf 105565196386356) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1564851) (lf 82472499068936) (lf 1564851) (lf 1564851)) (lf 14967038111) (lf 3506491)) (node (node (lf 999903581552459926) (lf 10403037198) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747322053) (lf 108862791794726) (lf 117111747322053) (lf 117111747322053)) (lf 15503777959) (lf 3342709))) (node (node (node (lf 13355786375) (lf 105563585773596) (lf 13355786375) (lf 13355786375)) (node (lf 8707655931444491223180) (lf 16846323828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8707854107422429315212) (lf 16577880279)) (node (node (lf 25840603750407) (lf 86871887822876) (lf 25840603750407) (lf 25840603750407)) (node (lf 134702322458773) (lf 891820488761327684) (lf 134702322458773) (lf 134702322458773)) (lf 14430036119) (lf 3195149)) (node (node (lf 99516339626117) (lf 698139315229851656) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 1153030365385375752) (lf 4094074909) (lf 4094074909)) (lf 1594336947366314084) (lf 3260743)) (node (node (lf 1026919682631049348) (lf 1130533258372415502) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468229559387742214) (lf 135252279214136) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16040943787) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 9371648630159615164432) (lf 155659) (lf 155659)) (node (lf 15637880999) (lf 936833944576983060) (lf 15637880999) (lf 15637880999)) (node (lf 128106595147973) (lf 135255500439656) (lf 128106595147973) (lf 128106595147973)) (lf 69826438324271)) (node (node (lf 13490069641) (lf 112161729380396) (lf 13490069641) (lf 13490069641)) (node (lf 131403384938639) (lf 792724804284579878) (lf 131403384938639) (lf 131403384938639)) (lf 53331750395921) (lf 2007225)) (node (node (lf 6420178585566483398790) (lf 116558836432926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010591510958326464662) (lf 1130537660177088582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810587) (lf 3195173)) (node (node (lf 118209782210711) (lf 140754333794312) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 127552879132686) (lf 8523341871) (lf 8523341871)) (lf 15638241477) (lf 3539297))) (node (node (node (lf 4630618117) (lf 7527055287578597376016) (lf 4630618117) (lf 4630618117)) (node (lf 1044936280432214152) (lf 891797948437413910) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 1486246156249423882) (lf 16577896691)) (node (node (lf 42334217805837) (lf 105565330604086) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460911) (lf 1130538757541249062) (lf 12953460911) (lf 12953460911)) (lf 14430134419) (lf 9445881521099733975230)) (node (node (lf 114908697059469) (lf 7527082325669036064814) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526453) (lf 1108013062084804712) (lf 12953526453) (lf 12953526453)) (lf 1008927826794610844) (lf 3211569)) (node (node (lf 121506572181645) (lf 1044920335097200652) (lf 121506572181645) (lf 121506572181645)) (node (lf 1441187619047669808) (lf 96767089967126) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7986798663) (lf 3309933))) (node (node (node (lf 1543577607) (lf 7822320286348798918672) (lf 1543577607) (lf 1543577607)) (node (lf 97318390292645) (lf 13154607172) (lf 97318390292645) (lf 97318390292645)) (lf 121510062301381) (lf 2023543)) (node (node (lf 112710479093893) (lf 139651667968076) (lf 112710479093893) (lf 112710479093893)) (node (lf 1089971177462849682) (lf 1130538758212337712) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 134704470204565) (lf 3318163)) (node (node (lf 10134659219) (lf 139650057355316) (lf 10134659219) (lf 10134659219)) (node (lf 1466539) (lf 96766150443016) (lf 1466539) (lf 1466539)) (lf 1843297) (lf 3408193)) (node (node (lf 1315106070263595045) (lf 1130494775464869902) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 117111747289221) (lf 134151559610406) (lf 117111747289221) (lf 117111747289221)) (lf 197919140266084) (lf 3277175))) (node (node (node (lf 11208417415) (lf 1277980) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 2097307) (lf 1433647) (lf 1433647)) (lf 16040730823) (lf 17114783927)) (node (node (lf 87420906365067) (lf 95667980976156) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002839869819446395028) (lf 1044942876092203076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9076798001593970114710) (lf 3457297)) (node (node (lf 954862087519248530) (lf 16845438984) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 499741) (lf 81373255860236) (lf 499741) (lf 499741)) (lf 1925351) (lf 3244363)) (node (node (lf 1324114368627269638) (lf 1130537656418992142) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1035945575462789254) (lf 127556503011396) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7315742765) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 7084261372214724771856) (lf 1204357) (lf 1204357)) (node (lf 15637815461) (lf 1071941933398343700) (lf 15637815461) (lf 15637815461)) (node (lf 15638012103) (lf 135255903092846) (lf 15638012103) (lf 15638012103)) (lf 1648386740300070958)) (node (node (lf 5033287691) (lf 98967723868206) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959783715651726) (lf 1130511269750145062) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14027432137) (lf 1908921)) (node (node (lf 44531361898509) (lf 7527055302971760164908) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651826838) (lf 140754334302278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1826971) (lf 3326245)) (node (node (lf 963870386419851410) (lf 698140415009931276) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953575583) (lf 17181032462) (lf 12953575583) (lf 12953575583)) (lf 16443547845) (lf 3309923))) (node (node (node (lf 9463472261) (lf 7084360451406527102992) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 1130531059885998102) (lf 11611234443) (lf 11611234443)) (lf 1925323) (lf 2007157)) (node (node (lf 95117487743115) (lf 139650191573046) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751766673) (lf 1130511270421233712) (lf 106114751766673) (lf 106114751766673)) (lf 1531287650685304852) (lf 17249067201)) (node (node (lf 114908697043081) (lf 9371765740242601426990) (lf 114908697043081) (lf 114908697043081)) (node (lf 516157) (lf 1130537662727225452) (lf 516157) (lf 516157)) (lf 8523604055) (lf 3424567)) (node (node (lf 990895282651873420) (lf 1130534357749841932) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151792) (lf 17181098006) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16577798375) (lf 3285391))) (node (node (node (lf 2617368583) (lf 116557896908816) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 13959913552) (lf 97318390243469) (lf 97318390243469)) (lf 121510062301325) (lf 69826975162423)) (node (node (lf 7526974222789667537028) (lf 139652339056726) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 1130512370469748792) (lf 64324987412501) (lf 64324987412501)) (lf 65426780905495) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 116561118134336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056363) (lf 114358336749576) (lf 2056363) (lf 2056363)) (lf 23623114832) (lf 3178821)) (node (node (lf 12148121765) (lf 882790748645785614) (lf 12148121765) (lf 12148121765)) (node (lf 1026932878649892996) (lf 107763951239216) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 197919140249672) (lf 3187075))) (node (node (node (lf 1122313) (lf 98966650126366) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 828752501791981604) (lf 26941189316623) (lf 26941189316623)) (lf 13624729743) (lf 140204310421687)) (node (node (lf 96216999387271) (lf 116558702215196) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772796951) (lf 1130534361507938372) (lf 31339772796951) (lf 31339772796951)) (lf 1843415) (lf 3211543)) (node (node (lf 30238650327059) (lf 882790748243132424) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685058221) (lf 129751768203276) (lf 12685058221) (lf 12685058221)) (lf 1876069) (lf 3244369)) (node (node (lf 15503515783) (lf 1130485979774369812) (lf 15503515783) (lf 15503515783)) (node (lf 40136939708425) (lf 114362497499206) (lf 40136939708425) (lf 40136939708425)) (lf 59930162339885) (lf 95667175669776)))) (node (node (node (node (lf 80273610948740) (lf 6420241635954756255760) (lf 80273610948740) (lf 80273610948740)) (node (lf 12416589961) (lf 16845553686) (lf 12416589961) (lf 12416589961)) (node (lf 128107132035269) (lf 17181884534) (lf 128107132035269) (lf 128107132035269)) (lf 17114718439)) (node (node (lf 13624270987) (lf 1425454) (lf 13624270987) (lf 13624270987)) (node (lf 26941189365777) (lf 1130517866820010022) (lf 26941189365777) (lf 26941189365777)) (lf 15101206673) (lf 2056427)) (node (node (lf 26939175837705) (lf 98967589650476) (lf 26939175837705) (lf 26939175837705)) (node (lf 171527639580724) (lf 1130534362313244752) (lf 171527639580724) (lf 171527639580724)) (lf 2056395) (lf 3260711)) (node (node (lf 237595) (lf 1130494775330652172) (lf 237595) (lf 237595)) (node (lf 17114325175) (lf 107762072190996) (lf 17114325175) (lf 17114325175)) (lf 1892455) (lf 3228009))) (node (node (node (lf 10000375941) (lf 9371756716550672252944) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1130538756467507222) (lf 1417261) (lf 1417261)) (lf 59928820162629) (lf 7852564533)) (node (node (lf 112711552835723) (lf 1572928) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691421747) (lf 1130517867491098672) (lf 3691421747) (lf 3691421747)) (lf 117112149942421) (lf 3162371)) (node (node (lf 936828446616682632) (lf 139649654702126) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548467) (lf 1130538762775740532) (lf 1548467) (lf 1548467)) (lf 17114603743) (lf 3326265)) (node (node (lf 10551960982613777399830) (lf 1130538755796418572) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 114360215797796) (lf 46734412161093) (lf 46734412161093)) (lf 16040911047) (lf 3539315))) (node (node (node (lf 4765048839) (lf 86871887822876) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884133) (lf 15838576667) (lf 130304812884133) (lf 130304812884133)) (lf 8707854109071898132676) (lf 13798732086116386258998)) (node (node (lf 7527046286980976582788) (lf 6715326497336932417564) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64324987297813) (lf 1130533261190987832) (lf 64324987297813) (lf 64324987297813)) (lf 14430134423) (lf 3227913)) (node (node (lf 46732801187861) (lf 698134917183275016) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575917) (lf 7305658325498614562824) (lf 4362575917) (lf 4362575917)) (lf 843877) (lf 3342661)) (node (node (lf 15369412773) (lf 936833944174329870) (lf 15369412773) (lf 15369412773)) (node (lf 1468229559387750471) (lf 17181311024) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 7449976939) (lf 3416479))) (node (node (node (lf 1188989884648439812) (lf 116558836432926) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61026049810447) (lf 1130512369127571492) (lf 61026049810447) (lf 61026049810447)) (lf 1071978771065159878) (lf 2023669)) (node (node (lf 11745239183) (lf 7379508364282998194206) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508503) (lf 936857584546742342) (lf 65424767508503) (lf 65424767508503)) (lf 1843401) (lf 3391773)) (node (node (lf 10256777044239291965458) (lf 936833943771676680) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362592311) (lf 81373390077966) (lf 4362592311) (lf 4362592311)) (lf 7047258149) (lf 3391835)) (node (node (lf 11879637157) (lf 1130493676355878932) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874309) (lf 135253218738246) (lf 57729796874309) (lf 57729796874309)) (lf 130307497500845) (lf 112159850332176))))) (node (node (node (node (node (lf 155653) (lf 7379400270195359711248) (lf 155653) (lf 155653)) (node (lf 11879637129) (lf 882790749048438804) (lf 11879637129) (lf 11879637129)) (node (lf 12101532530700077006856) (lf 135253889826896) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1067481769849749676)) (node (node (lf 9731907717) (lf 98967589650476) (lf 9731907717) (lf 9731907717)) (node (lf 97318524477583) (lf 1130537657895387172) (lf 97318524477583) (lf 97318524477583)) (lf 1071978770662473870) (lf 17248985321)) (node (node (lf 10671480967) (lf 7822320294045380313118) (lf 10671480967) (lf 10671480967)) (node (lf 101717107859607) (lf 1071965573368102982) (lf 101717107859607) (lf 101717107859607)) (lf 1810643) (lf 3473695)) (node (node (lf 118209782145171) (lf 1130534357481406472) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309023) (lf 107761669537806) (lf 4228309023) (lf 4228309023)) (lf 7852564517) (lf 3473761))) (node (node (node (lf 4630585349) (lf 6715398548333900709904) (lf 4630585349) (lf 4630585349)) (node (lf 1044931881714614408) (lf 1130504671606538262) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027399305) (lf 8560226107782356140102) (lf 14027399305) (lf 14027399305)) (lf 7986913395)) (node (node (lf 42333143965709) (lf 112162266251316) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 1130534359494672422) (lf 11879702701) (lf 11879702701)) (lf 16309199059) (lf 1720444884026638398)) (node (node (lf 10035389090457605734408) (lf 7822338316140471222316) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953526455) (lf 1130534363923857512) (lf 12953526455) (lf 12953526455)) (lf 14832804045) (lf 3359023)) (node (node (lf 1269899) (lf 1130512367516958732) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 135249863294996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7986864231) (lf 3178861))) (node (node (node (lf 13221798021) (lf 7822284257551779889168) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 11812429872) (lf 59926672416781) (lf 59926672416781)) (lf 114912724082885) (lf 16443547829)) (node (node (lf 112710479126669) (lf 116561923440716) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308936883) (lf 1098975076504469552) (lf 16308936883) (lf 16308936883)) (lf 16443416725) (lf 3260675)) (node (node (lf 1543675923) (lf 112162266251316) (lf 1543675923) (lf 1543675923)) (node (lf 1564843) (lf 6124994647185017716744) (lf 1564843) (lf 1564843)) (lf 2089183) (lf 3522875)) (node (node (lf 999903581552459918) (lf 16845488142) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125907840344261) (lf 114360350015526) (lf 125907840344261) (lf 125907840344261)) (lf 9076870068535266164902) (lf 3162487))) (node (node (node (lf 10134610055) (lf 109961632350236) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486540) (lf 16509747227) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 8707854109071898083468) (lf 16577880247)) (node (node (lf 81604190059559036492267526) (lf 6641602571436743295004) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936804533563976614036) (lf 1130512371275055172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16577650839) (lf 3244301)) (node (node (lf 117108525670533) (lf 1130484879457419272) (lf 117108525670533) (lf 117108525670533)) (node (lf 499765) (lf 8560226073697495678984) (lf 499765) (lf 499765)) (lf 1892581) (lf 3293511)) (node (node (lf 1368103) (lf 1071941932995690510) (lf 1368103) (lf 1368103)) (node (lf 14430052551) (lf 17181376568) (lf 14430052551) (lf 14430052551)) (lf 9224444023324234301610) (lf 3383707)))) (node (node (node (node (lf 1161938600137375748) (lf 6420178585559972954128) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15637733513) (lf 1130517865612050452) (lf 15637733513) (lf 15637733513)) (node (lf 110514274869385) (lf 17181769832) (lf 110514274869385) (lf 110514274869385)) (lf 13503584176538450182190)) (node (node (lf 900799099506311300) (lf 116559775957036) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7010555477762724118670) (lf 1130500274633703462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 53331750363153) (lf 2105577)) (node (node (lf 1187857) (lf 9371900839435329765406) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 1107994370387132486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1827027) (lf 3227941)) (node (node (lf 118209782145159) (lf 698136016963354636) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341855) (lf 129751902421006) (lf 8523341855) (lf 8523341855)) (lf 15638241445) (lf 3162467))) (node (node (node (lf 2483200005) (lf 95667175669776) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 1130512368188047382) (lf 1400875) (lf 1400875)) (lf 1679563) (lf 16577880275)) (node (node (lf 80999653353768227677749252) (lf 112162400469046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751783057) (lf 140754334040102) (lf 106114751783057) (lf 106114751783057)) (lf 1089988771796639890) (lf 9445881521099197104318)) (node (node (lf 97316511015049) (lf 9371756733043346669614) (lf 97316511015049) (lf 97316511015049)) (node (lf 12953526453) (lf 1130538761970434152) (lf 12953526453) (lf 12953526453)) (lf 6510338135) (lf 3244337)) (node (node (lf 846763051944411276) (lf 1130531059214909452) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187618913452080) (lf 108861718052886) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7986798631) (lf 3162479))) (node (node (node (lf 2617319431) (lf 7896107262643771342864) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292621) (lf 16845930564) (lf 97318390292621) (lf 97318390292621)) (lf 130306155323589) (lf 69826975260759)) (node (node (lf 112711552835717) (lf 1736788) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 882806692436803640) (lf 1482805) (lf 1482805)) (lf 9003002017000365523092) (lf 3326211)) (node (node (lf 14161191059) (lf 109963377180726) (lf 14161191059) (lf 14161191059)) (node (lf 1466523) (lf 101164197019656) (lf 1466523) (lf 1466523)) (lf 193520556818512) (lf 3506497)) (node (node (lf 1315106069726666756) (lf 792718756098211854) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 125907840311429) (lf 135251071254566) (lf 125907840311429) (lf 125907840311429)) (lf 1621353597059760200) (lf 3309943))) (node (node (node (lf 13355901063) (lf 139648446742556) (lf 13355901063) (lf 13355901063)) (node (lf 26941189349415) (lf 2097403) (lf 26941189349415) (lf 26941189349415)) (lf 14027382927) (lf 16577781943)) (node (node (lf 96216999387275) (lf 98966515908636) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 1130531062973005892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101255893) (lf 3522833)) (node (node (lf 954862087049461892) (lf 738675560167014408) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559221) (lf 82472767504396) (lf 12953559221) (lf 12953559221)) (lf 1990887) (lf 3293515)) (node (node (lf 1324114369164140550) (lf 1107970730014720014) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1646665) (lf 129755526299716) (lf 1646665) (lf 1646665)) (lf 59930564993069) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 7379409277394614468624) (lf 1138823) (lf 1138823)) (node (lf 12416491657) (lf 1098963531162615828) (lf 12416491657) (lf 12416491657)) (node (lf 13490512009) (lf 17181818990) (lf 13490512009) (lf 13490512009)) (lf 17114718443)) (node (node (lf 9597722763) (lf 100067235512366) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 891803996086911014) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15101206733) (lf 1153056760913526968)) (node (node (lf 26939175854089) (lf 95669054717996) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 1044949473161969744) (lf 1515577) (lf 1515577)) (lf 1728715) (lf 3162407)) (node (node (lf 963870385950048390) (lf 10403020812) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114341567) (lf 82473304375316) (lf 17114341567) (lf 17114341567)) (lf 16443547813) (lf 3342691))) (node (node (node (lf 10000343173) (lf 7379508356586416799760) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 1071941933532561430) (lf 15772000427) (lf 15772000427)) (lf 1663115) (lf 7852679253)) (node (node (lf 112709673787531) (lf 112163071557696) (lf 112709673787531) (lf 112709673787531)) (node (lf 12953460881) (lf 891809493645049904) (lf 12953460881) (lf 12953460881)) (lf 14295916741) (lf 141304358772929)) (node (node (lf 114910844559501) (lf 105564793733166) (lf 114910844559501) (lf 114910844559501)) (node (lf 516139) (lf 1130537662861443182) (lf 516139) (lf 516139)) (lf 6376054815) (lf 3178809)) (node (node (lf 8117414155484147122316) (lf 1098963530625744908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231119024) (lf 7305658333195195957270) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15638257863) (lf 3309935))) (node (node (node (lf 4764852231) (lf 9371900831738748370960) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 16846028880) (lf 130304007577765) (lf 130304007577765)) (lf 130306155323533) (lf 69826975031351)) (node (node (lf 7527046280383705464964) (lf 1835104) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 936849887965347896) (lf 31339638464533) (lf 31339638464533)) (lf 12618104422856248672326) (lf 3547567)) (node (node (lf 1220629) (lf 112163608428616) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 127552476479496) (lf 2056347) (lf 2056347)) (lf 15101321425) (lf 3195205)) (node (node (lf 11611185285) (lf 1130511268139532302) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276696404100) (lf 108863462883376) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1908967) (lf 3219847))) (node (node (node (lf 40133315338247) (lf 100066161770526) (lf 40133315338247) (lf 40133315338247)) (node (lf 61026184060967) (lf 1130504672546062372) (lf 61026184060967) (lf 61026184060967)) (lf 16040681615) (lf 140204310323383)) (node (node (lf 9731956871) (lf 139648446742556) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508531) (lf 1098986071620747332) (lf 65424767508531) (lf 65424767508531)) (lf 1761481) (lf 3277079)) (node (node (lf 47830836371475) (lf 1130511267736879112) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685058205) (lf 135249326424076) (lf 12685058205) (lf 12685058205)) (lf 7315726437) (lf 3342673)) (node (node (lf 100617059360903) (lf 10403086356) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 127556637229126) (lf 57729796874311) (lf 57729796874311)) (lf 7315497005) (lf 98965710602256)))) (node (node (node (node (lf 1089541) (lf 6641602564839673528336) (lf 1089541) (lf 1089541)) (node (lf 15637815433) (lf 738675561106538518) (lf 15637815433) (lf 15637815433)) (node (lf 114912455598217) (lf 7674737355146901635140) (lf 114912455598217) (lf 114912455598217)) (lf 16040911023)) (node (node (lf 7453250302387237781643) (lf 139649654702126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622097) (lf 1044926383417786406) (lf 35737416622097) (lf 35737416622097)) (lf 1008921229187940496) (lf 25502318652)) (node (node (lf 44531361882121) (lf 7896026213243641315372) (lf 44531361882121) (lf 44531361882121)) (node (lf 171528109367350) (lf 1130537660848177232) (lf 171528109367350) (lf 171528109367350)) (lf 1663131) (lf 3309863)) (node (node (lf 253979) (lf 792718755963994124) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 108861583835156) (lf 12819226783) (lf 12819226783)) (lf 7449944167) (lf 3260777))) (node (node (node (lf 11074117765) (lf 7379517363785671557136) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416811) (lf 11007123492) (lf 59926672416811) (lf 59926672416811)) (lf 44535388872717) (lf 7852433461)) (node (node (lf 86321394720901) (lf 139650862661696) (lf 86321394720901) (lf 86321394720901)) (node (lf 7717953587) (lf 1044931880975925296) (lf 7717953587) (lf 7717953587)) (lf 14832804037) (lf 3187075)) (node (node (lf 7674638247921714299016) (lf 7896026217641687826484) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1548459) (lf 76974940848136) (lf 1548459) (lf 1548459)) (lf 15101321375) (lf 3359035)) (node (node (lf 10551960982613777399822) (lf 698139315632504846) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953940561512800755716) (lf 135250937036836) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16040911015) (lf 3178869))) (node (node (node (lf 9597689991) (lf 94568469331996) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 15838961772) (lf 130303739076749) (lf 130303739076749)) (lf 8117504253868195217548) (lf 13798700558169410289718)) (node (node (lf 1171471) (lf 7379409283991684235292) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 1130534360702631992) (lf 103916265447573) (lf 103916265447573)) (lf 14967038151) (lf 3260681)) (node (node (lf 10182981059645083369476) (lf 1130480481410842632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575901) (lf 7674728314962298044424) (lf 4362575901) (lf 4362575901)) (lf 876645) (lf 3162439)) (node (node (lf 15369281669) (lf 1130517865209397262) (lf 15369281669) (lf 15369281669)) (node (lf 1468220762355195910) (lf 108863999754296) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 13355938164705535279146) (lf 3473789))) (node (node (node (lf 1188989885118226438) (lf 117658348077086) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 34637770711055) (lf 1044925283906158628) (lf 34637770711055) (lf 34637770711055)) (lf 999913480043151502) (lf 16577896633)) (node (node (lf 96217938911371) (lf 98966650126366) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258023) (lf 1130517868967493702) (lf 65424633258023) (lf 65424633258023)) (lf 123159665344712) (lf 3490077)) (node (node (lf 10256777044238822162438) (lf 1130517864806744072) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 82472901722126) (lf 4362592303) (lf 4362592303)) (lf 7852630117) (lf 3440987)) (node (node (lf 12416508069) (lf 747682760227078164) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 17181491270) (lf 44535120437257) (lf 44535120437257)) (lf 130307833233612) (lf 116557896908816))))) (node (node (node (node (node (lf 90119) (lf 7822122127965194256400) (lf 90119) (lf 90119)) (node (lf 15637815463) (lf 891797948303196180) (lf 15637815463) (lf 15637815463)) (node (lf 114912455614661) (lf 17181573200) (lf 114912455614661) (lf 114912455614661)) (lf 130307430383788)) (node (node (lf 110510650499205) (lf 100067101294636) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403519221927) (lf 1107975678689460260) (lf 131403519221927) (lf 131403519221927)) (lf 1712209) (lf 2105589)) (node (node (lf 11745222791) (lf 109961766567966) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 1130534361642156102) (lf 135802102669463) (lf 135802102669463)) (lf 1810635) (lf 3490079)) (node (node (lf 100615985488007) (lf 1130537656016338952) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341879) (lf 108861181181966) (lf 8523341879) (lf 8523341879)) (lf 6778560549) (lf 3490145))) (node (node (node (lf 1409392645) (lf 7084333429808762830864) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279761125512) (lf 882790749182656534) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8560226109437932765320) (lf 1153049061244076102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7852679219)) (node (node (lf 42334217707533) (lf 1474612) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751783085) (lf 1098969578946330662) (lf 106114751783085) (lf 106114751783085)) (lf 14295916691) (lf 141304358887615)) (node (node (lf 79724190736521) (lf 9371900847131911159852) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953526455) (lf 1099005862830047336) (lf 12953526455) (lf 12953526455)) (lf 14832803997) (lf 3457327)) (node (node (lf 1279055281468424212) (lf 936833944040112140) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1441187619047702584) (lf 17181081620) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449927751) (lf 3195245))) (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 16845766704) (lf 59926403915789) (lf 59926403915789)) (lf 114912724082829) (lf 16443416757)) (node (node (lf 112711552868493) (lf 117661435084876) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 1130537658700693552) (lf 12282388627) (lf 12282388627)) (lf 134705007206597) (lf 3285391)) (node (node (lf 3422724115) (lf 9371864822732938641460) (lf 3422724115) (lf 3422724115)) (node (lf 1564827) (lf 7305586267904576503816) (lf 1564827) (lf 1564827)) (lf 1826975) (lf 3350935)) (node (node (lf 8191210140077751713934) (lf 738675560569667598) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 127554489745446) (lf 112713432342661) (lf 112713432342661)) (lf 1908841) (lf 3211639))) (node (node (node (lf 11208351879) (lf 112160655638556) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 16510050422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14027415751) (lf 17114783975)) (node (node (lf 9961376916589078724614) (lf 7527046286976412385308) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 9002857885867424759972) (lf 936856485035114564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 118211661586583) (lf 3162383)) (node (node (lf 117110136348821) (lf 1130485978969063432) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 1153049057083326472) (lf 4094009373) (lf 4094009373)) (lf 1925349) (lf 3342663)) (node (node (lf 1324087980348203014) (lf 1130534357884059662) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 15503909063) (lf 108864805060676) (lf 15503909063) (lf 15503909063)) (lf 1941613) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 6641539514444890226704) (lf 1106053) (lf 1106053)) (node (lf 12416589989) (lf 1044920335634071572) (lf 12416589989) (lf 12416589989)) (node (lf 14027399367) (lf 135255768875116) (lf 14027399367) (lf 14027399367)) (lf 1648378493627318318)) (node (node (lf 1138699) (lf 1409068) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651750) (lf 1130504672680280102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1513254010118275088) (lf 17248886969)) (node (node (lf 9346855575561) (lf 139648580960286) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 1130538759688732742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1827019) (lf 3260709)) (node (node (lf 819742003734659206) (lf 698139315498287116) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575607) (lf 130851414065166) (lf 12953575607) (lf 12953575607)) (lf 15906676933) (lf 3195235))) (node (node (node (lf 4630683653) (lf 9371729694952907980816) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 936833944711200790) (lf 3154485291) (lf 3154485291)) (lf 15772262603) (lf 16577880243)) (node (node (lf 81000834017446539126980612) (lf 117659958689846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460909) (lf 1130504673351368752) (lf 12953460909) (lf 12953460909)) (lf 1744981) (lf 9408965512754617893054)) (node (node (lf 114908697059465) (lf 7379517380278345973806) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515701) (lf 140754334580840) (lf 1515701) (lf 1515701)) (lf 8523620447) (lf 3309873)) (node (node (lf 990878240020267148) (lf 1062934733606715404) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 869299194305118384) (lf 114359276273686) (lf 869299194305118384) (lf 869299194305118384)) (lf 6912794663) (lf 3211631))) (node (node (node (lf 4764803079) (lf 109960827043856) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125925) (lf 13288824902) (lf 130303739125925) (lf 130303739125925)) (lf 114912724033677) (lf 69826975260727)) (node (node (lf 112711552966797) (lf 139652204838996) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579221) (lf 1130511270958104632) (lf 31339638579221) (lf 31339638579221)) (lf 1761367) (lf 3350935)) (node (node (lf 12013723795) (lf 117659958689846) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 107761266884616) (lf 2056371) (lf 2056371)) (lf 23623114846) (lf 3522881)) (node (node (lf 1315106070263537668) (lf 1130500273023090702) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1026937276964864197) (lf 17181229094) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1621353597059760200) (lf 3342711))) (node (node (node (lf 13356032135) (lf 94568603549726) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349391) (lf 747687708499165220) (lf 26941189349391) (lf 26941189349391)) (lf 16040730767) (lf 16577650871)) (node (node (lf 9731956875) (lf 7084369465202851627036) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424645268) (lf 1130533261996294212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14430150857) (lf 3277077)) (node (node (lf 954862087519248516) (lf 1130494775062216712) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953559213) (lf 96766418878476) (lf 12953559213) (lf 12953559213)) (lf 1990891) (lf 3457357)) (node (node (lf 12282355879) (lf 1130538755930636302) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 135253084520516) (lf 44535120453701) (lf 44535120453701)) (lf 7315693645) (lf 85771570872336)))) (node (node (node (node (lf 1204359) (lf 7822131135164449013776) (lf 1204359) (lf 1204359)) (node (lf 15637880997) (lf 1130537656821645332) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147913) (lf 135256305746036) (lf 128106595147913) (lf 128106595147913)) (lf 140203773485231)) (node (node (lf 13624254603) (lf 105564793733166) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 1130512369261789222) (lf 1450033) (lf 1450033)) (lf 14027432081) (lf 2089211)) (node (node (lf 44531361898505) (lf 7527082324569524437036) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558581) (lf 1130531063778312272) (lf 35737953558581) (lf 35737953558581)) (lf 2056403) (lf 3211559)) (node (node (lf 963870386419851398) (lf 738675560435449868) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292335) (lf 91269397528596) (lf 12819292335) (lf 12819292335)) (lf 15369543845) (lf 3178857))) (node (node (node (lf 11074084997) (lf 7822230214356251344912) (lf 11074084997) (lf 11074084997)) (node (lf 11745452171) (lf 1130534358420930582) (lf 11745452171) (lf 11745452171)) (lf 1679437) (lf 7852679221)) (node (node (lf 95118293049483) (lf 116561118134336) (lf 95118293049483) (lf 95118293049483)) (node (lf 864788446912544912) (lf 1130512369932877872) (lf 864788446912544912) (lf 864788446912544912)) (lf 14295916693) (lf 17248821441)) (node (node (lf 114910844559497) (lf 109962840309806) (lf 114910844559497) (lf 114910844559497)) (node (lf 11584834534455200006170) (lf 1108016360619688046) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 8523603999) (lf 3211577)) (node (node (lf 1302559) (lf 1130537656284774412) (lf 1302559) (lf 1302559)) (node (lf 1153027620096901296) (lf 101166076067876) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15638257831) (lf 3342703))) (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (node (lf 103915728511117) (lf 15570526312) (lf 103915728511117) (lf 103915728511117)) (lf 130305886822541) (lf 13798732086116386390102)) (node (node (lf 7527046286980976582794) (lf 2080894) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64325255864357) (lf 1130517868027969592) (lf 64325255864357) (lf 64325255864357)) (lf 14430134471) (lf 3178761)) (node (node (lf 29139004465171) (lf 139651399532616) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150015983770) (lf 135249057988616) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 17248821457) (lf 3227973)) (node (node (lf 15369347237) (lf 891797947900542990) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276964839556) (lf 114361021104176) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15638241481) (lf 3375485))) (node (node (node (lf 1188959098322862084) (lf 105563719991326) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 61026184060943) (lf 882795697320525860) (lf 61026184060943) (lf 61026184060943)) (lf 14966907023) (lf 140204310192311)) (node (node (lf 96217938927759) (lf 94568603549726) (lf 96217938927759) (lf 96217938927759)) (node (lf 31339772698647) (lf 1130537660042870852) (lf 31339772698647) (lf 31339772698647)) (lf 1843413) (lf 3326231)) (node (node (lf 47830836371463) (lf 891797947497889800) (lf 47830836371463) (lf 47830836371463)) (node (lf 12684992669) (lf 17181016076) (lf 12684992669) (lf 12684992669)) (lf 7852597349) (lf 3539285)) (node (node (lf 127005875364007) (lf 16845537300) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 129755660517446) (lf 44535120453641) (lf 44535120453641)) (lf 13429720636300764741676) (lf 100065222246416)))) (node (node (node (node (lf 872488965) (lf 7379472327789397770256) (lf 872488965) (lf 872488965)) (node (lf 15637880969) (lf 1130494776001740822) (lf 15637880969) (lf 15637880969)) (node (lf 15638012101) (lf 1153030369411907652) (lf 15638012101) (lf 15638012101)) (lf 17114718383)) (node (node (lf 1155085) (lf 100067638165556) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 1130531060959739942) (lf 35737416605713) (lf 35737416605713)) (lf 5839167571) (lf 25502253116)) (node (node (lf 44533509398541) (lf 105564659515436) (lf 44533509398541) (lf 44533509398541)) (node (lf 106115288719541) (lf 1130538760359821392) (lf 106115288719541) (lf 106115288719541)) (lf 9224371956932425629850) (lf 3326247)) (node (node (lf 1286299) (lf 828747552983023628) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 114359142055956) (lf 17114325167) (lf 17114325167)) (lf 7986815079) (lf 3309929))) (node (node (node (lf 13221601413) (lf 7822239221555506102288) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 16845668388) (lf 59926403964941) (lf 59926403964941)) (lf 59928820162573) (lf 13724904574675183108148)) (node (node (lf 95117487743109) (lf 116561655005256) (lf 95117487743109) (lf 95117487743109)) (node (lf 11289920813158069854226) (lf 1130531061630828592) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 14832803989) (lf 3195139)) (node (node (lf 936845489248256140) (lf 100067638165556) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1548443) (lf 78074452492296) (lf 1548443) (lf 1548443)) (lf 1827031) (lf 3391803)) (node (node (lf 855771350710796430) (lf 698140415144149006) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940565910847266820) (lf 17181212708) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16577781959) (lf 3195253))) (node (node (node (lf 10134560903) (lf 95667980976156) (lf 10134560903) (lf 10134560903)) (node (lf 6936768500368374268044) (lf 16846258284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8707800064226900869260) (lf 13798732086115580952630)) (node (node (lf 17043571204107) (lf 7822131141761518780444) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973625493) (lf 1130537659237564472) (lf 101716973625493) (lf 101716973625493)) (lf 14967038103) (lf 3293449)) (node (node (lf 99516339626131) (lf 698136016694919176) (lf 99516339626131) (lf 99516339626131)) (node (lf 532541) (lf 1153029265873731592) (lf 532541) (lf 532541)) (lf 876647) (lf 3211591)) (node (node (lf 125906229502117) (lf 1044920335231418382) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229558448218118) (lf 114361557975096) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16040960235) (lf 3506557))) (node (node (node (lf 1188989885118226436) (lf 1294366) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 61026049777679) (lf 1062939682415673380) (lf 61026049777679) (lf 61026049777679)) (lf 1071971074081079438) (lf 17249001705)) (node (node (lf 10671480971) (lf 7379517371482252951582) (lf 10671480971) (lf 10671480971)) (node (lf 65424633258007) (lf 1044943975603830854) (lf 65424633258007) (lf 65424633258007)) (lf 778315) (lf 3522845)) (node (node (lf 10256777044239291965446) (lf 1130531058946473992) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362592287) (lf 90169483231246) (lf 4362592287) (lf 4362592287)) (lf 7315693637) (lf 3318163)) (node (node (lf 11208532105) (lf 1130494775867523092) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 127557308317776) (lf 57729259970569) (lf 57729259970569)) (lf 130307833233580) (lf 1179664))))))
set_option maxRecDepth 524288 in
private def p23204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15620cbc39f190d064e0cb80170325343660c8bbf05b62e9a624c37f0a621ce2303c42d08f9180e00c80b91891159e30385670c051c8e0538b850bea09243ee87b90e45026e241847b0136042a685c5a10b9d342611782829a0f165c0f144bb8976147a682c09501a1340e07f801a9a030e641ce81f899ff0e5c1854cfd8296064267dc5650ace188267cc7470f4133de2c78c6699eb016c679c5cf0d7b1af43cb4cf18052091c0e64cef812a042a676c53f0a3d33ae04a80d4995f0cdc65787d698a30684628851e99d3140c283847a8fd30cc41da41c38a8e070a3a2c2af07651cce19b87510e890c0e18187e90fa21cca0e2c39d038906ce0cf81b299cf0cc41d74ce5812a034a671c1a5033e034a670c4a50c611efe3ea87be99bf08cc00d4cbd809e32f266ec2f903d9336e36b86bd8d7a1d741ef4cd98b5e0f7a66bc33f06a2097a66ac5bd0ae1334e0f68cd18e9e1b5a667c15109b612b2666c05d1759332e25a8cb4999301e4385c70b198f1f5436c4cc58f361cb63e4872c99871734660c1eb197f1d3c3cb47298fa61ca265ec3df00f232ee3ae87d30dad32e656f82d5142d32de02e847c996b1084659c03907a932c62b886990c5a147a657c7e50e791f6663881d0874b0df41d246d18fb21b44656c7830a9d32ae3848ca78fa61d7264bc50b0a3a1172645c05f011931762bc83fb07793006372870c97ab10b422e4bb985aa15ec01681ce8e6b0c6c38a87d30e692eb6118809902152eae5d5811f02222e225d5cb6902322dc25c7c14b02d1036e2a483a10d59035e06b801101b51ce639c854e97171a5c2a086770d552e1e1be8baa970b0da42fa869e8f3b154439cc3a90d831e1c3c4874c876f06840e1416f8a761a5c35a83950d5905ae0b5801302dd0ed61db833907691afe02183d0888f003436086be812f025c22380d48e271544273c6a508cf1f8c3c0431d854e3172103c39f0c1901d6025804d009e012408680750236119c2738b87175a2f545e18285063a166c10346c78af60732103c20717ea00040fd820317721b1c5ee431d808e081c5fa8001040607e45ee81fb06122ee45fd857b0b3e0c72273c11d009601242738baf08da2df2273c11d009e012427387131712322c600471389ce0124236846b171d139e233811b023a01d4086804d0092011c00084e717ae2e245e28285040e32145ff830503f616745ef8bbb0d8f15ec18ec5cf0f321e7436086c70e161ce40e6831d04760e8c15b44e7809a0124655871309ce081c2368b8a8e2732ac03a804d0092139c02385c308da1c4c5bfc4e307d51c4e2038b850e2607ec5bf4c898b3a17425fcc52508c12fde160830c9783010c0b64bab86be0ea25d4cc9d0e6d2e063e987968d5f052c0ca460d8d2e1aba2dbc7b30e71119e08d804b009a012402382f10b6e119c5be8ba917560a1464245b785e2046c08e8075009a013c024804700022fcc5c38bd517860a140fc85650ad6166c2de85b703f62fe45fa8bb90af61c4c2e78c970f321b0438581cd0476091c6538bf688cf0474026804908ce2f14273c46d1701119e178811b023a01240238c8508ce2f5c1428b8888cf011c1788c8504d6170c08d811d00ea01340278049195a2f0420383eb0a7e13a42738c8908ce11b42358b91040e0a944e289c3171e2e2c28f844b0c1a2e342c78606995b0bc40238c8500ea01246558287050a081c0fd8b8f17161c4c5bf4cab823604740278049191132a6022801a994f11343004ca58aca0f5c24983d49947149428f47c18f1a173a3d6c7d30f591b2e36587c09943279c4f2851e8f1b32743cc464f8b2e01141e9460d8b4a15d42ed85cf0f2e1af43c687ad0ac6193c3064c9f8efe1d6264ec7d50e153206271840f07d531de0a5804105c605b2389c59d0af2000464085cf014e1e840e686cf8d9e1c4a04ec1a501391c0663b8700993711b42358292991f323c3804bd38c120a4a5e0cb8517a60a145e04c998d2e07e42de85c10d5d325e5f38c85178132560a7818e9927052c0c746d38a461b4a648c231054a0a4a647c7e50f0132360b281610035322e237847917e532265eb8b8308da2f520e2c547034204240e24c75833e31d2643c6970a8a187c3564c858b8607e2641c7570dcb1f243724c818b3a31b2639c19f18e51bbe3d986ee8f531f243d44c7f8faa1d5263ec0010afe17dc1de87a90f921d5a63dc6fb0f0531e661f878298ef1f943eb4c758a5231ce1b881b298e31d643bf871098df0dbc62c4c2d8a5230b2636c0010af231ae1de85cf18d31d543ea879898cf177c2ff4c6584620a3a631c3ab0fbd318604f85e718b1317e3f187d698bb0dbc1d74c5b819606ca62cc23104c9315e62583a698ab1d2c37dc7db0df5314e0e9837304bd31460a881c2989f0b04626c23106e60d5a0d3c19b034d312e61f874a989306cc0d7837502d9311e2c983d4988b1c243a7c7d30e291b5636a874e8e4f1ee439347258fca1c92621c14b003531060d081c4987f1f6c3ec4c3d8e9230ee3f2870098731fac383c7890e0d1f8e3f287e2986f027c1324c3586560db41d74c3386e60982618c5630f2e1f4c3c64c2f8fc61f943a44c2d833e033c369c37703650eb61be835d03360a641d480a30e9a06a41d5c6d30df906c60cf81b086670eb419983aa9857066c1ae81a698530674298837f0375) (ReplayFast.packedGroup 6 0x32fc6bd45d38ba635ea6e6c54b0d71372e3cb8dc9994e33626e3c3ed0ba137162a48c409b87148422d4dc198fe36fe3cc85d08ba71d3c2e94dbd8bbe34926ddc79f0ba136e62bc82689b6f15dc2e74d7f805635fa6dac583077d36ce26183d49b6315e43d14daf8d8603a26d6c0390b160f4a689c2731a2536ae3d081ea9b530dc40d84da7873206fa69bc2f71a6d213641e817910991ba616181528d871ba43614da58ed61d5a2e9c7970ba3174c2ad85d09b4714f40e04da18b1e3512623c4cb188d1eee03187ba9b3f15240e344318862027253dca7914f6147a6cec5470381366e6348d94997f32fc6ca4d999b2a15e4017879918fe0efa6bdc0531af5365e2d181ea9b2b15e42e64d8d8b760faa6c4c7970b9535fe21e8c5c98b7015462d4d3b9a7633626adc58f07a534c60a587ca9a3b176434186890c6215c2286c50d0a2a11f268bc0b10035345629e8c40835f148c0d74d1381d2344c0f54c5b99b216bc1398d3a8fb715d42e547d58a72181a3e9c54707423102006c6ef00191f2e0c881950732151c62047c98b860faa3ddc5b507d512e620684b88f73019468b47b38b4634523d3c3f91a391e8e2d18d8c8f2b168c2e847938b4636223c8c5a71afd1cd602687348e470da43914789809235ea3c3c04d0f4d1dfe0268d3c8ef7016c698477380b6356a0dec19d03791d462948c5a8353066c0d441bb833a06ea0dcc19d03711bfe3a886fe8ddb1d4437647718f121e1a3a3c7890ee11b363a386cc8e771d1c39d46e18e8e1b8239fc77f0e7d1b263bf86c88ecb1dfc3b2476f8f721dba3b4c7b90ed11bae3dc86ea8a031f6c28046c58fb61b123b6c7b30f9510ae3e4842a8ed71f243b942bf8faa0afa371c7d50dc51aee3e986ba8c531eec31445dd8f4617722b1c7950ac51d0e3c985628e831e442b145018ef61402215c76b08551cfe3b6842a866f1d0c19b47318e820cda362c73f066d0afe39882be801b1b1400646c38d86003235dc6bb00191b26364800c8d9b1b340064d4980aa352269fc05b1a7d338634c8ce099e316046784cd980b6336218ec391063932060368c808da7067c36941538346054a318c6990c611aa634b86a88d571a5c35546ad8d2e1ab20d6c19f035906be0cf81ae836b067c0da45e58d3617920e0c1a10381071e0d081c6837f06840df4d9386d61a72103c545040d35b62df8d6c97170e6c5c540db8d2e036a642c06f1909364622783d2898f0d2c1a2830c84d3168c6c381ec84c7098c19e8268897300e42c98cb307a6131c25c84828abb183c2ae85ca9b1f02440744313882a13841894b818a06141c23e47158b421c545c08d0a9a9b163c6a64c4f872e313a37ec6fd066e1e243a1475d859a05b238fc7470e3d1c5638a875d03da0f8417884cf0329330664482751981351621684608603189426983011a89363613a8cc29a4f16846934d8b8b421af26a2c17d0cba1bde6a286f69b1333746c3ccbf0b9d36162bc85a119e5360e28a84ea8c0714a430144c98aee172a25dc4c9097536062d18d529aff352413f8d3a9afb168466d47d1821e01e23bec5a107bd1de6080801a89ab135428087790fa21df26bdc5a31a7935e62bc8d778b3a17326bac11b00f135ce2ef85fc99f31b8467c85cc9ae333e437042078c3e081a6b7ccd100ed104e0368412896f12dc28f447788ee147a6b6c06d09d20faa3d7c5db0f1f183c2b187af0faa1e3a37ac0570de935ae1c087138a5e1c4a6b4c5a50bb6359e32e87590f8d1e9e16c87348a1f1f543d34483885a147a23fc47f0a1e120a31fc583096218fa39ac2f90e6a3372373c7d30dcd1ec63e487b09acb09142bf84411a9d358e39482a08f6f183c38f87470f6d107e2c5841e8f871c7c31f87470f85358629d85588fcb091422080ae883f130c20f473d8fca1cf419b4d5f8e8e1bda6aec58900fd356e17b8d3e9ab300d40464d3780b634dc69f4d5780b6337469bcd370e3d355607486e90ec11ca639487148de31f4c3784d5385ee07b26a6c03f1a9934e60278d3900f5354621684809a9f176c2fb41c3838633ba5bfc14502f9104e2da841316fd34c61808d1f1a7e34c43b24d4d88ae0f4a6a5c5a70c1d35262d383de9a8f013c1ef46618cc215c26a2c7470f9d1d663ea878f0ac51b2e36587588f8b1f4c3e24d43809a33762d68cdc80ff177c300407d80fa000403f4cc7804a0efa3aac5af1979197e66387548cb7197c2b0865a9a8316b418081ec883f010c20f4d3f8b5e07b220fc41f07a9334e17b8cd300f934f613981ea9a771d9469881ea9a731b8469bc7470ece336269ac3a10a920eda687c79f0b9d1e863d0871e84af0bdc16c87351a1d093612b824d06ad34ce63f875e9a4f349c38f4d318efe1c72697c56f0c41096612c845701a934b62ba85ce89bf137c26d851e9a57329c3cb4d2984ea07aa693c7470ece0f7a659c40d1965349631585930ae1348e2c984c119690016025817d000a01ea690c3011a1d1e863a387a10b952de6011801f16f1347e2d584d307c13476685804f1a371e7c03d86df8efe1b7a189c5bf00c60faa188c31106860c4a68cc033024e33aa68bc1950326004c07c808c9a2b0be40f68cbf0ba1344e38c86e98f921ba2688c013001e063a687c5a300ae07b237ac14505ee07b40be871b05df1ecc37a42eb85de0cec1754c878a72)) (q (ReplayFast.packedGroup 6 0x46c4d7801d0a3a144c28585191c6601dc4e3804f14f611b42308bbb087e222a394c729135e0cfc1a88265111d3a962988e9493fb013469447b7834a068475747ab84ee0444150472994c2142c28e81a5034632a42318eab067e0d441328041006e06940d18ca9003a07643db82450f5625cc08d89fd152209d42d4804d05421ca40f549fd834a068c65481fd04022bac2ce89131a5a258e6b8807492270d1c1a683ed07f210045718ae7190a1f242e18c8109c20c3a3d5c245033e11042bf8d651226239c48b87ab04ea327c1de83c102b627f44b1820107fe283a3dbc5db006e06940d18ca9003a26844ad857f0f6e266410089ab07fe16747528d2d134e1e6463f8dd08f6f09d42d4804d0f6e07aa754c04f14ff01e46b88d94935f29fc75489ae94ff09041228a7e9d733ae413b827315453ae628e85130a1614644e4827519413ade548827313a53ad666880789d670dfc1d34eb19d6210fc21d89a09d63269c2208ae69d5f04bc0854ead8b4232f2755c1a3034a006a754c243132d3a9e0d281a30b3a006c752c1a5034632a44d0801d006e256c1ff85cd0f3e1b7c03d8e33009e2634751c46d13453a8605581a89d3f315c34f45e18d36178428f4c318306062400d45f385c63a222f6c5f30bda30c274ec3990a86062c1db4e9b8732061c0df4e99814631ec2a74e97819606d274ac1bd1b07323c2a74c258fc630ec1c68e79037a182406e8484984314fc6c1848481470d9c05181a896cb30845b283f318493a4e06e813e986330c42e64e9189b2147a747c66b07363a362a286aa9d17125c5ea4e898b2a078a743c53f07d21212742c39f052b19a42a086aa85230a541a282909d0719a41034e4b9c962e12740c1ef1cff131c1474c2f985e1a8a73ec22f05361c8a73dc4ab02a539e61c685370d4939de21a809c9ca70e4415683ae9a5f0554729456d8ada34ba316c38f075d12b60a6862d0959358635a8d6097a703745e94e4f8a46393a73ac32d076138e61988e389ce71acc0cb4e71818a31d2732c4351cc939be1c086a29cdb0d9431e869c9cd70c941d74e67817e399a734c231055203ec30f839f0525399e059801a9ccb03bc04e4e638562074c1104e618b1e0f5272fc64b02e20c4272ecc4b0d3d396e1bb8e5a8eef1bfc3bb4e5b8a4638da72cc36b1caf179c34f4e5583a60b9a722c36f054e3912729c63305d1394606181ac9c9f126c6434e4d80ce006a725c7df0a9b1dc42a643b3872a1acc1d94e3b873a38ea724c34b04c1391e0b381b09c8b0e441d94e43855a0e441494e418a4636a271fc6550d4538f615d873c9c7703dc68a4e39856a0ed23eec0f705251dbe3ee876f088538de06181b29ab7010c6ad4c7382e2192c1874bb583de0a325adc52318e52d1e29181b2968b2ed45a3805b00b22d125a3cbb516b6015c5a34bb5809601340278bb49c6b161c6f947bb882e1eea5d4c61305ae2ea2719c049022a01da6f8cdf10e1601f2621c065188538c6090807c9c5f052c6544e2d9be6046c6644e2b83c6033c0b5472780ce37721b0c57b00461b6436b8c9d0e9e1b1c0e78d9706c208bc39347318046046c6648e1c80eb01ec03a807c8e4f168c0268d9703da0aec1c182830e4e1cc2714c5a31bc136d62588db48e43165c20c8d9084fb1b7c3cf82798b46173a124c57b0046168c02486d90dae32743a786c7039e1e246cb81ed05760d8413c827d0e7a1c841244e2788021742705c5971c1538962c282db00ee1c2c0e7475d8b0e1d72711c543188105060a080d689ab14b424f84d49c4300fc1e84db3881236ca70fc5770f4f00843d34e1d8af637ca70dc597008a0f5a70ccdbb00f1385e2d083f9004638562bd8e068bc7007c65e42398bc608e2709c02500f536ee36f8dba9aef15ec6bb4e118af616743e08df29c1f33e43e8c01f00921f42706c4e308121f22705c04507a9382600f859d023a381e67c807889bb137426b851e8ddf1bbc0e74e05880e3642701c59d19e538062c383bd039a10dc11d8cea8837162c20d8d90988f010c6234d91807e364223bc5851be511ce23984769a5316a46944dfd8b521dfa309c2d71bf91846308855f0c2537fe2c383bc9bef16a400f810f1bed37f62c281ce8bcb169c00f811d197910be21785e49bf70b041874ba997520c6a377c6ef02b937e62d4804d022e37de13f807919a207aa6fac3f50b99227e16c889e9a6710dc1ef8d33077937ce0148241039937c601782d5039d354e02b8d529bdf016c2d1857907e233ca6f6c03107e237b40e74cc5854233142e84c35872230d26f6cc9d0f32342a676c4a319d937ae6e487089bd31f043634de7977215ec3e04de58af62ee4387cc9d0f32172a377c6ef0e1d36e617b8db89bc700c42bd85cd0f3231fc64e83bd039a10dc11d8d189bc315ec2e74ddf8eca1e7c6cdc5a31b291d7601883bf039e12bc3ae4cbf8b4632fa232c3051b36321222fc45f0a0e119269dc5af00b609d469d4ddd8516376e2de81f89b3707bc0848192897f366c6bf44b7897e12da6aac4370bf914062a785010f05352602a8d4904ee35526ecc14b1781375e16082e48b931e642e44dd58a26147423e44cb89960f5a2b5c56b0bf936966bf843d1b49374e1c983b2990715fc048802b048a02bc64183bc9ba310ec62e4da59b4a123a6e7c39b06ad360602b8d80997f) (q (ReplayFast.packedGroup 6 0x2cdc5888ddd1a9628f26eec5c70a3a144c285851914f61cc4708804d0092012c5828a9513ae28ac6ee8e0f860a08aa6d2cae315ea29da6b2c01f166e068c0d28ca91aca3ab45714d65803e359457d85a11d51359600f8d7f0eb61b8403a4a1d9a96068c0d28ca91aca2bc4644801f0f321e7c63f86df0afe064450e4d65803e35943cc879f18fe1b7c6bf857f032228ba6b2cd791b4a2c6250ec1a3034a28745178ca91afe289a6a5c7311c2201240258191146a11e44df4c8380f2012c6414c7d961a068c0d285911952006c4d0801d0082263c63e857f190706444c94c7d8db21b7c63f879f1b6a35e46ca89b51362167c2d185df137226643158cd4961b068c0d289a3161a16840278ca91342009453f4b378242046c4d34b11803e3ab2586c99713462bd60278e16959b01e40278a4e951311b42078a4506a20cfc1a3834d05262a1c4148eb90b8607e43e48c8109c20c3c0fe832504be210414c881e950f045408d898c94e71474289847a942b016c3d149af812204446a4492588d62b8a490c44d00fd246e4dc8a870e6238440278049166e2c3423c89ec9233177c66a49178b1e1a3a0c8c1a30342138c0c848e78af215ec558804514e120862cf85ce8f6b163c20c868f889a0f4a25fc3fb097d1a163478cf0800f001c522460f823e10f44104007800e29722bfc04b00ed143e0488111015d001e19f835104ca3aac287800712d215fc01c8a4b0a16147401c8463006a00dc12284410c1e1a14505811f0f691a16220850b0a3a118c19f834d084a11ac4908a0707e2283c34482ed0d261a12307c729084a11ac490860f0f4b293c1f88a568e530214410811f14a5183e01c8037006a1a240cf88e7067e142c1a6851905da133448b815b124915fe00e895b007200dc01a89a1135e265c2bf89ab0d12263c4cb89a1067e142c1a68519136a0bb4266860e8aff15fc3638711193a327c3cc8dd1134e11ac4d183f11a15001e00389948417048423789a6800f143c755801d0236001c10587a50e521f9423789de8fcb013c2ba83f90b42381a394c04f023600743f2872915d6011453e8cf11d861c42394c11b07e61ca23f2c57507f2168470747a5803a11ac57f87a50db211bc71989d68f4b15d428e81a30a26142c28c81a518fe32746788a7b19522b8c32fc44107fe0ef2105c0070a1e3aac00e820b0cbe10fc7588b1515f601145dd872f9c3a1c4436f84791c66276a32fc51d0a16118408d824500e60cfc1a882650cbd1b76200847915fd1a3e38886df00e9082e28e850b08c2001c08d824500e63aac19f835104ca082c32fc1431041082e027811b087e3ac458a80451c2e2eea003c11b0a1e3aac00e820b0b0237cc38886df0d1e1b742c08df30e221b7c38686e50236091400e8077000e0124057843f0cbd1a3e105850f1d5611ac2c08df30e221b7c08d801d0d1e1b7602780768d1f1a34588465f93b611e457d420b848a3aac19f835104ca068c0d2820b0cbe32a402081d9042e1a24342c50b0a3a118c0cf8519099a1a1448b88e7124a18f40ad8a148d0b11045668af5140a0b6448d465f80e608843478a888b6f0ef432f80788417143c2d88eab067e0d44132834d0a3208042db820b1a3916de08d8eaf0db611bc23c876b177629e421f83f7091d082e105850f0b623aac19f835104ca271c04885b70c3207e22dbc11b048a00741788eaf0db21b7437185b7015e110453b804313f20c6c16c8a890d0a2a0a105c201041629ca394c4411905183e25882db1231143e1a8872904d63aac00e833f04ca1cbc28787a518fa090c2c081cd0e121c343d687a90c1e260c01c8af08c1f31f42c0824304d60d441a385db0c1e17dc2d387e500723ac464d8ae28fcb0d441a3895b12ee047c64d897a8f4b0cfc1a8826504d6143c1a382930a3a142c1dc84630fca3a8c2ed8ea712b6047c6b2897b0f4a326c3d68d4b12ed3a9e01b8a3c9d47260c01b8a808fcb15fc00e8243039a1c2438687ad0f521f944d8844111151f962bf83b90bb6183c6b285f70b4e3a8c758450f803a1f94287895b007200dc4d089af132e15fc15081cd198b3274395450f848a0a84395850f193a35946788c7d98fa011401c896c98fb25cc01b8a768fcb147428589b11306091401c846315e211043dac08510411cbe1a883470e520a4c1358eab003a1cbc4d78ebb0b020734384870d0f5a1cb41508351068e09ac090811b134e26c464d85db0c1e169c4d1472f86a20d1c394828f052609ac75581a3034a32a439781210236269c4d88ea71936176c4d185a7009e183c1ef87650f691cbe02081a5034632a4135801d0fca31f46628ea7048a0a843978ec38dbe01da75fca27159a3af61828d109d4f26841f98ebe998b06940d18ca900f21b6436d8c7f0e5a0a8412289a1131e15fc6da83bd136a3ac47538689135531f613589b115e209141008b2307fe33123f2c1a5034632a40038ebd00fa1b6436d8c7f0dc61cb463e89b10fca2bc263ec04b009e31f415082451342268c2bf85c3077a32047584c7d8bb6264c5138245088231f275ec04f000e3afc75e8af1160a0ff4760c46d16313afe4d089a307fa11b44d34ebd848a0a84395850f0dc635940578ae308da3ac275dc01d0a3a144c2858519135e265c08d82a10e561cbc37186df00ee001c02780af14f610fc2368bba9d5f) (ReplayFast.packedGroup 6 0x15c2003c0ad034606944de8007015a02143008a4b148a02b404280070c02183c4ca87a5086e0d441a3802b147a090471a870d0dca143c34747a5886e28f452587298062161c4d08e348d1f270c3db846f08da0a3c10687a48c1f001c19f8351015a3aac01b897a8c03163c01c841d0d1d02263d28a4a810b02b43008b110112269c28e850b08ba29141a881a3067e069410481ff04be265c042801a85ab0fc42d08d94810b2eec56a833f033e0d3401a808514160b9439482d511ca029440e40898a3a142c056860116221174522835103460cfc0cf81a5132a047c10681ff04be006c0428089103e183c1fd88490fe1183e5758a7d0482183a4d0cc710779265e4d382411775212654389a08c0302b45228351067e0d1c0d281a1146a097c4248c010c020a3c085810d132e2c344ca4997966e3aaa300c8490c02265a633c51d0a26142c28c89a3048229ea600c8490c0229144cb8a4104ea29824cbc479149d212619f8351146a097c5298a45000e265c4248eb9130629cc5bc8e1d0e22327c67b8d7f1d6d2de64ef8273153929ce5378273138d21265298a45132e047c1a38351051a0cfc51a825f015a001c28e81a30a160694588845d1092006c5398b37048229dc1fd8a7c966f021440d4a738a3a144c539484994a629144cb811f06a20cfc51a825f015a14740d1819f0a16069422e8849003529ce6ae8480932f0d4419f8a3504be294c0568a45000e14740d185130a1606944cc898d0902006c01c845d1342265c6ae8cbf1355265e28e850b08ba26846ae83fb135518061ec833f06a228d412f8a53015a2914003851d0a16265c53986011622117459b83f507de2baa59bc11f033e3aac424c089010a207e42488050156207a588c1a3034a00e400d4b0d848228f2300c0070bbe0cfc1a88a3504be18024cbc3d90a3a144c4cc8997161a26ac4c1847a961b0fd4544cdcb1c512a1e1208a76946b06940d180ad137b00dc00d498f86a20d1c0d281a1021611e414749838b12319a4bdc25f0acd25de642866f061d25ce03c8cd11a5125b60268d6f1a51257e23689de815b02b44958a5692b7007c01289a092571a3453549138532208a488c5a71979215e0298d128e5f3004057472b86460ba2300c5890bfd17ce011801f132d06461f98190841701042f9419188d62bfa056c00706a2068c19f81a5032202b410584471952097c490444788d6111c1ff83f91249111e4bb83f112e5082e00380ad0bbe0644522835103460cfc0d284390b1e32a412f820b12b625b44bd8241005238741fa870d12ee1b9423c895f0a1e10dc302420b834a068c0c88439195202b4522840107f2269c5bc8bbb0e5e2bea056c19103460694056820b195210e621c83ff08022b9a21cc97b07f625ca105c0ad032229140d281a10416256c4c1896d12f6090470e811f0e1a1cb43d582a112be09ac0a1810a84170ffc20083f9166e2b9c4d38b7916322eec57d82411c3a1c34388872d0dbe0a8413a8a991c1a15fc51740ad83220fb4522800706a20cfc21c825f0c020ffc1fc80ad132e26844d180230b1e11346ad83cf08da263c2608a87131a26d40248e24815b1354530846d015a29dc10589d2815b11b419f834d0b1e1ed42268043079e130417680ad13f226f4105c2411c3a33143d540ad86a20d1c23682930236007c0cf80ad0482271c048804904ee23ac055892b088e082a056c11b003e1cac3718c9d1c3a271c048804904ee02b4488844782ae111a395c11b003e1b64395857f0f560a844df8e0d1d71135628e85130a16146453d84d51609180621c8a4512b6260c4b684d58b3a15ec3878e1c88730644522835103460d1c0d28ca90872256c4c1897307e225dc236895f0526044413b81a50346006c0cf882d11d6075448a80ab092e24e221cc1a5034632a45228351068e0ffc1fc89a115e22b8c08d859d08da0a4c4e980910092344c54881fd1225082e36c8076832329144b4843910ae082c00f811b09aa06447568600832313544b48a450872215c10581a5034632a400d804102360d441a3846d1936064436b86df0e9e1bc43cf840f146a279402487891546170c3e48c81099e287251acd79126e09dc4e94a1d93ca284c51a8789028a2a8c0be82f103f1258e024804b190226fa0c8c01f0fa201e40258191137d180600f81a5034632a45828ae312c635e226ac9690872215c105801f034a068c65480070b22177c26a89250af211bc23589d70fa21b6463f83bd086e18040ea801a89ab25a4522843910ae082c08d8b10841706940d18ca9148a268426a820b136113560d281a31952268401285790b3a35e426a87971346329c6a3420b804a11ac4d1820b1d5924862c789208417082c5434857887229144b4800710ae007c08d8a1d1bba0cfc1a8825f033e11ac2078a8911e2248c055849712a928762d0804f15ea01e436f879f0b9a36542b9857714ee2a0c48dc419089a13041e74857932e15ec01184d5134616840278cf289ab11ac4d88a890b3a04342e68d71190510e65228969000e066459b8a1d134e2c3463e83d9132e15ec0118c830db21b6c36f8c7f0ed61e7c2e6859d0b3e26c448d84e11b1a102423c89a10922123c09e83bf0872135442b4a1d948a25a46a58d650a3a142c0d281a31a9632a422e80070b2235cc5228969166e28746a5ca4512d2)))) (q (q (ReplayFast.packedGroup 6 0x275c145810a8d9f00f401d803f033e068406b810d0d9e1b6403c804f009a012c5718a0714f22a5451585791be23af456846cf9b4a31fc2bc8ead140e29e46f88db515a21a2c58440e994ba067c0d28ab5009e03a40f980790db21b7c63f8c9d0f3e13542f180d911ce342a2f1c43708aa115c55c8c5d1561135652e823b04ba1b1c53841f3833e06940f940e9809e29740cf81a5021a03a400e802501a6115c55840e9821a29740cf81a501d2034c59b80d1086e115c55c823b04ba2ac462e8a710eb60f7e36786c681d304342d0819f007a29c41ef803f1562239c2d08d328007039452e8003021a03a455a8ac3009e135428e8513166e11ea26ac8e71c050f7e06b823b07bd03a60868a5d033e0484074804f0b42135458c8455166e035c00e803d04762a041efc6c719560f7a26ac5a114ba067c26a867119c6035c00e803f007a08ec53b857b1bd113562d0804f0d7a35e2074ca5d033e2c1457d8455166e29fc06b801d007a2b8c11d8a791af21e34363400381ca03a426a80031d5a2c142ce85e31af21b763cf86df00f9178e52e81a3034a2b8c01f801b0bc6011c70a467d84ba2eea338c45508ae2b9a001ca5d0346069400e8003004a008c2f985e31a9239342f245e38a3a067c289850b0a32069453d85e315c517ce0cf81a515e2178c54045e5833e06944e985e3138d13560728a5d033e06944e481f3803a1792074c0e514ba067c0d280e90b4607cc55a84d5197a17960128023156229c42f1c45704ba03620f9c1f301d1135600e8cbc83e729842d1804d198103a6072807314ba2a54551804f15ea29bc2c8825d007a08a40f182e1154e15dc70140e594ba001c042800f008e0394074806703e613542f18999152a2a8c00f85e500f22a6436f879f0f6a27a22f1c00701d2019c0f98a5d01ca13542f98065008e02142d18671003e26744d189930bc626c450a8cd30aee267c33e89b48ce3168c0038047010a01e436b874f1b2e19c413a8cbd156919c62d18085197a2c122f9c007008e021455e89ab153a2c8c00f897289ab001c00784d50be6248457f45f387f217ca0f9c0e908de001c074806701ca021433881f315fe26ac54e801f0ea907ce07280e90ce229742ef8007008e02140f985a1197a0f7c4ad801f0ec2163c4d3876b1aaa123a0f9c0e5000e011c04281f28ce31b7458a83f915f5178e4d58993133226e41fc877a83e72bfc4d18afb003e100470c40e981ca001c023808514ba07cc2c885e315fe2ad44eb89a3012217cc3e886d70e9e1b9c6bd8a9500d628ac07380e904d609dc58285df0b7a33540f885df008e1474289851908fa19c42fe84eb092e124c42645f388022bec1f683ff18022b8a2f1c007008e02142f983f90b42178c2d083f9131a336c4ca481f8af20ef22f9c007008e003c0428a5d157a26ac4ef801f124201e436b874f0be628c40358a9d0b5e1dfa2f9ca5d157a277c4d58007001e24844d78b230bbe0214023801f00f21b5c3738ca7012207cc2c880e500e605c468f8071165616f466a85f304d619c62ef851d0a2618842fe847d092619cc3388497109a039a2f9ca5d001e2484023801f00f21b5c3738d8e83e703940038047010a29742f984d500f21b6464e81f315fe2ad463386c714f107ce04285f314ba039426a8ead000e01cc11281f300d6021402385f314ba039426a80790dae329c36c8c9d157a29f44d589df146238d471689af1a3e2bac2c28b23165636f459344d599ae001c007881f09aa0fe4490c9e507ee2c5226acaff134610041ff8afb15c6248426a49e587f20fcc3da8aea9393207c55a8abd1586167465e40e5800e01cc03780e50449245e20389168c572af41ff8ab081cb001c034806f00da011c0428a5d01ca11ac4df862b15862ac454589cd157a26741ff8df68c5718ac4f689e513be27246d889d293db265436b86df0e9e1e7c4f487891bfa2c8a4f4ca9d154635e454849bf880e3002315ca5d07da30044ad862b137e0ffc5488a270f121c7436f857e937f18ac4ad89ab14622a745bc89be8c57277c1ff89d281cb001c037806900da011c0428a210c5603944ef840113b503964f48401145e269c54c801f012209cc07249e9935628c454e8b79003e26fe04880e581ca1b5c2bf462b80d201b403780470c5626ac51889df153a2de4586462b80d21474289848114ba177c2c885bb0ae201a4036806f008e2b144e489bf131a168c00f80790dae1b7c3a7879f1a4217344f685770c5627a2562c06f132a1b5c3a78d7b148126563e889949443001c034806f00da297454589cd157a26745108ab90b46007c2008df90fa22b0c36c86d70dbe177c2dd8c7f0e9e1e7c6bf8d2115622b246928db7158931f663c869e9803113432746cb8d9618fa142c28509092cde22a8ce2962301746ea46ef8b0a0b6c3774b0d803e1f4404880e50dad2b5613982f71c6633440f34a878e162ee253fc03f089e338a51ac3f307bd26f60d181a500de006a4d0c587006233240e646bb809a01e2072c6e70e9e079c07281730d75265e29b81bc8dbb0fdc36e497b887229fc57348e586d61a7a424cc3d074d207e55e83f915692076200857b1c111ede70e87a5998a0a82347cd711a59183e1fb85e482bb09d46b18d28815b15dc67a400d801a0572042c007148a2654088811b138601744b4402b8bf2) (q (ReplayFast.packedGroup 6 0x25b62118dac8f9301bc3e44963808a341a4afc1b103660254646472b82ca06d20b3c2c102ce1caa4adc5370fae1f8461d87e30daa06f473c8277170d24ae1c686a2924b0dac37d8c3f034e34bc6c9492186d6069a48dc1ef19fd239e2998e3e909b14ec1cd86aa905310b424a84808f2314dc61d87e303760bec35141c7873a04240e347898a5e153a3bfcda108b91dee335830e8ec314b42a7475d8316369a006c091004e00323adc5470e1703e462044678a9e119c35146f1872e2ed2373c54907421aaa367c34b0676074c130467d86e60cbc0e98e491ca919c6216849508c1199e358853b0cc319a435444bb808612ec730462b8a5206ca2f9c36b0351179605281a88bc7199c330451d8742367a28cc03d04ba078a265c42d0a3e112c24044a3809a365a223cc7f193a1d7221cc04309950f7e3dd853f082e162c6598dad0a4a128c24143d98062161c1df428b8a4a10b4676424980be1aba05fc1a3034a02fa112c2db039d07ce2c7891a8333016c70141918af6342a074c20f05d10396249860681130bdc1344085889a17f2001c0e50006018c0cc8eaa8007000c4b481991d562c440cc8191125629741a883470c0203a4042800700c2017414681f3011229120f9c05d138502260308089148209cc04088288323039421281910333003c0198006832314742898cb71d55050602d879081d304cc59b40e5800625a206cc0310b0e0732042c10d166e0212001c92b000503463fa815b0fdd01a63498220803b1c24378817c800701cc52e8351033e0d1c072800307da3534315806907f210041ff84390ce22b8c068800f003a00ec01e8447140a29dc578846d052615ec4e98049022a09dc475807712da1b6436b8a91193a1bc42e187c9190a073c64084cf05e2055c0be8a2681a329740cf81a5137a2cdc06c8a91025608ec12e85a313a629dc3bf8023188a1b1a034c00301ca29741f68d4d0c5601cc0cf81a515d60fcc1fe8aff162a115403489bd03e501a61fe8b1507e62bfc01283ed06a20d1c007803b00d206445078b2308da277c149804900ee25b436b8a9d0de2170c3e48c851902133c1788b7f146102fe01e801a80d3048408a895f1629000e52b80e500e629740cf81a500060344034801d004a008c01089bd0ce202fc06c82250cf901a6068800301ca050403485e507b226f401f892515cd01a6072800301a2050403489bd007e00ec01e8ae715620f7c08a846d13a501a6072800301a205040348a5d034606940748ca9044a2eec58c8ab9153215ec14540e9952203a40268ab113a604540cc8078844b163c702419995623ae428c406994ba19c404f8199033e0694007804700de01a406c8ce30bc60974086891714ee01e4548824913a50506068800301ca29740cf81a507720504112800f008e01a42f1845508d62cdc06c810d0476097403c89a114e229cc28c45e39572178c54c45e588d62a6402685e508d611e42f1c9db022a3ad43c44225828203940398eab007a08922e9c11500f1146636b86df0e9e1e7c6cb89e8851701343d140e980e603744c780e9021a04ac2ce8a99009a25ea0a0c0d1000603940a08a450ba604344de803d0b8629740cf81150a321e643cf8c7f193a1b7c373807b01ae0a2c11d846d0d8e2eea2e9c47908d62ae408a89da8283039400189bd0076034436e8141141635e42358a128283000c4de80e5007a15e436e80d100e629740cf85d30db21b5c63f8c9d0e9e1bc437383bf0bc611e42358bbb0d8e08ec0a045e588d62ae22f1c9bd007a15e401d807306a2067c1a385e30526321411583050bca29c455c81cf081e056c43245e58b860a2c0378d791632287420784cf0f91178e06e85188ba71b742e1807900920a2c23c85199af203a2145c04912c6276a074c51d0a26142c28c8ec11941034600180e501d2034401f828b09ab1b742e843df834229dc502857b15e216742e687990f3e327436f8bb90afe3afa145ca5d033e043409081171562273423c8ac30b3a36543cc8c7f193a178c26a80d681a303a400180e514ba068c0d289bd051610dc22b80d107be174c03c86d90dae31fc3a785e318ba2a443c4801b00d217922e9c1a3034a011c00d43df800626f403981c90449034652e819f034a043409080d109aa31c42f1428b800626f4072807314ba067c0d281f381b2097411240e9800603940398a5d033e0694000801d004a008c01081f3137a048405f845701b208ec12e8a6f02ba17cc2e984790bc902fe53b8a050b2209740f182df0451000e0728a5d000603a405f801d004a008c010828b08ae292a145c19f034a036412e8a7713f2163c26183d6817f29740cf81a5017e0a2c367810d01a62cdc06886e7047609743ad83df17751b3e14580bf1d5a1b3a373c437103e19c2367ca5d033e069457d8455166e04ac06c89d7047609740248a7900f21c2c363428b817e048414586d915990a2e0908a5d0a3a067c289850b0a32069463f8c9d0516292c62e843701b208ec12e86c71d5a29ea145c12114ba14740cf85130a1614640d2858f08ae0f5c06c84c1047609743638a7b1506013c2d0857700f235c46fa40bf94ba003c01f803d017e1b3c21b80c1051631fc40f8ae30ce229dc0908af4817f00f4007823b017e0a2c64e86c714790a2e145875f0efa293a145c1a50342013c0268049152a) (ReplayFast.packedGroup 6 0x2a0a0a7c32f15a9036e0ea8b0881331b9c1b883b1074215241db830718ce1f4c06d819f0d2e053c1ab8099049a06b414a86ae8c5f2dbc5a5810f1705006600c80170215053e0a7862f05950e961af83171cda312c1d24a3d86ee28f2685c36f07220a9c685472b8a4e0ddc064872a94570e2c5154d13872e344a48dc2c7123535fe1af869e996316fc6584d6f86e2374a3a3c5650b221d1a48dc3291235121629f8485138d359627a849c9a9707546a54cff84122d625dbcbb719fe069a339c39b0a8a19cc30a860c9ac719ac30646598eda19621d9c36f055e0eca6adc5e704c535561c18e3c8dfb0e0c15d86fc8ce715142b886730c3618326a5c0cd04bd3526164830c962b0a940f783971629319615281ef072e319230ec3810c39351e208808c8c631a0434386309a7b1fb43524d338c921a52673cc3b0fc62ac253cc39106de0a94673462d871e39aa0bfc32906de0abc316417b86ba29e2004c17f001205ea133c9ed04cd318e67a8c631cd91fb61b587e70fda28161448a049a5f075406682629a4b0abc1c9836f19cd081e33b820695d70e6c5754d1f872e07bc15583251a3e1c1c3f5892b1cf2192c3048e7e9a3f0c94155838d0a6e265c0dd80dd02e21bc41a5891a9a0f0e6c33586b31d190a261b58d0681330a2404c4303870e195418188e68d9b055c0ac86cc99c307d414646418c823382689cc3b0fc62af41a58ab09a1708c463087e70e062ac2683c6fb187e069c681c2d91b2533fe16d8d9299eb0d8c0ad81a699e70dec1d34c6186d61bec61f8c6095630e3455849e5870a2792630c5f318c21a7a676c6fb034d339601e803b05c9338e08b8b4a85db0f9c2e240e981d20bb2242c48507ca127266dc015001e035266bc537071a06ea3c8c38d0f21265e1c68996899b14942318515099933562a48109038e10b430f8207159312045d584931ad9187656486a4846f08dc73b45ff8b2217fa30cc6190c3a15c217fc1870302006a11cc3870a6e24ac17f81ba8133026411c4a1d943a023253fc52906ea29fa669c4ab0a3d33261ad83a8946b14fc5d5498f931e0dd40cf85290ea2180c51a89cc960b0e645824abd8a6e0e3461d87e31579331632584ea832b01b40ca49e9858227a219bc707066d1d1e111822b00c207e2221c7470885330606b8b72997f0e041d4418f80ca063a65bcc4b1b2532ae1c98c408b6716c42d94ca998aa0e9a650c49d180d327e677800f19c90ec61c983b0993316f43104c91816e0272646c36b0bc9198e5418d9c8c8718cc17342c58952198c32182c499072f3c17c8be496c30fc45b04b15871a2c52639c2c10615287602f8a1c98e3151c633c3b700ca3102626c37302c603240d64c398fae1f8c4734bd3950606fa5dac5030a0e12125d5c42d090916ce2d9860c96ff2eb4677826496f314fc23d4b3780660232595c01102152b0e29a838d11ce05e45614b27858219ac1864b2380be065258ac231051a319406e8609162a265a58cc0611bb52c5661c8e78962319ac3734b0d873a3132584c0c904bd2c16337818b061d2bfe21f869e95f714a46a249db85822a74627869913b50b0e161819494c315241d08a6085870b0c0a582e495e30d7c34e4aeb8cee1832573c72708f5276e1608c4f072e1a6c4ed4ae38a7e1f224ebc37313ae0b9256ac64503b60baa4f6c42d08c627b47054a7994f21792568c35d0bc92b361d4874b187e1a72564ca050fd92b161f2847e958730e40dd4abd925631cc0dd4ab98a0a14542314ab58e960ea254cc38115312ac673c8bd3132d2a9e63185f29483187c5204aa38d3608d41ab4a9d86e6077c32282e6945714dc5154a998fae1f8454ac791140928f60678a3c952329e40d34a8b83be19141754a83820a340a15cc2b90e791de61c481bc820f041c3bc4a8183460b0c6264a7d86d629f40d34a458206291253fc1631d2d27e6070838913f129f66318d9294f7057c0b1801a94f331541d44a77987a0ea2539cc3d037929c62588d9894df177c1304a619932019c6e24a5d8c2a15c2522c0fd00350b1616286308d971b2c0174a41873e04246484a3d8a5206d233ac6fb014519ce33a8672946b057c00d4a31836606c401d8cea8e470a7c3914a2f97562dbc5eb8113170528ae07081bc944f275c1764a21807e0f5a50ec05d0a39284e2a483a10c19283e14e8b868ce719cc2b8495f8a4e257a217c235085d282e3358206940f0dec62b4a058daa0e9a4fcc535037927b62498d448e470d7c5c287230fc20cd436a83a893d30e641ab498f86ea263a4f2c1790a6a06ea4efc1db04550f161e2859893b715c433681f70619275e1a5826693a718d43ac466d8cca19b42b849cd86ea06c24e4c1d30455271e29f8480938700ec715419987ea06624dec04d15a926e62d18d2c936b0d7c74f468580521a124d8c3f51c0526be2c38dec935716846fa49a787f632fa323c3f11b09180e008860282cf191c0b3477f885a1dfa410c577104108962c2822492270a7448949a3809e28d22bfc0210afd01d600f8074933f0dcc72a4259807e09624cec0531a7926661b38ea0925714dc49548e7870e239a414c539105119c62908670932b00c46ff402f805e36d24c9c3771c6d263e2938e46931b010c6d9497b80da38324b9c3931a291d460cf8750838f151c0e345198b22146221cc5930871))) (q (ReplayFast.packedGroup 6 0x1db426284d313832c2c12b8a08898b0be437a893d0cba18dc50b42ed8326079c045821503fe0bb426244c98b2e2632262ca55149229a450d8a4307f6167c6c08a4d0e9e348c3cb84c914c50bb6031819303ce022c1f6821103fe00dc1a9851b069e145c1768d5902a6006c236809d0e4229a44e28a4d0b3e126e3a785791b110bb6031846b069e0d2410a819301160fb41088219006e0d4c28d83410a2e04bc09983af013a006c0a984c5068208441a48215075e07fc10c869b0d321a5c176849b0ae21ae42ca8694898b1a5c24d84fd0d72131434a419381160fb410a81ff006e0d241a7805f138235b418684e319161ee46c6819313de37b24e0c21103fe085404581e707da00dc4e08a0d1c16322c27284c313c5283652683f114a127061f6803706920d3c4e0830d0492322c0c989e313de28341fa83fb15c9283657e83f115d127be2888349025e31024f1ce3d07da00dc1a98341069e165c70583d31a4612bc17481e3018e09942f3860113de0fd458f828f15ae278c54d8a0d163a0be431281ed05b21f0a4f7c341069e0ba41a4830d15a62a5c5878a091616274617c889e939f1a0458949c18d0229b2147c5750aee2bdc58e86011665079e10c8a588117085410881ff04320d241a78e490e9e022c56c8a9f157e079c51989c116020c4c20a8b2d061a0a3c6ff49c18116086472481ff1b922a7a0f3c0570ee60bdc6948b0103ce38fc592408b9c92329c3a78215042207fc4e7808b18da35ec2d189d1144a27044f78a3b05f234fc0f48a2d04ea11e451b49ef8626336451649d18b46354c6908ae106263364569408b83fe17443cc8c7f0116166c2d18a8d1c79022e0ff8211042a39244e7874f0d321a5c0458c6d1af607b417889d113de2ce62df84e90cf127be653874f1a5207b417886990d2e27bc33c85b919b22c1a4f7c4cf07c229424e8ce490e9e34a410a89ef13a22b7423c8dc915a527be724874f1a52329c66e89ef167211e466c8b0e98db07fc5214a8d869e0d240ff821506260c3434d86991c8e15c45498595155200bc4ff84e30491022e045831303fe2a32045c1ff01162a36528805b1485279e569805b151d278e54d805b15f9022e0ff82150116290c52482f914d1022e1a7834903fe085418682111c92273c3a7869b06a61a64546828d011639346bd827513ce16ec723857113aa16442358c6d13c610ec4ee4e4d8d361a644e58277154a16ec7238571152616442358c6d154210ec54d408b83d224bc4e5841101162a6c08c8824951b07fc10a834f06920c343dc49cf8e9e0d241a78a8d155e36045118e4d061a2b2c17c8cdd1a7e014c55b89cf0f73105427187b89c9b329c1898cd9156d39263cb82190ba22962723c69b0d32165c2b84e3f84e611e44f0428f953e0be41a983490b760a3c5928275082a24ba696cd2d1b6e2cca71ec5a10b462a5a56bcadb0c022b5a4e2ca43148e35ec4e24e3796022bb41f9897e95ef15e42bb8af6988b16bc4ce8c4501b138b612181cc9987014c1398cc290a317d44284e2b86e206b2714c05909a60f8a712c2d90d95330e2d18cc29c330dfc298879c9c2f1d343b8854e994714f41c983b68b0b10b465143c18b0e0f020e8c02d0b0a0742287c99d0a1e1b9438c4d75803e35d270ac02300f130be025807a8a670e042998c2f197d15362a68e6e92ab2554427848910a12556246848b12a91f66464888f015621aa1e0c7d90781289e1b981d3144d383636085529c130d8c0d34b83970611fa593c38b08cd180e36a833286a30c8c593433f833e180a0b3c37502cd08960168224846f040411b400386a2000c2f3833f04c9380e0118bba8e2b016c38a4e0180623802612c537184915762ce855c9a3b175468e430180b60c02654c35d1951256e1be895a89cf14bc273854e9bff138c647493387020df41bd89329bfb0da434e4df986be312263ecc7d0a9d32a665481a89bef13041744df581c2312a61bc9250be60d2c61b4df184ee265a3bcc0e10ef137b6288851b0901323e03683ea96d3323c2a84b3f8b8615c259ec5310df21bec61d8783037a04642a8462f8c5e2cf459f811b16d12e0e4e383ea9443115c510410b9706042c59f81211711365e6cb83d09bd314bc3ce454d8a9a1faa6eec34306720b9a6edc14d02d111ee288851b08f527a60d089e8819b03346cb845e9ba729ec0d84dcf86ba06a265fc35f197d371602786469b7b266437f87e1170936d664282269b670e3c1c88c849b6314bc1c08dad86be1ce26cbc0451b2d119e29784669b4f0d7c7594d8387123682060c0c1003506e62988d830371042e5c1811502322d4a008c011001e042a6d2c3390c19338e2c783ce9443163c5104b3d822a044459e4c8f991e06ea5c1cb8319c62f5a6d0c5311b0606ea6cfc6970582373a6ccc0570111365e1b9803f0086289a6c7cd8f16e2046c5a94d8f823e048459e4c7380ca019c6394d8586861832566c35f159918ae062862a9adf30fc5c24d5b8a620dfc62fc551191e06f2625c3891d492dbe298837f1d292ac63f18c3b04620aa41cb8ab09697149c4c94b2b885a031c24b8bf88eb70e643ad4b0981f21f4a56ac36b0df630fc2f9869f013e356a04cc0991add1c2e2a383930e15131e62f869e87630174595808c860f0ca40f784c70de1093624e847e831f00640c741d5989a) (q (ReplayFast.packedGroup 6 0x167c18685cf0f321e5c63f874f1a862a5c554806d005e27fc27186ae80ef0ffc2bc80250d361a642ca81990b3e173c3cc87970f3e31fc3a786df198e0ef46a184af086e19240ec81d30c0a2a8403b807b00fa266c024810d19d6272a0ccc59507fe15e434d851b0d320d542888509042615c4658859b0b9e1e7c36f8198842719ec587419995560506026819281d31a6c28d83550a22142457c8cb115c902b6109819907f2013c2cb8699015a03a455484c10c920b8c17489fe81d3391c2cd86bd1b6d02b60cc82131c8e022c2e38229000a02b42dc867b06820d3c0a080e912c6094c12a83f91a71095600f8021132105061fc8e470b36165c022814b09860f5c705841904aa2c6c58e81410aee2774032871484ab0fe46e487971b6e2cd430789b9136e115c59940ad842606641fc804f1c8e166c524825505da02b459d42ed8b2e1a64260864905c62864174c0211a36174212ac3f91aad0666109808b0b8e08a4524800512de016c0cc84c11c160fb433d87b31311066602d8e4701160d041a789870aee066470584af0986259407482d912c60abc12a898919ba18943e14255852e1a5c32584e51286252c29989488333016c1f684190f2625f44c481990b722612109ce470b36165c04585c70452292434d851b06aa14441a485090d2e0d3c109896f12f232c42dd830d1312261417c807512a226042ba85db0fb61e643ac864d07ce253a109c08b0b8e08a4174821300ea2c0a109c2e91492022c2e382290a22165c284869b0a360d546588341069e13242048e0b098203a44b182551542084c60742e98116171c1148597008a1a6c28d8355068214442848697069e179c1748cb10992102470583d3098203a44b182af04a619c435c869485d315d45248e470b362a5c17489cf161d0ba63d08d42842728443c38b3283c7007c08e8078800b022c1748213000a25c45478ad90b46078c57082ed06162b3c6ca804d0f3e1b7c0c9430b811625c41098ad905da013434d851b06aa1444284859719622b4c6c5808b12e2084c56c82ed060219ec56f43018b4636da176c3ff07f22b3c56985bf1c8d078e045800512e22a3c0268a2505d2084c56c8341069e348438e874f0dbe1e5c0f182ed07da0ffc1fc8acf15a613244b18df71c150bb64108adf0416280c0f3c02100f5078e1748213000a2b645478a251a421d3c3cb85a304aa1f6c56d4077803e15d432f400585d2084c045869b0d32001432581e705da2a7c0268d430e2e1c7436f830b15da009403d80771c6e0ff458b8735059a0c4c0f181d7060215c20f1c5ad1d12078c59485730b22189459087590bb611ac5924313807a26b4087846d13c10c2e1098a9f1a861c7436f864b1c8e0c044b182cd0e690c061098a9f009a094c4d6801f00ee043c08e89e1162e11b423785c485db0ba4002834f06920c2c176859f03ce350c3a787970fb601d452f42ed943e0bec45840758d3601d20f3c213011625fc4b789671a421d3c3cb80570b46022c3d985cb07da15e42bb8975130e02262608e0a80eb09542ff400585d2084c1a783490616022c34c8697000a022403a898881131a6434b8089155601d62df807481130134044859b0b7e2cb451d8d810e3a1d3c36f879703262be418983ed1c16130c260830083270ffc7094089809a1a6c34c86971c8e15c42b9819303ce01d40448a3a83cf1a6434b81e683271a6434b819303cf01d459641938d321a5c1ff8af900eb138433c400585d2084c1a783490616022c34c869700ea391c00281e7032638dc33c8e3d099e0bb41fc83ff15c90bb6045876d12f100165a283e1000a25fc4b78db912e900161f0800505d90f8634c8697146628ec5168a291c7a19e426783e11a560b52002c2f7000a1dcc6c08b00800b1a6434b871b0e3a0bbc36f800500f6133c012867915f10bb654f8a971b8a2a4a03ac08b168a0ba4109859b05da2a7c4b78a9715560fe42dc8aa500ea1b7c3cf8db70cf62aa203ac3f900ea01ec4cd80250042094c54989ff04162aa42bb89b10e422a6a176c59b01162d14174821305da16e4596898914762c3c1fc8d810e3a1d3c36f8797062701d403d8db71376008459d825304162862176c08b168a0ba4109834f06920c2c2e282ed05ee259c5198a2d07f2362c189476d87da022c4bf896707e21bd44ba8965098b130c70542ed939e166c0f6874f0f2e084c04582ed0627259c5198a3707f23222176c2ed07da34da176c94d0d022cbc1fc898a85d3022c11485d5011608a42c6828f8d361a642b841e793122c3c1f98af8832725bc54b83f31525022e0ff8211042a022c0f3819305d20fb418982ed1c8e382c69184c3051e2b4c54b89c114590a3e18982ed1a460fd414785b91c7a1a042e587970e9e13145578a8f15ba279c69444c5955a016c3b98a231a5228da176ce3d05da0fc45148a93159e36043a787970cf6126e57b85ca85db38f424d42e98326079c04583ed042a07fc1768e3d05d2131424dcad3152e28b4572849b1b01145e2ab84d3875e1ae2262c3f114990ba6288851709d6382c69184af09860ba45708aab14760c0650c825716750ba61a0834f05d238f41a4830b098a2a3c5128ad314062b7c0a28300898b38f42628a1f152e27fc55482fb09a60b6449e44c585f2131451c89f3145a15dc16c86250f8634fa262cd810e36) (ReplayFast.packedGroup 6 0x1e24360826c8dbb03dc1ce86cb84620aa414946bd86462af235dc39d0fb91abe5b78c4904ee139a170c54305c109b61ae826c8cf70e3c33d469b979a304c13f8b908d2b030c12f43e18a5e0f8233dc31f1bf519e615585dc8cbf03dc3ae465996be19645b142e181ee0b82263c4c71cf119661f88b668c930df41d445ff8d220c721b3c367048a06a22eec371075d170629880e10b81173e1ae8e188b930d7c70c45c18712317a2dfc3f916b916e634686830dcd166e36083a68b2b0e8414a44b399ea1ddc25945618a5203140da455b85820e6c3bd44e997ba2d341fc8be089ab0fcc5aa44c998aa069a24dc3931ce9123e1c584e688b71f5c73644438f0610a661f8e6c86a30e6c1a843e1891615421e0c52f1cdd0efe1538c6e877b0e4c71143858b42172a189c59d0fb50c2e32c871a861316ac71442ed80620f02174c531070a2da2171cd3717c50b861ce8c40851f14e428f427987fe2d82136c381074d09a61b586fb187e2bfc2f94255954e23920f6cbbb1c06184a03cc049022e100403c41e7887a1ca20eec5811c59076e1b58c5711c905062d18121028103a62bc802f0d9631fc2b085c8811701543be4085809e079a03bca5107f225aa03ac7a11af500161a98349069e022c002820103f607f403a83ed04aa170c3e48e47010a03a44bf83fd00ee2c5a074c3ed0f92170c1a98349069e0ffc1fd807712f902161f687c90b860d4c1a4834f12ea2bb42008ae900ef326c6ff897680eb09540ed8077010a01d400281fb0402170c109859103ae077407481ed14b217443cf86df1436085e025819283db043428d850903da046c08a8c8108b626a467589dc83db320455d40e980ea135407441db949a01de03b81ed0009021603a8077000a07ec10080850b2a084c5808199156d02b62608c76810b01d400281fd03f608040ed80ad04aa170c1098e470ae6077404282690b9a1e643cf8c7f0dbe085c7188ab284d32afc5768a330242009421d804b0b6d0216109857300de09a4042826d15b22b3c56f8a71140509b6136812104f2123c03e843b0dbe343c57642798eea1b8403e426d95662b2c5638a010c4a3892134c14b003614441a484e319fa03fc620425580ee294210bc0251ba102b603b8005015a07b62cb821314a102b60f681db00ea00140fd80ad0b222b0469681210db902b60f681db00ea01dc002869b04262c2c5728db7004a12fc3cc89a518fe317421b80ad1605084e34d8699167d07b603b800504021a6c34c8b011642170c10941db80ea00140fd82010d361a642cd8e4703b607b41098b2083db001410081fb00ea166c72381db0b3e06640f642138b2215c20f6c077000a07ec34d851b06aa14442848ab715962b042c88cb083b7076c57681991565076e2ad802508760ef43ab8c7f0ed61e642e88abf03b304842474077811601dc4b5408589ca021203bc07701d300141008a58810b1a6434b85c1061219e2002ca43000a01d6045896a800b01d4042800507f201346934005810a1d3c3cb871d0dbe01d42d18005041e1a2c0ec85cb009a15d42bb80e9158e2c2c59984011aea10246a689b683b3001434580850e9e1e5c03a85a3093502b612e8604810b013403a8005041e021420083ff07f20cbc0ec8ab3015a2aea0eccd7b1a5207640568ae508d62bca056c0ad12c5076658d8afd08f22772056c04506a60d0405640e98aea15dc5998b1d137e2c2a042c075000a021407481ed0f2903a601280e8810b01d404281d903da076c53141ed809a00141078075010a291c3cb8d291af62bcc4ea84791b922b920edc075010a07643cc8c7f15ee168c66389d3000a083c03a8085148e07643cf86df004a1aec090879918fe013440f8d75094609b469485e90852110c2ee41d995ee09e2074c5790d320b842ca8649095e0efc6348278810b00141078a47009a01d4694808501d22c6c0ccc12109a905062e68d710d7503a603a85d100ea01340428d8b1c8e16e42dd8d7b13b22c3c57e8d21024228b46dd8065009a35d403c89a5004202547178a08810b013469480751af6391c04287970f3e1b7c6ba80e90b76050423789d8828301d40268d8b010903a62cb89b31c0a37245834085809a34a4723804500ea001410b89b9010a16e43da8b30810b26e40268d291af6391c2cb869b028216ec0748085181d050672385c5137e2cc2074c8211c8e01142e28ca508de13044f540ad8e421ed41324075800a085c52c400580ea001452c40758b1a175414740059492001404585c7045202b403a896f12ea168c2bc8def12f203a4000805312c2172c2d1879918fe022c0a0846d12f9050604584bf18ba257421b803d807a094c0948cea81d3022c6f789790b461a6434b80e90f2e1d3c66e81ed13120bc459c40e98af2168c2e5407580ea01de1fc85d107f2013c6c54075815a022c2e382291492001403b8a93009a168c0748d430e9e1e5c3ed807515dd03a657286990d2e2be407484e90b7e35b42b9867907da0bc4134407787fe37040028a4900ee06641ff8579198e12bc0a086df0f3e173c13c85611552076471289fe8283292403b83ff03b60504554802f13fd076e2bc83ff198e12bc0028a4900ee06640a581d9009a09a41788a5109c606520ecc14b00821a6c28d83550a22142454b8aab1962076c0b6419987fe15e41a4834f0c96))))) (q (q (q (ReplayFast.packedGroup 6 0x143e2d78133025e2dd45c88241005226742878c450e2e10dc5f78c9d12da1b1c60544138d12305a171c41319162fec10f82e31761104e0f2821f17c6104c5d8831105ee20f44978c1308d611e46028119172124be14b81e50c1209d44c8892f180a11b414849919a762fec4888b570b52043408c811f17222dd4019898b17de378c605821f17c6104c5d88d530e2e31fc64e8e009317018c4c4c40d01192446090876d19a227f2232c59d024210044888e0717f6012c5d884e308c9261e2ce83fb1b2a1e6463f8579120a26540008025177a2d5c10881ff17b21e8c5e64035974a00d43cc46658cca0b2418744a5894a16122abc1c1037e140c2ab44fd8a3e13742aa84fc930b130c510417d828a0bec0be48df9cda237a4c0c3810a5e34f24bfc2ff038d25f608c8cbe849f001412741958a52065224dc36d093525e60d08b0c84f30fec13c455b809a35d216dc3230ab5022e1fa808a83a30b6c0e845178d62145a217c5f9085d0d86026836092ef338c6cb497586ea374a3a3c5890e8d25ce19189da92e3125c1458dd5034a068c1f480b500360f2c64b496f885a125c4e3471586fe1c5214ac3950d660a522cdc59b0a9d1a561bb869492d7265c13b8e788e5f00a439781cc92cf0fac23f45cf80ae34a46098d211811044e1ae837f0a62173c1d4811314e525961ae8a9092c30e046f445e586c61792356c53b0d59257625a8cce92a30d744a7c3a90e961bec0d445638c7618dc2b144b38c7a12ca175c35d07520bac566475986ba1c0c61d8ad50e920a5c1d444b3893e12ca175c6330e961d64175494d862e252e1af8a070d3925262f38d7e928732dc1d3493f8a5e1a9249ec7e30e7a09c435247798a621de248cc22f195d24161fd8c6a8ab314842ac48fb8d6e38e2428c6fb187e0a245db45118df630fc288406580ca01b45c040d390a2208a00ac015001e034a183c66f060d039629f83e501c9212642481ba91bb0294654484d86fe0a7453b87789053125c6a248218e9a1dc43c447dd891a154a3edc0f91b391f0e2fa86d08f6f14c42a74671873a19c233cc3910cf11ece3c0854e8f2b0da42fa80768ab314e424a85588ef70dc42918b470ef606c23c9c5471882319c4af4679866219e23bdcca30ba625ca368c35f1cba0ea2146c52f0da239b205fc231051a316405f825e820308c405b81011ced1dde2168ac88eeb14ec35a83950d5513261ae84c904d91d660aa86fb12411bce61d8c288d53150435446718a7a345462183b68cd70d0c35546618702119a259c15b0965096e30d8a5c849f093c12d83568c73184c31287090f8a197213ec579009a09f40c945b7804a0ff402685b6848b091405745d3812a00ec62145839882155e19c81b28a3701740938d588a2f19ac42644d38092174a179cd7b19a238ca15fc5df0b7615c208bcc051722045c5ab414982920bcc15f86f302f90036490800d0be511ee29b847a83b71be43eb8510835f32a426981da832b0f1c065845c82a312540cf842d0a72148427d84f300de06bc28f8d150c0e36740a88399032914462f988e509a7027c2f3867088f70e3461d87e3132e1a9406e860910510d4e2988b6880f701ec6b88820869f160c06c81cf0c7217b2095c12b19d50d261fb8e308683168c026802300f615ec67c430d8af6361a173c04d06c21db2155c5410cc10a4e01c8063081a0fac659828b07a50a1608b8cbc8427052c271819500da33f41cc897b04260c8c5fb421389863762074c4c3178101be53686810eb201bc536834f06920c3400283410d0e0b9c5218a3f149229a43bb82f9127d01de2978c7c80df1d64037807714da1a1c3ba8005069e0d0417288a280df29b43ac800506820d3c037868705cd01be53687590ef603a4109868700de00145288a3f149a1ddc4d7421386920d3c02184c307aa15945e08017029607e4340830e80ef29b43ac877b00de084c1028076842729b43ac877b00de0a142ab8212850b0d043ac8349075e29b434b86b8842729441fa8a5481d329b43ac877b00de146c28880e9050e0a12074ca6d0eb203a41098a6d0eb21dec037847a84270d041a486970a2d03a63bd875903de29b403787270eb229b428d83410a220d2434b851708f901be1a083490d2e0d3c2e187c91bfe13841878c8500de0a1c27984d280df171c343834f0f9213841a485c31bfe0c3c642806f04261e4c2c785c7000a0d4c1a4869709e60aac1158c9b052603ec6ac877513ee29545318a4d07f603a23c9c00506a60d2434b859909e60aac1158293007203ec04642ab85561ae2223c023185d00d60a58035088d1e363c68bb88f0f0c5c67947778eee29223bdca590d1a29b23bbc2d714c51dd6002877514ea2a1416c89fa8eeb32e416b82db14051dce46e88fb18c624123b6c04d1c291d663488a6c8ea304cc59b44bb82220302230c035191506be291853901fe06bc1a48341076e1d4462181b0835f12542168523033e14e428f81af01962a0c0a68c51067206c20d7c523033e118422e84bb035d1d5e1bf835d03521bec59e8ab48e6b118425d8bd48697283c61e8a2a80070e5c11882c1189e2a040d2800319ca006c6398ce0867b0d2c19e82e4818309043db40b5816a0302394c0bd1a2d02fe2c88918800f02fc003471b852e0c546894715853e3322373c2bf0e791b862458e0c8d83) (ReplayFast.packedGroup 6 0x304c7078726828310042368c04825b0fe40c84129981604a464e8799025a050410f8bfa8283303c6058479028104b60058bcd0af6299c534858f0c0230144d58bfb0b860a4a094ce1d0d8e07745ba823b181e115c68c4115811e302c0948bbd0af604b408a8b57081a10745fd8c05011634ac4d54115825a0fb40948bbd011e302c5d2802d00920454269873103321b6436f8b75181e32743cf858f08ae1b1c11d807f02bb35dc609412d82522ef40058bcd011e302c5d2802d025a09ac13b8c1302ba303c0ee8c9d0f3209145ab8115033109165d2802d011e302c5338a6904122c645f182f1043e2fec57184b91752305a10fc57b070906660478c0b02522ef45d2802d03ba1c4436f800b179a15fc57a8bb112f62fea0aec129177a002c5e6808f18162e94016812d04ee304c2de826b0af60a5c2c78d4d16ea04440488e1d04821cbc38884370dbe0f4c007803903f22d5c115857f060a2ec2096c4bb16ea35340968c0f17f60774121870d193a1cb43cc82a10232301423581418626304a096c5a10af63534607870f03b904a60478c0b174a165c094802700422dd45ab81ff179a09cc6bd87190e3a1d3c3d887650f2e04b45fd808b180a10746c8412982522d5c0ff812916ae165c0478c0b179a09cc6bd87170e321c743a786e30f621d943cb812d17f6022c602841d0c02193c6c88c0f086e2dd40888091048904b60478c0b0b2e299c53482930b7615746094129811e302c06cc0d907da04a45fd840703323012094c0d907da38cc36b8ca700921df206cce330dae329c1798bcd022a299c5348e0b0c9e03645fd87e50116303c2268c0481b30a2c3e440c187ee0a12047c68d183501d66e48bfa80d3002c5ec807516ea00fc094808f16ae03041f6821b1a46322c28d806917c5030602e800b17b204a401f85a30af617343cb8dc913122fea047c07516ea002c5ec8129012a0964607804d0046100468d89b880eb03740058a6500ea2d5c0268401023a2074173407580162f6402e812d084200e40058bd904362f8c6918c8b1ab201a660b8bb104ae2e92019cccb08e5002e5338a6900162fec0348b5700662fbc1ef8c0b00ea2e4423c8c1304ea023c086812701822dd2047c03317de01a45ab800b17f600e44c5407580d22d5c534800b17f6299c0198bef07be302c03a8c05081a09cc6bd84bb02321c645ba872d1a9a0a841218c0e80eb01a45ab8a6900162fec533803317de0f7c60585a30af6050403a8b90806700cc10f8c048067023c5c8800b17f60ff40478b9100d22d5c0058bfb0b5203640f38b750066049c6f18c0b082e0b8a06cc0d9011e2e440058bfb00d22d5c5338a6907da0fec60585b50f7637fc26b8bb108e6015c0ae823b048609046078b7508b2346206cc08f1722161c018806916ae002c5fd8a6714d2043410f8c05023e2dd401983ef03ba0364607823b19d610dc22c84490826304c2d48905181613743dd4413811e2e44005840b88f22fea1f7c08f1722002c5fd87090e9e0fbc1fec47918250fbe0478b9100d22d5c0058bfb0b5209d469481e900ae0bc43dc8bb0843f023c5c88141801603562368bfa811f002c5fd806916ae018c0a08b750066023c08681191a8e3012047c2730062023c60289a71816035410f87a501b1087e11d82431306303a06ac00b17f601a45ab841700c61eec29f85b500a603746098b831aa210cc0ae823b0486303c2c48604811f01a45ab814116ea00cc029800b17f611ac0998c130b5234a438b8c9d03ba0364607823b08aa035404788568283014c2c3800b17f6090471a811101221c24397874f087a34a4110406980162fec10f8bef02820ff4602846d00d22e420a0c1411816087c5f78587009a002c5fd8069172211b46028121122216dc4d08c13086e10ec11d8d5d181d050610f8bef0b0e008c026800b17f60ffc3d1814104430734609421f809a002c5fd821f1816168c1108d291af6304c186c4791721088601187170e9e327441e8e1d03ba0fb45ba8d4d181d087e0058bfb0816162c2da804d043e2e442368479180a304c0908d290e3a26346ff86df174a15fc5d8421f80162fec20585b5004637fc5d889bd0d262f8a034c273043e01a4605421f8b460ffc18684a280d301cc14b81c903ca01a20e6c46b180902be2358c1280170724287800b0d260a5c0f282208017073428785af00b6002c5f7803107de301410f8be3015e1c5c64e8613082502be694899d182611bc5c8400b839a0fb428785af007225b42c583d5086e12bc20d810d1a46107c60b8ba5005a0894384870d0e9e1b944ce8b91024e2dd412080af00161bba20dc50f0b1607341f6803907aa12bc6458d23083e2ec460b8ba5005a051437741cd839a108c5ab41cd8046106c60281cd16ea046c3aa441b804604843aa41cd8046143c20d8bef0b0e3724384875303ba07344ca8c0f047610dc2b3450f98162a2460585af07da0fe41fa83f116ae30145f7850f125e00e40468e1d00ba1c245c8874f133924be6058b7515120fb41fc83f116ae2fbc2878033089e023400a8cdb1c42149c1bb84c3036120f62bd87970b9916066bd8b908847108c5448c0a88ef372c4d5442398b62e4423b8b750066372409387090ea638045f784231a9a303c10f858103ba090c5f1802d03962e9416b8c47182d11de6f584770825)) (q (ReplayFast.packedGroup 6 0x2ef410781d917b1013e01c86df0f3e168c01083ed1bc1010e01c86df0f3e00841f6801d08720c0460b403980420fb40398039177a1db420c8c0500d2045a01cc01f00420fb400e859705be083c5ec855b16ea00e41e189c2807300742618e1a803f168c01083ed003a2f8c00f834117b22ef4021803916ea094c1058c171b6e1e5c65383ed19b210245fd40438b4600841f6801d0dae1b7c3a7879f1b0236dc5d880ad182d00e602683ed03c6010a00fc5c700e60a5c01c8b750452007c01083ed005a2fec0278731177a008c03380d9172100e6016803880871064602402380462f640168bfb0b4200841f6803916ea007c08d8cbc80732fec2d0802107da007420c8985180a303c3478348804700b45fd85a100420fb400e8a670072304c2de828703f62ef40118419180a03045c88043021a04745ba85d303863404677404380463ab201cc02d17f6013c010801d0986106460289b10c1e15d45ba8a21181d00b62048021803a010c6238c17004200b45ab8039177a008c3098c9d0f32017c7308c0f0626304c2e883f9080207345fd405f8986007201cc4c5003900ce0ff8bbc805b00b400e8c47182e00842bb80430986081435f8e0b1cc22f6421b8bbd181e090c16b81cb0e1a32743d487990bee157c2e5402d803a311c60b80210aee2f342618e0b177a00b46cc8341176200cc5ab402d803a130c7058bbd179a00846238c17005a2d5c1fc802317f6184c109870917621d3c6c0402d979a0074261802100662ec46c08717193a00b2019c0430296017c019801a805b00745e684c31c162ef40058bd90086398460786bf0042311c60b8cf1005a2dd4046844f022900b61088131177a2dd401486128043007401084c5177900865f1801d188e305c2bb8043004200b45e6820304122f645ab802309861afc7308437181e0774121870d193a1ea43cc85f70abe1732019c0430d7e0cfc5c7402d97c6002c5ec821b16ae008400e804309861afc7308c0f005a113c3428b74804300745338a6900662f340058bd904362d5c1fc840117f6301426180210d7e0534222844b09f900ce00e8a6714d208245ab83f908022fec60284c315c61f2426b846d08d6132c35f402d96ae01342d18023003a311c60b8577180a01a408b8e068043010c26180e90d7e05a416e844f089606ca00ec07517f600cc00e8bb1007200b45f1802117b2023c6058ba5010a305c3d38257007e2d5a042c03300ea2fec0168be3011e302c5d28d2309822d5c70583f9010a2a1c5de403380ea2fec0478c0b174a0fb42108b57009e00ca00ec01d0073023c605857b0aee2ef40448c16803b01d45fd802d17c6023c6058ba5012e2ef45dc87110dbe007460b8d2316ae0fe4042401d805a2f8c0478c0b174a025c5de8bb9193a1e6403a8bfb003a00845ec87a71b6e2d5c1fa8039191604dc602409780ea2fec0108bd9011e302c5d287a704222d5a03ac01d005a2f8c0108bd9011e302c5d28a6714d2102403a8bbd03f6382c5e684c1097a12d460b857704ae2ec46ff85bb08e61a6c5c880531b5501d600e802d17c6023c6058de5174900fe1028bcc803b00b45f1802117b2023c6058ba50b42168c2ce8bfb179a304c20481fb12f61f241028287177a2ec42678b57190a2ee4025814505e20072016c02117b2023c605807f00422f640228ba502422ef4094812b16ae0134016803f16ea1a2c60b82250e121c4436f81e30fa230145c88dc901a900b60908bbd011e302c094812b16ae01345d2802d004229940968b7500ea305c2c984c107aa102420c8bfb180a183c060836103c501d60268ba5044a1c2438886df03c6301420c809700e904b60908bbd011e302c094812b16ae15ec5d2812d182e1f04112412d811e302c5d2802d0b2613041eb83d5089e10246028bfb00d203045c8412b8042086c5ec412982422ef40108bd90252086c5ab412987da023c60581e5009a0fe42008bfb180a025c01f846b16ea04ac384874f025207aa095cba5044a33c460b81f3181d025e0108bd914ce29a448b8c0f025608ec1238b751b22113c09a85651c42336c04b84bd09ba0faa095c08f18162e9401681e50d8e1c243a781eb08d604a6236869a824300841078bd8822b018c60283f517f501fe2d1804584062f32019cd7d010900860198bfb004201fc5de8045022a2e440478c0b174a10846918c17025230141fa8120825304bc10a81ff19162f8c5e68257176104860478c0b0042348c60b857700662fec2d085cd0f2e008403f8bbd00662fec0ff8dc9179900ce010807f177a04545c88a690b2e299c659840d0c9e1494019402196ae023c6058ba5004201fc5de812b181e04a45fd87e50242046c602872116e904a60478c0b025a304c2ce812b181e15d408a8b91028211b42e68c050f3e1b7c094412d8256303c0478c0b022a2e445d2840b07f2168434780848257023c605807f177a04ac36f879f025a389c602412d9b8e3002095c08f181601fc5de804502521ed46024129880238c203fc1151722023c6058ba5005a002c2bd8bcd02522d5c0c88c0f0b1e04b43cc8c9d1c3a1b1c5dc8b7504762f8c01f8457025601fc6028465182504b65ab8c0b02ba04b45fd415d96ae302c0a0847902b906465ab800b179a302c01681c9052e07743888c9d0dbe1e640968bfb02823784223859d1762) (q (ReplayFast.packedGroup 6 0x1b4431b863b0f5d06461b183a90e961bec56686d10be624842ed80910d9a158a0aec2a71869050638187e71256335c32581710cf504d609a8a12826f1be43c087d70be62bfc2a8413588f21472099c09f02aa18cc2f38a2682630a2c277806e825f179c414412d8a8e03e4095c4971aa104561e483cb04b604545e987771425023e1be808e82530f94216849316f1049e2a1819f092610b4072851f032a12ac541411b8726150c08d83bc81970ddc06181b4817302e4065801a824318f44a6411d86ee394208dc5d3076d0466255818302be1ba2074c28b12e206940d18a4b01ea03a2078c55701d703c4075801a822f03c474d41158b0a129c54141038f021d8204cc49b013103f62aa85231b52067c34b816f08d212da074c3cb0035036623d81da81ab1b5413640c186ee1b4c05b81b1019219c2057c3b70a460ddc36985d3036102b63678978812f0b04582408f853a05ea045c08b18460fcc613408b87fe0fe460f408991be2362042cc3b0fc625aa03fc3e118f6179203ec4950fa901e61cb8e8080eb0a9437840698a7a0bfc1db40618a5e14c4486405f866a08fc11e894e80af30b424e404f86ee06ca026c8a310ca056c45f404980ae3502022c35912c1010e3348a12807f179c12a403986ea18aa01bc0c50a52151c07c8582806b125c0628afa8067122c4b040318a622132016c1711989008e1cf86ac803f30ec3f18cd71cbe24aa00ec10301fa006c17f891a802708a401b8222801701440488dae8003023c605801d17de00041fd8c0507e22fec02285790f42023c605801d17de00041ff8b5707f630141f88bfb00162ef41088bd908d6004c2718bb10b9e007a009c08f181600745f7800107f630141f88bfb07da1f245e6846d0b01002e0118be300020fb400e8bef011e302c1fd8c0507e22fec02283ff16ae018c3a88b7500162f641028137179a35640468ba500262ee4384874f1aa62ec4271846d0f95002e0478c0b003a2fbc00083fb180a0fc45fd846b182615e40054023811e302c00e8bef00020ffc5ab83fb180a0fc45fd846b1826018c1f6857904361d445ec8b75042a2ef4005cdf304821c3439687ab00bd00060478c0b1b7600c45f1808f003a000401a802d084e30140118bd917de2d5c0128c0b0af201e410b8b91176200cc0268bcd001607ec6098bbd0b3a261c21e85cd16ea1e642e98c9d17722e92019c01d00022d5c7098bee806300040118bd916ae00c43cf86df007d00c6047801d00462f6401c8bef1b2a302a016c035081e00745f7800116ae023c03a8c0a804700745f7800116ae00940478c0b00861e5c3cf8ca70dbe134c5c8802308de11b46098bfb0b3a268a011c00116ae010c3cf86df1c623012005c0490619000601a8001084a3012000c001181e008c5ec802d179a002c5de8037011e302c2d1801d17de12fc02789a716ea2fec5c88127012a146412e80631a32341422c89748003023c605802d179a168c0118bd9006a00745f785790b9a330c3cc8797172231fc6e48bfb082230146e880010f460ff2016c08f181600d401685a1082a2fea016c02d006a00745f7808f181615e42e68c6b0f2e10dc6538061180a10ec25f8c0f16ea10545fd808b1722378c68c825d177900b600e8bef006200ca011c205179a00b401a8415004501862128034807f00745f7808f181600fc0c94035806a2d5c0478c0b003a2fbc034806100eb37145fd4069811e36ec6054061803a2fbc01a8b57011e302c10b8bb1006a2d5c0478c0b003a2fbc27187c904fa2f3202fc46d172101160478c0b0b3a02ba01fc04d008900e6047807f181500d60478c0b007e2fec2d08039179a00745f781ff04122ef45f1805f05aa379c01a405f976201640478c0b003a191c5f7403f807e2f6401c8bcd0f92023c6058a6714d207fc1048bbd17c6017c5ba8061180a01a4609847109ba36fc00e8bef0062023c605857918fe32741ec8bb9039e12bc5d282cd035605aa034c08f181600745f7859d1af2378c3cb879b17221eb4396876b023209dc30882a30cc21242030c03f17b200e45e681ff177a017c5ba820917c601840478c0b003a2fbc2358133182635646bc878d1749017e0478c0b003a2fbc70881e70441010e04785d1181500fe01f803980722ef41088bd900862fec02f8c5b1721017e0478c0b003a2fbc2bc8039177a08445ec804317f62854609804f08de3012027c08f181600745f7857908ed010e01c8bbd04222f6402780431721013e00e8bef011e302c2bc89a700a630143d180ae808700e45de821117b2023c60585a3003a2fbc2bc847918261e8c6bc827500ae1e5c5d8874f03d20bc43dc4039811e302c02187990071010e00e8bef0062023c6058c7f193a207c36384370476010c2b38c0e8087023c605801d17de15e40188c9d039e1b1c63f83d9103e002c5ec85a300e637442f68441069e301425082bd0c5204dc3768125109d00e600e8d9b17dd00b600e8bef011e377c605402399b22fea010c4b105d9007600e8b570042302c011820d1799008e0108c0b003a2d5c10e821917b2002c5de4021804200742108b56803f07fc5e6401d803a007c20f8c0a803f007c5e6802d17f600841f680730072301401180671722045c0458cbb00f900e620c8020803f008420c8021008610dc01c86db0ed6007c1f68c05009e) (ReplayFast.packedGroup 6 0x2f7a080c01702d6015c03d8065085a3a0c33486970a7e063c68884e309b6322c23e8bab0c2a186c080851f14d627d452789690d1a01341fc8a5682033444645818f0aa61e2c36a80010d4205ac2858453089618bc090806b0202032402681270d1a19ac68e4127808e089c04584e903ae1a1c2b88623024e16b417c830b19b9049e5e58bc71692387c5e140c981922dea080c693020104860b885530f161b5434b81f9192a3474080822704a2092c1ab83790d4e0d4c641808b11fd040614b83150d161a441078333011634344a040c99682043c5b540658cd2000474187d30b2a298450986870d22019203dc48d118101962378bc5173e300c4e88bde80af152c334800102d6255424e8c07173e013429580570d1a1a1c348806518062f7c5d782fb113d019668883d109c6322c121405794a61a5c3e98a131a6a11d426f40299b420dfc1c48826804b0484409401789e2009461680170d42152c26786691d06000427a805712aa2ebc60386870d1a1a446018bff17be18942cf82fb0cae1f3c3e6871f0eca36041848bc517e60fa4642839b0cca0c3c33982c703ae04045dd8b71005218e2020c529024d009627a8017004a3a0c03281710a9611842718041185a12744aa86bf17e62d4c5f4855307e61e0442086f31029019627a854b00f628f41bb849d00ca138c0d68b81016e33ba012c4f1004901ee1bb81b0809714c462f4025802e009427a8e8306ee152c271804b147a12740d680b7036201946778b808097009400b84f50a96052c230804b019e174c080849d12aa01ac0858c0704a61a3434882268097052c27184f51d06152c0258c2d009e12740328b811926004412c816c80971184020c14b1d0616541d085b90312062c348804114c2089a012c0171d0619a42a083770a9613d402b8025147a25540d680c9009604d41f4810119de02340198e7b02161a3434882c704a636d2025c21509d5009600b866909ea1a5c2a0854b00ae09f44aa86bf052600045d7803316a62fa4343868d004a012c6018bff07fe01ea149cd5907d2017428684ea84fb067c29480cf085a1cd212cc32304b109e614e889a831306245e94259873619dc1bb819f189a367c6fd8233031a061400d4017802e200413c801704b213c4267827c850b0e043c08a950f1509f61c087890cc2139c3c185a5187e0d7c13e807715e20bc42ed857d0c4a359a13ec35f070214bc2cd827d107e0a34418427d862e1fd212cc01704f214bc616884309ea210424485510f0630fc278825884f3005c42c827904bb1e243c18c3f15e236c412e8d7e812f0c8c04b4279802e211a090c81710220484407425d852e179c319867c84b321147368832805717ec0154245848a006a127c343065e2a72121cb6504f216fc60e40b7816e090a123ce6d119d022e0458658848b337c2184243819230c2120c4a90c610276283809c842308c415280db86ee036a0eac3590f0d040605b8210802f235c08080170a62153c3c586d50f0630fc1c684e70f02133c0ea423986ee1414255804f036203240b6410189e2005c3c4878118761f8c3bc899719ae24ac73c80dd0c96182408082258f121e0c61f8225114104060b8854b185a225c2428c2102020fa42838974844b39b445b42218a6235ac2a882178f021e0c3c58c3f0daa07563f1892b15e235fc6d386250afa1e446b4401783aa005c48784f1185a0e04297887b10f2122c1f0835f0f061e7461f82971afe2bc473685e70c6619f443941d5802e240a0c1c6b9006735946034017917600cc0ea8017189a22a200bcc2d0306005c4a3892d0dc2283a0eac4f11d3a0ddc0ea8231030603240d680410441075644e88cf11660a741d24033917613c474e8c2d06ee085c0648c4d035a01040ea81c500650756616837703aa08c4110c2a504bd085e45d8183042e060c6168017006722940198892843f0d7c4b0421789e23a7461681d5842e07544624217842e048445641d586b2122c4b0829d1131005e2a18119002e198c0ea834518ce337a0c1c543073a31041db8183148900ce1af829d0065085e7368c7907c1085628281b083b30464626866303132a0c0c48c3119be07620eac1d91861005e08c81d4801f005c007816c84270a5c24389608423032400d420d86be0a2475940d58f061e2c14480d48417323463d83e083530d8c0d441e783ce353a08ac6970a92161425384a507420452104c73f0e8507fe364874283f71de43808e6c83e71bec61b41eb8cfe176412d8a12829b05345e041e98d6e3912060c5230181079e3d4874083cb0dbc1c986b70e89078e34c861883bb0ddc3c941db852e19f20ecc4351921073e3c1878b0512180a0e6cc71131d04ce2f989211b2604cc47241cb8f021e2c61d86d512fa265a08fc369071a154438987810f061f8c61f892b1bfa1a7c31285a50afa17ac3c7403186be00c2089c7570226044408f8d5a839331843c14199872a1acc73a40fd8582249205fc31f0331026662c825f017e0b2412740958d660262034ce410a46067c34b853b02de1dd46b0846901fa12b428f403b8a462d1c0d8803b073201a404a8d1483870e3c19285dc836b074c56a41978d62065a0d5c299170d06961c6819d18761f8c11c873c83330db416089250281065637c87d706ce23920c9c537071a0d641d487490fc61a9435185a5159a)))) (q (q (ReplayFast.packedGroup 6 0x2200bcc2d001217fc2788017004200444388239005214c42a88781187614fc004836f0a960abc1d7834506f2036c02581bb01ba05c402b83e907ca1274046810a80af1a04275402986620022010c48b1271005e0088017091624244ac81fb1289005e00482950022170400b890911020f843c1842911f9005e03085510f0230ec3bc890a802300241c982af06de1a441d740099176002400880171d0a00840144055805e041a00bcdcd1d06004601080090022005c014c25d10b1005e29f82c50cd21aa4355824f04b500462a580090d721a4401482c5011602242a5805700121ae42a0868d0d221a1c01484f1058a005c02d80190022015202dc54109ea13c416280bb0192034461084eb00b6096c6ed8a8a81a315041f3846b085e18342b881df1bb903262a084f1058a138c0648bab019b2a2c12d40bb8a82181c6a883e900b6096c04681df1b6902262a58057001202ec35c4057802e008400482cd099e152c27884f500ae12744aa80890d021a1c348868d0aa6300c5f4800117be2ffc3c186250b3e1bec06687bd0f7e1f143cc82d50cba2fcc17d84e3175d033631f8c2b1011022e160808a819334445c7408b953a19ca02ac16900a902261e7859312ed0086278808b0a960084044811306ba00241b980c91d061ae4535897301a20ea414b8c610f060332068c38106f62402066c789121d032674181131042243a045c0210112044c1ae808b00f623e2045c08900121d2c37d8c3f1b9e30ac04f8155065e074c4a489d680ab0dcc19781d3029e0b9412d8d848043071401080890012025c4998279065e074c1754021804202ec004402181120d740048097011624cc01087830f161bec36a8ad107520a7449c40218012025c045893301120d7402a80210751015614e893907c224ea010c0890e961bec6158c3f0116002404b823b099e152c35c805707da0f945fe80550ebe0084578408b81120024064808b0f05032627a89550aa5022e37d8c2b02aa19a450982c5029e096a044c089002e03243c08c3b099e022c74188f511c6072c11040c98f161b5400b81c5141e23aa05dc2c50cd21f4c50980ff08de186c12d802b0c8a34d40668c308117238c3bc88ea811313d400b87dd11e101ee14e864880e714bc2a6407185121e0a032c7830f161b54106405980b2215202bc54b00ad0026278800880ab0f7466c83db00aa2f3c2d38b930e4e305202cc80b18c620ea02bc9551941013641c885318c62022024c8051096318c41a4033806601241f884d480932fd41ff8b5080672f9c5f583f9169d00965418024805f068c66940298cd21ae2004c4f50011008663f8c9d005e07445f88e1b177d0026004801702d6152c01080470d722e9a010c06f0012005c0b5854b0a7e133c010842d0d7201ec6038ba714d601340148bb300662ff40248c1b0d061364606851f07e2112c5f8404980b20c243b1876705de1c7c0be8be50d26303402483f919fe2f3a019ca6b085a01bc26784dd09c211ac2368453000230545c98b770b4a04440878bdb16b2086c1028be50dea2f3a014ca6b00de138c26f8bfd08a2112c5f883f107e630345ac8c8b043a34ba010c54b12aa060a004c4f5002e008433b800107363a7429f8aeb1716081c17886a102d6133c32d87cd0eca1a343438691001200cc0238057005205c41848665061e2e7402d82c707d211e401240579006203c6318816801300845c580170d221a1c34686770002133c35082f10cb61f3c39d8d5f0a7e2bac30d839b1d3a081c0b580570cca0c4418782c7001200ac02d806508f211bc03384eb19de14146a2406583e20092004c54b12aa12745cf8baf18062f7c16c817d00120c640288b6e80af2e2c34886870d1a19dc00084cf0d420bc432d87cd0eca1f1c64e853f15d6186c74e869702e2138c26d818d030a015c032802b00b6322c00d80250176037423781b908be382c3b9848d09d2300c0f68b5280cb0b24318405b8c36096c01583cd03c2166202bc54b12aa12742958a5317fe2fcc28f859f08ea0f8c02a8b88804b091405d801a804313d4350801702d6133c3348e83000200840238ba70d1a1a1c3488ba117462e642cf86250cae1f3c3e6871f0eca00945ca83091b022e746428b96804b133c0b884e300522e7401283e314c2016c5cb404781a21ff2019c16b0a96255424e80330aa62e7c348878301a22f7c4038289106d0086334801702d614fc02b807b00ca154c3c187850df630fc37587690202049c27585050242008406e846f0c1a0ce41a28379009602241b5869f0be6179c04f8266804314fc0b58127024219a427584ab095210dc0008e830d4208ec2678c210c36096c01580470d1a1a242c6858b174e2fc45df8d0d00423062023c047013e113c0388073163204940eb82970b321a2c111407182d6075c2cc8687011601345d340478ae6141455c89ed07720f341318245008e01c4039821b1632032420184050b560f8c3b2879f0b9503260b5804d172a2e5c5cc8d99174101c6023816b019201c4026820309d204d417d817d0dee196a09acb6d16fa043c5a14121885a181c5738120824f10b474186690d2e14fc64283e707d2135c090846d08d60aac306842f0d1a1a1c1a1834702a6090426e84cb005615c4229859903c20912090cc07173e2f145d7868d0d0e1a445ff8c0304ae) (q (ReplayFast.packedGroup 6 0x1c06885510f161b5402e88bd10021c54448405d800e133c02e405b91ae1edc079801700b6034a071c3151a26221a069c7811876265c06e878b0daa0e3444788bb19920d6c14b8285060e22c2039c88f133221aa02dc0f30f6e1e0461d899701ba005c3f18e790c120aa41488ab1046224ac3258cd700a2133c2a586b900e6030c069805b01c615bc278820118a607f469941119afe22ea079c0f301a203cc087c007021714c408740f391ae1edc3c080170f0630fc1c882ad19ce08c406d405d871a14c42a88713042e0172039c7811876335c3c18c3f0df6169410b8863115605cc03940ed8916392a071c37701860aa462c85fd00b70ddc11880c300b5034e1188694813305940b080ed01e6006a030c397033e0ddc11880c30552026436540038646000a02cc61f01f60162026c36b026d005e00b88c880430acc316401780420134243848b002e08ec030895501a620b42b3810b0a7e0f946de8369045e1f5c3ef88090ee20dc43db8819072632ac51883b71d3a296c67488b10e4e0e0c5e484e50e7a0bf40004061802e0084030870b170a1f7c3b882950f6e243a030c795002f01342458017000e208a00bc04d0912121c0108061126e1c2c47c8017052a24ea00bc38d002d0186026848900420a5403084f512ad018602680210e16122403084f5120d01861c58489090e0224134806109ea248c15980c31d26312a030c01711e1013608a804d014e0182026c11101c6001c01082950099045608880e3000e2452088c0e30042044408a8e7d052a001c494411582220a5442c4111800e14bc087c5510f0630fc06d410b970a208a016c3e50059038e44d80e30042041e385887e81c7038c01082950aa61e0c61f88d7020e0acc06d41078aa61e0404288b117b61e443488bd0820309d45e740e39d3a21fc01082b500420e3c33783271b0605c4187833b0c5902ee1b580ba81b72e14447402d8fc630ec29f8c2519ae24ac28a802c81a3122c3ff4021919210dc01040198ada0062064c1a1022902f634c84a48163001c46840a986da066203ac23100e902861b58850813b0d744a1409b86fe2122001c3730005008627a802109122302046c35d0b35022e134874a811314c465640179d4a139c06e801680e7364c31285f311ca02a405085e90bde07fa031caf103a60cbc16083730c85008644d88bb0042133c1bf85310aa21e0461d81bb0f161b543c18c3f1ab6038c0ce85c906be1a746d3826f0e66189c16881488043008443f404986fa012202cc49915890086031802100b1013640d882b009a20ba010c8bb06fa018c00380211226034c368406391362c2445d80f90eba0d7c1be854b0d72235c458852f1ad601cc10f855104e209dc3c0878b13e21b5439e82f5074d01867258b850bea13fc3b7405d916a392c444405980421fca02bc299111d01362978e4a80930a643e14011852e0042019c8cd114e0e9445840298a86046401480bd016203ac61881c08053150c08c803301e230c4075802880670dd40b181ac8043152c003802100660122010c0070042152c024c2b71aca2f5a019c9350536247a014cc41068a02742c1402192260a7c48a401999f60afa004c35f0b35001e0048a79000d004661f8010802f182456240119cb207ca003c05709ea00240bf8011000e30b400b801900ba01bc00482af06de0cc41d78345068e0e4c677828b18a6013200cc017000e30b40378009055e00441b78331075e0d141a383931a960a2c04d8067190a1a345bf80631cc200cc0244017800e039400482af06de18b40148019190a01bc0038009055e0dbc1d78c2d068e0de41ca8a350042074c00b4021802214fc3038a350516121c304871300b10066014806f000e0024157801106de14fc1d78c2d068a0d1c1ca8d4b0516026c00c81d30432382c046816b008e0fa45ce8b9b17420fc402440198446097c130845501923542003c009055e0dbc3168006802f018464c400781a20024157836f00520084003806716fe022c0fc400781a20084014800901360174003842507ca14fc00b400780120abc01080d1199a01746778c5306de00a45bf874712aa00241b78089000e2dfc00c80dd002217f42b782cb15460de40258818813700a400482af0201005e157836f16fe005c04d40218042036c6428b19020e109423f4107963232142a5824c81b7008406d802900120abc212800906de0ebc1ca837900222b1430484e710b1036e01480d100120abc008854b093a25545c48bd717be2f14139882505ee036a010c4f50a7e00a400482af06de152c24e8955075e294c1ca81011b662e04286802108fd0406346822881b72034174882481a3349400440c98bbe16c43104089975a33bc12f406386562722030c23514dd00862f08c98802f1d1c6b940118022015a00ac8cd114e318c435401180121a4418e8017001213d40088021002a0dbc34883af06f20d141a1862d09e21a343438295133e01841d88d4b011a018c29f842d1d0e11f430484870111018611582291c1632140198060802b152c24e8955002a2f5c1d88c9f1b1d02ee1b288ec802b042c5178015166d022e3a3856a81131c4c44085c11139018645188c3051a22fa00bc0210012005c19683b50012005c010832d06de0ebc1a18687133d016e132859104bd005e00b805780421fa40044021855e) (ReplayFast.packedGroup 6 0x502008c35f06e600442a7409186fe0d7c298819d0ec231240048da10f021e0c0bc8175187e0c6c5788d7f0e6e18d411e86e6810714c403b854f0f021e0c0d286fb047e17ca028c53101da0e340ce849f00ee119c75285010be217ac326865101be0822006c051001a069a039c0830279009e44d8027114d00f61c985dc804f00f40548026809301cc4644027804e22ea01ec049004e22ec1b6832d10d601ac04883930bba0db42a38cab076e319c07f8a7b1c5600f46eb82c281230e4c0e6406b802e14a46d4811b0365014e27c88c080930124013805280c7239c45540538e1622ea024c0270082012402088d10ec21e0c37d8c3f00a604cc494405381462162024c52f11a22c9c2a786550f0622ec1b680fd1161010646b8007111e14bc74c87fe804f229c44d80411612009c46b402986ba2544368843f0f39009e0138041009221ac08b8029023a030c626899302be03c428180eb1646034c1af8213027501260208049002e14bc3ad88c91162035c46840498082009c06380f9092e0ac409f402780820e8c2a5802706ea18ac024860901f21d6c3ed86b9172609fc5e78c8500d62ed4031404986fa014c1be81ab0e921f8c49f80491195009e0208027012203e42a384971aa21824474837d03561d243f1893f11e90246433804910b9009e1af802706be0df41d1805707521d2c37d87d91b9d009e2a380f906fa04340db842d092e1204304802700a7139c494402786fa0a6411781ab12ca1d243a5872501ce1bec6848dcf0122009c14080530505039e0cd81470e79038624588c880231e0c008873881af239c3f1804c812f14b4021c37d1b590106020835f114e1ffc44d809704f20df4468852d0e71010645387ff113622c4507874d0ee21d843ff827911360e0c50787490fc61d343b880d711ae1a5c1d188d10162005c16280430b2a0adc447825b075a21ac53f8041065e07ac50e89de81af1ffc1af852f11ce1a944b083e111a2182424688c902522302066c52f06f60d7c4da8cf3129618742be87490bb61f8c1e086250ca61e3a060c2b9157902de59580bd0055021e216852517f233dc5ea4083810e020c00d405380a61b0c07340af81f614fc216896f0a3e12a430c40ad81ee1d742a381c7085a125c24081870302181c05a8d8d046e2f541e3897e81570f2c22e40a78a8a03ec30f812a814b0e6c6b1408f84663992042c609098d01a661c8b8480af015c45d4067872e07bc194866d1a91018e1ba89cd02be1ca40d9404f93ca2342019c31710c1008e43188b702b6228200ac8d51192005401185670d6e223c2fa80630ffe029c019887f009e148c1b88a31171a038433c889a80c7223c2fa84fb09ee230446683bb17da393c71087d916e5013e06b8b73007700ec05380a510b900ee3f780ab0fe1008e46488fb0ffe00ec2918b5b0ef6008c43f88d703d2226c0708a2b0e0a1c1c37587eb1cf21adc04f8b93190e33bc24380670202048a01dc7ff10d6323437c8c3b0076079443f403b8ffe00ec46b8d0b1456226a01dc7ff0eea1ad4722889b13f219a446840338ef63302011c7750a7605bc34b819f0a4601a46b084691d21005646a8015119100360a2800c802b005428b8015117600cc0118b0910fd008e019803b1162008c44d80331cb621ac1af804f0fae1f7c3f08c3b07561b544f281a719e607544688155062a229c33382c50199013e0888af10bce18cc02781d500c6229a027c74918762794027406383b62e1a01dc88f0ace17d401d40239162396c435839f06f614ec3588e8500461aac468861713ca178c0eb8758806723243ff80330a2e22c2019c723111e14ec34b806310fe0e84042889b011e00cc435408586f61c8c44780c110d605ec05288dd052e095418b85e7015a229a031c35f032e226c4268535009f13cc468403b8d623042019c0af1a29005646b8015119222ec46a835f0a4600ec45880630ffe1c8c4478377010a21fc060804f113609e403d87490fc6239c46880b703b2368c019810512bd0216279812080c700ec458835f0702396c44780db0bea2a64368887f053238ec44d403b80c61ffc391888f06ee00ec43f834b162a226a031c35f0702396c44780db0bea1f5c3f086d10daa0a5c14c83a711360c5471d8d1310fd005646b8125119222ec46a886b070236f444780150ffe2b44047817b11ba1be444d8297062a344c03a810910fd005600a875b10fd00564358dbd111e22ec00a88d1010a018c453408587021fb44958e790ca22c5444d81270e9230ec0428cd7132e05dc0c8412787021fb473c835f041a0ea43818df0802b21ac6de888f11760054031c1271136256c03141278552000a092c8c911ae22ec46a886b11620e046de888f09e6234432a88e70a661f9c3f68297036a229a090cac311a10056276801482170e1c08541198d6638e208bc0c306ee313402781ad022e14240af8cdf13d1020606182b10642074c629833d046629ec04081f11cc50456108801d00e9043e1cc81dc81fb0c8c07e410b8caa119a079c2b5038500861b8802081a70704124813880bf1c2c470405d8702016c1af8a99034a017c472405b8e920654664400392e60d5400140598a62385c38a40179192005c0e2887f00b20344087405980b60164085805d00b5016600b848900b2230202ece69002d016e29880f300b6))) (q (ReplayFast.packedGroup 6 0x1ffa056c19b045e028c37c8d550d662c4445840718d663a3c14a80011136229c43f888f06ca0e2411788d100e222c2046ce71001d022e0518cf5124d020e37d81a880ab21ac447889b00aa22c2038c19d011901561b1819b014608bc37e401b816e006a01bc0871612008600780370e1622ec007849700b604b42a380f90c0e16ec30484cf00aa071c6478021130213e44674021838e05c438588690042149405640558a5a01541be807110d501ce438837d0a5a01c442d406986fa14b442e82990e71015644e898110bd012601b800e8043218c436808310c1003e0248119000b035c46b8049004219e4024800f11920014685886a8043000445388d711920124007889b00d221ac5618055004222c2034c00f158601241b188c9071214c40ce88b1009a0e3c1938c3b0fc603040de827b1cf10156007819d071a0d9403980691162223c02a80da80d3220c034889480e703cc024c8bb0002229c007853106b2035c00188b100e6282c0244073810e01cc06b40878002229a039c00f1136232402d80b3119a1224029404991ae22ec024826b0002003c298808b114a021c1ac8193052e01cc3d9408b8002229c024826b001e0d6406b808f0116036c0c987d7005f0a5c017408f958622c2045cb15001d01ce6898315012500be5618093005e038a024c8d7009222ea02bc05b11990126000800f1136229c021c3590085003e083887f038a22ec073800f01ae0d64296889b06fa015c39c400f80922d2c007404990fe000402488a7117601cc00288c880e7290443586dd0c120aa407280731ad6235a024c0e711760d64045889b00ae0df41d4874b0df60122045c2b11176005c43588d10a5a023c464807380e6022c0ea408f913615441be80d080e7121c04780f9091222c403988c081cb26044654073873206fc0c381811cce01ca007c011002e047400780f91a621f6a063c1c510fd02de2a280c7092e1494595804f0efe17e404885e31aa2186c12d80b7069a1902069c35d0336034c05f86f90fae340c61540d3859e0b4453e40d186c61e0c502878a817f0e2c49e40b386fe14c40ce83591ab638642a8826f0f061e2c3628c3f0daa2bc41688eb2815702ac00a406b86e201aa033c56900cd013e292804e80230b34008408f8166023a05cc537023d010e1be86ae803715142168525092e013c00d8042815314c4068854e814312744b3409b80b6254a049c52f012501e63258609062a0a5c03c40938702166a048c4970035023615d833713c9000e18b800280e30234038854e81070aec18b830280bb13344b180a080b7110c3b0405983aa24c40d5891c80ab0aec48c40518f021f8c47388b0809f068c2538080805f0dfc1ad85310a9e31242cd802f0e361e02017c35b0a62153c14288b08017335c0058996800705e404d400180020b34008804f0552000c00082cd0022013c734802f00a200041668011009e0aa411880d280a3035c43f88b11586235a027c001059a00442a5815d009e25cc001851314d61ae41a882870149013e00080b10a5a00bc02780ab0aa21e0461d80b910fd013e1668011000205740178c2d10fe22ec3ff811310d500e60ce854f0f0230ec1c684e708ce265c66b85db0b4a193426887410a02024c2154001805e0b34000803901ae232443f88bb111e036c6de80910fae21ac4668c3b02ce02e201cc001005e0b34008836d065a232443f888f0a62394c0558e4a800b21ac6de888e80030004002804f1176223c02c80390ffd001602780011ce2001446887ff111e0144466816709f222c44608179091a0ba2028c3690ec201443c088d71876341c05c4005800239c4027853114fe14a4166801104d60b1414a87ff111e235c08f8369091a02244608c3f0252039434f869d0c3201542f386330bae00141e2404f805e21fa000c02f059a0044041887f111e21ac45d836906fe016c61d8c2902e2017446b82db1162013c29886690002385c17d8eb280bb0dfc02d805d11620e5c16086bc810700bc054887f111e21ac46b8369017e020c4584087802e021c46340e190f22e1443740d7802e234202ac53f085a0152068cced0f05030e2d985c4816b221c473889080c7018c45e40ab81a203843fd402f859a0714008c027113600bc00880a9016a02ac06b836d10fe235c061886a81af02ac738802110fe235c44788c91ade050205cc9e5116102d6054832d10fe02ac1c782c1016a040a055c0ab10fd02d661d8abd13f22002055c3891b4205e4458401b8a4a10b407a80ef016a02ac00d40818d2e15142414011805e14b444d8027017222ec1be8081002221aa040c8bb06fa21fc01887ff1b4205e404088b0817300bc44d802700ae02e46fc88ba8173035c3b0878b0daa2e1c4814087915a2b0c465402f805e2342021c0870901010661f8088805f010c073802f1136005c14a8c4b01ba25bc304848f11ad00be021889b052a005c020842d0a7e0e242988df51d4a153c06e878101ca01bc404852918ea00bc05c880107d23092073c02710fd037e2a08697092e10b429280e912e204c401783b901ea02d464b400d86d614c47528da10a9e31ec0064011811a0c54008404391a2005c013889b117621fc02180b1092e010c06380df170e0a5c09f80dd16dd037e2988e168087015c298804281af240c14c88f681a7031c62940c381fa) (q (ReplayFast.packedGroup 6 0x1c2c46d4009801a006c00f852f070e005c0048862803f14bc00b88ef0702002601980088037001c00580050006220401082e111a5002e006800700ca0434005838d0a62005c00288610a9e139c75283650f020a1430480dd034a218c1168e42801714c4002826b06c602a42a7815902ae1e043c1800b01050036003810d000a09ac032852f001a0d8c2a787810f061bec0d48e0919ea027c0ac81570016006c385800f801e21ec292812f00ed006e002826b021a1e043c186fb035238240ac81570016000c00880210cbe035445c401181aa21da005cc3b00150036003800d00221c2c0174011800a001c00682ad00ca14bc1938d130f65001e00d801f002214bc011854f0f021e0c3f186fb004a009c003800311ce02d405187f6804b14bc2a787830f161b543c087e3002e000c01482890d82025403180b08047006c003801f002214bc2a787810fc6005c47388608023006c011801b003e004400380030ec222cc01288bc803f006c00b801f005a0d8c19380310a5e153c3c186fb187e06a4704809f02aa009c03b8d930076179c31987ff1d32017444540318036007c011c02d004e008c0034027800a009c058402f802e238a016c01710d5007e032852f001a153c06a852f0a9e1e0c61f801706ca00143fc809500ee082c6c980b10c7600e40e28876801b0194006801e80531fe40ea87f68047000c29688011d32224200fc01710c5006e00b8005003614bc2a787830f161bec36a801f06c606a47048cf5013e011c03b82890146179c136888d077e008a00fc01711e60a3400dc0110036007c37f87e10006091a013c2a706de07243b04011802e0042006c38106b214bc00680048037000c00d401f8162000c0458800803712cc467401780ca001413580170036021c45883170199006e043801b00ca14bc00f8017033e001444788b101da2324013848d1182071443f8ac311a204c4016845b1199009e00f888f00ca14bc45d8017000a09ac05c855110fe014403588d0803f006c08680b1002e019400288b11586031a00bc0650002006c086801f0702021c00b8099004e1d2c61f821f1cda123402988cc803f019445d8005038a347c43f4017985a0194000801b021a001405580171ad6229c304804518ca026200bc8bb064e00bc01480650a5e006c08680ab0aa21e0c61f8005002e071407040178a5e043405585510f021f8c00b80050a960e340258e79003e037430481f503ee13e4050402f800a08c4032852f0036043405585510f020e5c45d82a7064e339c01e887e8053000401888a6804f332401383a8803700143ff801b0052003c29480c5033e071424b80fb0efe21f44b781e3015d00a6032802900361ffc0078001000a00d407d85e7114e23441ac808512dd00a600d80650ffe003c04688b900b60004112401b8ffe00dc43f87ff00ca003c2948005005200bc0478061003500be3ff8001011a003c4508365008100a63ff8065001e14a404680291326006e1af801a8053000404d88a0804f0d64442401b800a1d843c0802f1891003604986610e7201e427340059136001402180650a5e003401381a100520164468886b00fe1d843c18675003500a6036886a800b0014059800c800b0194024800480370d941c587810f061f8c61f86a500361a8a002c04300ca0e2c00680270342000c0028029004204b4304893f0fce30fc736804d130221aa026c8b9026222da014c00d004e0194021838b0fde013c3fc400586ca0e2c2978003000a1fec3f787f9009a00a40cd80d3017e1324169809c809f03443c44043801a010c03588d106e20e4c013879300ad010e0218065009322ec14e8db08087003402487fe8023000c47a400d90fe226c02a806500d2003c008805b095e0e24468800d06d62b0c02188b111760e3c193804e80230044453806d98c62332034c0550022229c1b2800f011221ac61f8e570069010601a85e700821a7a032c00311ad016e09881a306aa02444b840598262005a02ac87f113637d43ff404f871214c40ce854f091e3a943c0827b0181006e32686510c161a7434f863b03cd000e00088a700360714001401b80062c2403880030036013c3ff8279039e1d8446880b11d3a0152027c01b10d500961bd80d08007000c012801b001e21ac63188cd01be2342012c003001e029c038801b00b601cc01280650ec1009600780a706b2006c434885f016e01a200dc025001e031400d806d004a003c29480c500e2067c16680a70a8a00d40408e8b0bce28f467b8d7f009e02943f086690daa0162036c025001e031400d8056804b01b40038003004a01c404c87ff111e1c8c464809719aa226a036c003004a01c404c805711a2233431e894d159a22c41be818b038e226a018c01700ae2342012c031000601c43ff8025016214b41ac80ab0aa21e2c36a81d500f6226c08a88b08063015c0584003800621fc03880991bf1001e27888d0800721fc00388d10a5a01c41ac80030ffe00c44588a0b1135013e29480c5033e00d40408e8b0ac233dc6d24025819233542a4819f017a013c21685270742033c087872b08c629840128bd30bf617e4015806d0bc6096c061407180e222ea04cc7ff053e223a040ce8b029a020204ac8891d32218a030c0cb01320182038ce73076601c404a889b00e2009c00080bb111e21ac05680b38e16) (ReplayFast.packedGroup 4 0x40018521001222ec24a8015000a21fc00b847b0e9232fc14b8007018a13dc0094007802a002445d80010006001443f847b0e9232fc14b8da7002e003c00880cf04622c54629800c800b0054350800911760e04001800102a221ac28881af0e9632fc0028007001600364588317114d001600284fb00dd002e00a800911760004001815110d614443a58cbf001e0044118800a800b14e40d081c501f200146ce400b801222ec65f82970015001e000800f000e0042004c00d0012000a00bc00110fe0364435401591ae000c358800880231ffc13c88ba800f0a940084005892a10b46a88007000a370c2b6895c80273a2c3bf8cb5028500461948075002207bc00e8d2f0026175401540118ade019a007c0991175003635b80028017314c0e9809f007e30ca004c5590001001e290842d051d001621684950a7201f400c84808003000400a400391aa000600088a7000a001c006800b003614bc004819b06c6153c3c087830df606a467a809f00220ab400183870576139c39e8609045a1aec0074003800621d401082e1115d0046297854f0f061bec67a800300220a2401086c1116e13c445c40098036002c0068007002e0014004801f0216008c17088e28047005c02f401f802e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23204 : (runProg 6 (evenMask 217) (s23204,get4 s23204 0) p23204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  intro h12 h16 h46 h56 h62 h64 h76 h80 h84 h103 h108 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have good : Claims4 f s23204 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4750 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1019 84),Z6188,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1837,(R (R Z7464 u16 16) u80 80),Z1837,Z1837⟩,(R Z2783 u120 120)⟩,⟨⟨(R u84 Z173 84),(R (R Z4936 u12 12) u76 76),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1170,Z6386,Z1170,Z1170⟩,(R u103 Z2027 103),(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨(R u103 Z342 103),Z5257,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1380,Z6580,Z1380,Z1380⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3460⟩,⟨⟨Z550,Z6012,Z550,Z550⟩,⟨(R u29 Z1557 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2529 49),Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4804,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1036 84),Z6246,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u108 Z1859 108),Z7742,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z2835 u120 120)⟩,⟨⟨Z256,(R (R Z4980 u12 12) u76 76),Z256,Z256⟩,⟨(R (R Z1224 u20 20) u56 56),Z6432,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,(R u45 Z2089 45),Z3211⟩,⟨⟨Z372,Z5464,Z372,Z372⟩,⟨(R u84 Z1441 84),Z6656,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2357 109),Z3527⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6062,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2578 49),Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4849,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,(R (R Z6298 u16 16) u80 80),Z1107,Z1107⟩,Z1943,(R u124 Z2975 124)⟩,⟨⟨Z286,(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),Z286,Z286⟩,⟨(R u93 Z1281 93),Z6476,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u108 Z2176 108),Z3320⟩,⟨⟨(R Z404 u80 80),Z5598,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2420 109),Z3594⟩,⟨⟨(R Z772 u80 80),Z6108,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1737 u33 33),(R (R Z7413 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2616 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4909 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1143,(R (R Z6334 u16 16) u80 80),Z1143,Z1143⟩,Z1974,(R u124 Z3026 124)⟩,⟨⟨Z308,Z5067,Z308,Z308⟩,⟨Z1348,Z6528,Z1348,Z1348⟩,(R u108 Z2223 108),Z3359⟩,⟨⟨Z492,Z5960,Z492,Z492⟩,⟨(R u29 Z1505 29),Z6848,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2496 49),Z3645⟩,⟨⟨Z928,Z6148,Z928,Z928⟩,⟨(R Z1789 u33 33),(R (R Z7438 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2719 113),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4764 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1023 84),Z6200,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u108 Z1846 108),(R (R Z7475 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2787⟩,⟨⟨(R u84 Z183 84),(R (R Z4955 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1190,(R Z6398 u64 64),Z1190,Z1190⟩,Z2041,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R u103 Z346 103),(R (R Z5281 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1406,Z6590,Z1406,Z1406⟩,(R u109 Z2316 109),Z3488⟩,⟨⟨Z556,Z6024,Z556,Z556⟩,⟨(R u29 Z1567 29),(R (R Z7074 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2549 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4816,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1040 84),Z6256,(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R u45 Z1879 45),(R Z2916 u61 61)⟩,⟨⟨Z265,(R (R Z4990 u12 12) u76 76),Z265,Z265⟩,⟨Z1230,Z6440,Z1230,Z1230⟩,(R u109 Z2121 109),Z3258⟩,⟨⟨Z382,(R (R Z5505 u56 56) u120 120),Z382,Z382⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6664,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u109 Z2364 109),Z3545⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z6072,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7294 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u49 Z2588 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1119,(R (R Z6308 u16 16) u80 80),Z1119,Z1119⟩,Z1960,(R Z2997 u126 126)⟩,⟨⟨Z290,(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),Z290,Z290⟩,⟨(R u93 Z1293 93),Z6486,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2180,Z3325⟩,⟨⟨(R u1 Z420 1),(R (R Z5639 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1492 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2424 109),Z3614⟩,⟨⟨Z883,Z6118,Z883,Z883⟩,⟨Z1755,(R (R Z7418 u16 16) u80 80),Z1755,Z1755⟩,(R (R Z2649 u56 56) u60 60),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4914 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1147,(R (R Z6344 u16 16) u80 80),Z1147,Z1147⟩,(R u103 Z2006 103),(R u124 Z3031 124)⟩,⟨⟨(R Z323 u39 39),(R (R Z5098 u56 56) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1356,Z6540,Z1356,Z1356⟩,Z2235,Z3385⟩,⟨⟨(R Z507 u76 76),(R (R Z5970 u16 16) u80 80),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6886 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2508 113),Z3656⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6158,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u103 Z1809 103),(R (R Z7445 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u62 Z2742 62),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4772,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1027 84),Z6216,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1851,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1851,Z1851⟩,(R (R Z2811 u39 39) u56 56)⟩,⟨⟨(R u1 Z195 1),(R (R Z4965 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1197,Z6410,Z1197,Z1197⟩,(R (R Z2055 u39 39) u56 56),(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z356,Z5418,Z356,Z356⟩,⟨Z1410,(R Z6598 u64 64),Z1410,Z1410⟩,(R u109 Z2320 109),Z3495⟩,⟨⟨(R Z560 u76 76),Z6036,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1581 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2555 113),Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),Z6270,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z1906 109),Z2942⟩,⟨⟨Z275,(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),Z275,Z275⟩,⟨(R u84 Z1239 84),Z6454,(R u84 Z1239 84),(R u84 Z1239 84)⟩,Z2156,(R u124 Z3296 124)⟩,⟨⟨Z391,Z5526,Z391,Z391⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6676,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u45 Z2386 45),Z3555⟩,⟨⟨(R Z720 u80 80),Z6086,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z7305 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2602 113),Z3821⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4872 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1132,(R (R Z6316 u16 16) u80 80),Z1132,Z1132⟩,Z1964,Z3016⟩,⟨⟨Z294,(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),Z294,Z294⟩,⟨Z1311,Z6498,Z1311,Z1311⟩,Z2205,Z3331⟩,⟨⟨(R u65 Z447 65),(R (R Z5704 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3620⟩,⟨⟨(R Z908 u17 17),Z6128,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1760 u97 97),(R (R Z7423 u16 16) u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z3861⟩⟩,⟨⟨⟨Z139,(R (R Z4923 u12 12) u76 76),Z139,Z139⟩,⟨Z1152,Z6354,Z1152,Z1152⟩,(R u103 Z2015 103),Z3037⟩,⟨⟨Z331,(R (R Z5153 u56 56) u120 120),Z331,Z331⟩,⟨Z1360,Z6554,Z1360,Z1360⟩,(R u124 (R u108 Z2271 108) 124),Z3422⟩,⟨⟨Z512,Z5988,Z512,Z512⟩,⟨(R u93 Z1529 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3677⟩,⟨⟨(R u84 Z970 84),(R Z6165 u64 64),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1821,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1821,Z1821⟩,(R u62 Z2752 62),(R (R Z4736 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4780 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1031 84),Z6228,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u108 Z1855 108),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u65 Z232 65),(R (R Z4972 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1203,Z6418,Z1203,Z1203⟩,(R u103 Z2063 103),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z363,Z5436,Z363,Z363⟩,⟨(R (R Z1436 u12 12) u60 60),Z6614,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,(R u109 Z2324 109),Z3501⟩,⟨⟨Z618,Z6050,Z618,Z618⟩,⟨(R u93 Z1591 93),(R (R Z7191 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2574,Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4834 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1091 u81 81),Z6284,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1925,Z2956⟩,⟨⟨Z282,(R (R Z5006 u12 12) u76 76),Z282,Z282⟩,⟨Z1254,Z6462,Z1254,Z1254⟩,Z2170,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R Z400 u80 80),(R (R Z5555 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1484 93),Z6696,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3585⟩,⟨⟨(R Z746 u16 16),Z6094,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,(R (R Z7402 u16 16) u80 80),Z1712,Z1712⟩,(R u113 Z2612 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4900 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1137,(R (R Z6328 u16 16) u80 80),Z1137,Z1137⟩,Z1970,(R Z3021 u60 60)⟩,⟨⟨Z298,Z5060,Z298,Z298⟩,⟨Z1323,Z6512,Z1323,Z1323⟩,(R u108 Z2218 108),Z3352⟩,⟨⟨Z476,(R (R Z5798 u56 56) u120 120),Z476,Z476⟩,⟨(R u29 Z1501 29),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2485 u80 80),Z3639⟩,⟨⟨(R u84 Z923 84),Z6136,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1765,(R (R Z7432 u16 16) u80 80),Z1765,Z1765⟩,(R u124 (R u84 Z2669 84) 124),Z3874⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4928 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1160,Z6366,Z1160,Z1160⟩,(R u103 Z2022 103),Z3051⟩,⟨⟨(R u103 Z335 103),(R (R Z5231 u56 56) u120 120),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1369,Z6564,Z1369,Z1369⟩,(R u124 (R u108 Z2282 108) 124),Z3451⟩,⟨⟨Z531,Z5996,Z531,Z531⟩,⟨Z1553,Z6951,Z1553,Z1553⟩,(R u49 Z2525 49),Z3719⟩,⟨⟨(R Z988 u81 81),Z6178,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1828,(R (R Z7457 u16 16) u80 80),Z1828,Z1828⟩,Z2770,(R (R Z4740 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4751,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1020 84),Z6192,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1840 u44 44),(R (R Z7465 u16 16) u80 80),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z174,(R (R Z4952 u12 12) u76 76),Z174,Z174⟩,⟨Z1172,Z6390,Z1172,Z1172⟩,(R u103 Z2028 103),(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z343,(R (R Z5264 u56 56) u120 120),Z343,Z343⟩,⟨Z1383,Z6584,Z1383,Z1383⟩,(R u109 Z2313 109),Z3462⟩,⟨⟨Z551,Z6014,Z551,Z551⟩,⟨(R u29 Z1564 29),(R (R Z7070 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2530 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4809 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1037 84),Z6248,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1860,(R Z7758 u64 64),Z1860,Z1860⟩,Z2893⟩,⟨⟨Z261,(R (R Z4981 u12 12) u76 76),Z261,Z261⟩,⟨(R (R Z1226 u20 20) u56 56),Z6434,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,(R u109 Z2110 109),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z377 u16 16),(R (R Z5469 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u124 Z1443 124),Z6658,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2359 109),Z3531⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6066,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R (R Z7199 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2579 49),Z3808⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4850,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R (R Z6300 u16 16) u80 80),Z1108,Z1108⟩,(R Z1948 u46 46),(R u124 Z2976 124)⟩,⟨⟨Z287,(R (R Z5020 u12 12) u76 76),Z287,Z287⟩,⟨(R u93 Z1286 93),Z6478,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u108 Z2177 108),Z3321⟩,⟨⟨(R Z405 u80 80),(R (R Z5604 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2421 109),Z3595⟩,⟨⟨(R Z773 u80 80),(R (R Z6110 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1749,(R (R Z7414 u16 16) u80 80),Z1749,Z1749⟩,(R u113 Z2617 113),Z3849⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4910 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1144,(R (R Z6340 u16 16) u80 80),Z1144,Z1144⟩,Z1975,(R u124 Z3028 124)⟩,⟨⟨Z317,(R (R Z5069 u56 56) u120 120),Z317,Z317⟩,⟨Z1353,Z6534,Z1353,Z1353⟩,(R u108 Z2224 108),Z3373⟩,⟨⟨Z502,Z5962,Z502,Z502⟩,⟨(R u29 Z1506 29),(R Z6855 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3647⟩,⟨⟨(R Z934 u81 81),Z6152,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7442 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u113 Z2720 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4767,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1024 84),Z6202,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1847,(R (R Z7477 u16 16) u80 80),Z1847,Z1847⟩,Z2802⟩,⟨⟨(R u84 Z186 84),(R (R Z4957 u12 12) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1193,Z6402,Z1193,Z1193⟩,Z2045,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z347,(R (R Z5294 u56 56) u120 120),Z347,Z347⟩,⟨Z1407,Z6592,Z1407,Z1407⟩,(R u109 Z2317 109),Z3489⟩,⟨⟨Z557,(R Z6028 u64 64),Z557,Z557⟩,⟨(R u29 Z1568 29),(R (R Z7076 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2551 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4817,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1041 84),Z6258,(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R (R Z1894 u33 33) u39 39),(R u113 Z2921 113)⟩,⟨⟨Z267,(R (R Z4991 u12 12) u76 76),Z267,Z267⟩,⟨(R u84 Z1232 84),Z6444,(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u109 Z2122 109),Z3260⟩,⟨⟨Z383,Z5512,Z383,Z383⟩,⟨(R u84 Z1450 84),Z6666,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R Z2381 u126 126),Z3546⟩,⟨⟨Z715,Z6078,Z715,Z715⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z7295 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u49 Z2589 49),Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1122,(R (R Z6310 u16 16) u80 80),Z1122,Z1122⟩,Z1961,Z2999⟩,⟨⟨Z291,(R (R Z5028 u12 12) u76 76),Z291,Z291⟩,⟨(R Z1304 u81 81),Z6488,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2182,Z3326⟩,⟨⟨(R u65 Z434 65),(R (R Z5649 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1493 93),(R (R Z6781 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2435,Z3615⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6120,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1756,(R (R Z7420 u16 16) u80 80),Z1756,Z1756⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3855⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1148,Z1148⟩,(R u103 Z2009 103),(R u124 Z3032 124)⟩,⟨⟨Z328,(R (R Z5111 u56 56) u120 120),Z328,Z328⟩,⟨Z1357,Z6546,Z1357,Z1357⟩,Z2241,Z3395⟩,⟨⟨(R Z508 u76 76),(R (R Z5972 u16 16) u80 80),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6902 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2511 113),Z3665⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6160,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1815 u97 97),(R (R Z7447 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u62 Z2743 62),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1028 84),Z6218,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u108 Z1852 108),(R (R Z7484 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R (R Z2812 u39 39) u56 56)⟩,⟨⟨(R u1 Z207 1),(R (R Z4966 u12 12) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1198,Z6412,Z1198,Z1198⟩,(R u103 Z2057 103),(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z357,Z5422,Z357,Z357⟩,⟨Z1411,(R Z6600 u64 64),Z1411,Z1411⟩,(R u109 Z2321 109),Z3496⟩,⟨⟨(R Z561 u76 76),Z6038,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1582 93),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2556 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z6272,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 (R u103 Z1911 103) 109),Z2946⟩,⟨⟨Z276,(R (R Z5001 u12 12) u76 76),Z276,Z276⟩,⟨Z1241,Z6456,Z1241,Z1241⟩,(R (R Z2159 u44 44) u46 46),(R u124 Z3297 124)⟩,⟨⟨Z392,Z5531,Z392,Z392⟩,⟨(R u29 Z1468 29),Z6680,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2394 45),Z3575⟩,⟨⟨(R Z721 u80 80),Z6088,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1656 u80 80),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2603 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4885 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,(R (R Z6318 u16 16) u80 80),Z1133,Z1133⟩,Z1965,Z3017⟩,⟨⟨Z295,(R (R Z5046 u12 12) u76 76),Z295,Z295⟩,⟨Z1317,Z6500,Z1317,Z1317⟩,Z2209,Z3337⟩,⟨⟨Z455,(R (R Z5734 u56 56) u120 120),Z455,Z455⟩,⟨(R u93 Z1497 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3632⟩,⟨⟨(R u84 Z920 84),Z6130,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1761 u97 97),(R (R Z7424 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z3866⟩⟩,⟨⟨⟨Z141,(R (R Z4924 u12 12) u76 76),Z141,Z141⟩,⟨Z1154,Z6358,Z1154,Z1154⟩,(R u103 Z2016 103),Z3038⟩,⟨⟨Z332,(R (R Z5174 u56 56) u120 120),Z332,Z332⟩,⟨Z1363,Z6556,Z1363,Z1363⟩,(R u124 (R u108 Z2274 108) 124),Z3424⟩,⟨⟨Z524,Z5990,Z524,Z524⟩,⟨(R u93 Z1531 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2522,Z3691⟩,⟨⟨(R u84 Z972 84),Z6172,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1822,(R (R Z7453 u16 16) u80 80),Z1822,Z1822⟩,Z2753,(R (R Z4737 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4799,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1032 84),(R (R Z6236 u16 16) u80 80),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1856,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1856,Z1856⟩,(R u103 Z2830 103)⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1204,Z6420,Z1204,Z1204⟩,(R u103 Z2065 103),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z365,(R (R Z5439 u56 56) u120 120),Z365,Z365⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z6616,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,(R u109 Z2325 109),Z3503⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6052,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1592 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2575,Z3795⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z6288,Z1095,Z1095⟩,Z1936,(R u62 Z2964 62)⟩,⟨⟨Z283,(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),Z283,Z283⟩,⟨(R u29 Z1255 29),Z6464,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2171,Z3317⟩,⟨⟨(R Z401 u80 80),(R (R Z5583 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1485 93),Z6704,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2411 109),Z3587⟩,⟨⟨(R Z747 u16 16),Z6096,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1723,(R (R Z7403 u16 16) u80 80),Z1723,Z1723⟩,(R u113 Z2613 113),Z3841⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4904 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1139,(R (R Z6329 u16 16) u80 80),Z1139,Z1139⟩,Z1971,(R Z3022 u60 60)⟩,⟨⟨Z299,Z5061,Z299,Z299⟩,⟨Z1327,Z6516,Z1327,Z1327⟩,(R u108 Z2219 108),Z3353⟩,⟨⟨Z478,Z5954,Z478,Z478⟩,⟨(R u29 Z1502 29),Z6809,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2490 49),Z3641⟩,⟨⟨(R u84 Z924 84),Z6138,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u49 Z2682 49),Z3875⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4930 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1164,Z6368,Z1164,Z1164⟩,(R u103 Z2024 103),(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R u103 Z336 103),Z5237,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1370,Z6570,Z1370,Z1370⟩,(R u124 (R u108 Z2285 108) 124),Z3452⟩,⟨⟨(R Z535 u12 12),Z5998,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1554 29),(R (R Z7038 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2526 49),Z3735⟩,⟨⟨(R u84 Z1016 84),Z6180,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1830,(R (R Z7459 u16 16) u80 80),Z1830,Z1830⟩,Z2779,(R (R Z4742 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1021 84),Z6194,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1844 u44 44),(R (R Z7466 u16 16) u80 80),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R Z2785 u126 126)⟩,⟨⟨(R u84 Z179 84),(R (R Z4953 u12 12) u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1180,Z6392,Z1180,Z1180⟩,(R u103 Z2029 103),(R u124 Z3089 124)⟩,⟨⟨(R u103 Z344 103),Z5270,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1394,Z6586,Z1394,Z1394⟩,(R u109 Z2314 109),Z3464⟩,⟨⟨Z554,Z6016,Z554,Z554⟩,⟨(R u29 Z1565 29),(R (R Z7072 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2531 49),Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4814,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1038 84),Z6252,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u108 Z1862 108),Z7770,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u49 Z2895 49)⟩,⟨⟨Z262,(R (R Z4982 u12 12) u76 76),Z262,Z262⟩,⟨(R u84 Z1228 84),Z6436,(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u109 Z2115 109),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z379 u16 16),Z5474,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u84 Z1444 84),Z6660,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2360 109),Z3536⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6068,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1628 u64 64),(R (R Z7200 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u49 Z2586 49),Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4852,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,(R (R Z6302 u16 16) u80 80),Z1111,Z1111⟩,Z1951,(R u124 Z2987 124)⟩,⟨⟨Z288,(R (R Z5022 u12 12) u76 76),Z288,Z288⟩,⟨(R u93 Z1287 93),Z6482,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u108 Z2178 108),Z3323⟩,⟨⟨(R u1 Z408 1),(R (R Z5621 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),Z6766,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3596⟩,⟨⟨(R Z774 u80 80),(R (R Z6112 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1750,(R (R Z7415 u16 16) u80 80),Z1750,Z1750⟩,Z2626,Z3850⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4911 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1145,(R (R Z6341 u16 16) u80 80),Z1145,Z1145⟩,Z1976,(R u124 Z3029 124)⟩,⟨⟨Z321,Z5089,Z321,Z321⟩,⟨Z1354,Z6536,Z1354,Z1354⟩,(R u108 Z2225 108),Z3375⟩,⟨⟨Z503,Z5964,Z503,Z503⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6857,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2506 113),Z3649⟩,⟨⟨Z936,Z6154,Z936,Z936⟩,⟨(R u103 Z1796 103),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2731,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4770,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z1025 84),Z6204,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1848,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1848,Z1848⟩,(R Z2809 u56 56)⟩,⟨⟨(R Z189 u76 76),(R (R Z4959 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1195,Z6404,Z1195,Z1195⟩,Z2048,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z353,Z5297,Z353,Z353⟩,⟨Z1408,Z6594,Z1408,Z1408⟩,(R u109 Z2318 109),Z3491⟩,⟨⟨Z558,Z6030,Z558,Z558⟩,⟨(R u29 Z1569 29),(R (R Z7077 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2552 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4822 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,Z6260,Z1042,Z1042⟩,(R u109 (R u103 Z1899 103) 109),(R u113 Z2933 113)⟩,⟨⟨Z268,(R (R Z4993 u12 12) u76 76),Z268,Z268⟩,⟨Z1235,(R Z6448 u64 64),Z1235,Z1235⟩,(R Z2133 u97 97),Z3261⟩,⟨⟨Z385,Z5520,Z385,Z385⟩,⟨(R u124 Z1452 124),Z6668,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u45 Z2383 45),Z3547⟩,⟨⟨(R Z718 u80 80),Z6080,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z7298 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u49 Z2590 49),Z3818⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4862,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1124,(R (R Z6312 u16 16) u80 80),Z1124,Z1124⟩,Z1962,Z3011⟩,⟨⟨Z292,(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),Z292,Z292⟩,⟨Z1307,Z6494,Z1307,Z1307⟩,Z2187,Z3327⟩,⟨⟨(R u65 Z441 65),(R (R Z5668 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1494 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3618⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6122,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1757,(R (R Z7421 u16 16) u80 80),Z1757,Z1757⟩,(R (R Z2651 u20 20) u56 56),Z3856⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4920 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1149,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1149,Z1149⟩,(R u103 Z2010 103),(R u124 Z3034 124)⟩,⟨⟨Z329,(R (R Z5123 u56 56) u120 120),Z329,Z329⟩,⟨Z1358,Z6548,Z1358,Z1358⟩,(R u108 Z2269 108),Z3399⟩,⟨⟨(R Z509 u76 76),Z5974,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1527 93),(R (R Z6917 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2512 113),Z3668⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6162,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1818,(R (R Z7448 u16 16) u80 80),Z1818,Z1818⟩,Z2744,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4774,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1029 84),Z6222,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u108 Z1853 108),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u103 Z2827 103)⟩,⟨⟨(R u65 Z221 65),(R (R Z4967 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1199,Z6414,Z1199,Z1199⟩,(R u103 Z2058 103),(R u124 Z3100 124)⟩,⟨⟨Z359,(R (R Z5427 u56 56) u120 120),Z359,Z359⟩,⟨Z1413,Z6606,Z1413,Z1413⟩,(R u109 Z2322 109),Z3498⟩,⟨⟨(R Z562 u76 76),(R (R Z6042 u16 16) u80 80),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1583 93),(R (R Z7173 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2557 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z6278,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 (R u103 Z1912 103) 109),(R u62 Z2952 62)⟩,⟨⟨Z277,(R (R Z5003 u12 12) u76 76),Z277,Z277⟩,⟨(R u84 Z1244 84),Z6458,(R u84 Z1244 84),(R u84 Z1244 84)⟩,(R u108 Z2164 108),Z3300⟩,⟨⟨Z395,(R (R Z5538 u56 56) u120 120),Z395,Z395⟩,⟨(R u29 Z1474 29),Z6692,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2395 45),Z3581⟩,⟨⟨Z722,Z6090,Z722,Z722⟩,⟨(R Z1657 u80 80),Z7323,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2604 113),Z3824⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4888,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,(R (R Z6320 u16 16) u80 80),Z1134,Z1134⟩,Z1966,Z3018⟩,⟨⟨Z296,(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),Z296,Z296⟩,⟨Z1321,Z6502,Z1321,Z1321⟩,(R Z2210 u44 44),Z3339⟩,⟨⟨Z459,(R (R Z5757 u56 56) u120 120),Z459,Z459⟩,⟨(R u93 Z1498 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u108 Z2466 108),Z3633⟩,⟨⟨(R u84 Z921 84),Z6132,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1762 u97 97),(R (R Z7425 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u124 (R u84 Z2663 84) 124),Z3868⟩⟩,⟨⟨⟨Z148,(R (R Z4925 u12 12) u76 76),Z148,Z148⟩,⟨Z1155,Z6360,Z1155,Z1155⟩,(R u103 Z2019 103),Z3043⟩,⟨⟨(R u103 Z333 103),(R (R Z5189 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1364,Z6558,Z1364,Z1364⟩,(R u124 (R u108 Z2276 108) 124),Z3427⟩,⟨⟨Z525,Z5992,Z525,Z525⟩,⟨(R u93 Z1532 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2523 49),Z3696⟩,⟨⟨Z979,(R (R Z6174 u16 16) u80 80),Z979,Z979⟩,⟨Z1824,(R (R Z7455 u16 16) u80 80),Z1824,Z1824⟩,(R u62 Z2754 62),(R (R Z4738 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4800,Z35,Z35⟩,⟨(R u84 Z1034 84),Z6238,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1857,Z7733,Z1857,Z1857⟩,(R u103 Z2832 103)⟩,⟨⟨Z244,(R (R Z4978 u12 12) u76 76),Z244,Z244⟩,⟨Z1209,Z6426,Z1209,Z1209⟩,(R Z2082 u120 120),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z366,Z5448,Z366,Z366⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z6620,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,(R u109 Z2326 109),Z3505⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6054,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),(R (R Z7193 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2576 49),Z3797⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4839,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1099,(R (R Z6294 u16 16) u80 80),Z1099,Z1099⟩,Z1937,(R u62 Z2965 62)⟩,⟨⟨Z284,(R (R Z5011 u12 12) u76 76),Z284,Z284⟩,⟨(R u29 Z1261 29),Z6470,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u108 Z2173 108),Z3318⟩,⟨⟨Z402,Z5592,Z402,Z402⟩,⟨(R u93 Z1486 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2412 109),Z3589⟩,⟨⟨(R Z748 u16 16),Z6102,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1735 u33 33),(R (R Z7409 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2614 113),Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4906 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R (R Z6330 u16 16) u80 80),Z1140,Z1140⟩,Z1972,(R Z3023 u60 60)⟩,⟨⟨Z300,Z5063,Z300,Z300⟩,⟨Z1345,Z6520,Z1345,Z1345⟩,(R u108 Z2220 108),Z3355⟩,⟨⟨(R Z483 u12 12),Z5956,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1503 29),Z6840,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2491 49),Z3642⟩,⟨⟨(R u84 Z925 84),Z6140,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7435 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R Z2705 u61 61),Z3877⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4931 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1165,Z6378,Z1165,Z1165⟩,(R u103 Z2025 103),(R u124 Z3082 124)⟩,⟨⟨Z340,(R (R Z5243 u56 56) u120 120),Z340,Z340⟩,⟨Z1375,Z6572,Z1375,Z1375⟩,(R u108 (R Z2290 u76 76) 108),Z3456⟩,⟨⟨(R Z536 u12 12),Z6000,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1555 29),(R (R Z7053 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2527 49),Z3737⟩,⟨⟨(R u84 Z1017 84),Z6182,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1831,Z1831⟩,(R (R Z2781 u120 120) u126 126),(R (R Z4744 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1022 84),Z6198,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1845,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1845,Z1845⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z180,(R (R Z4954 u12 12) u76 76),Z180,Z180⟩,⟨Z1181,Z6394,Z1181,Z1181⟩,Z2030,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨(R u103 Z345 103),(R (R Z5273 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1396,Z6588,Z1396,Z1396⟩,(R u109 Z2315 109),Z3465⟩,⟨⟨Z555,Z6020,Z555,Z555⟩,⟨(R u29 Z1566 29),(R (R Z7073 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2532 49),Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4815,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1039 84),Z6254,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1867,(R Z7786 u64 64),Z1867,Z1867⟩,(R u49 Z2902 49)⟩,⟨⟨Z263,(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),Z263,Z263⟩,⟨Z1229,Z6438,Z1229,Z1229⟩,(R u109 Z2116 109),Z3246⟩,⟨⟨Z380,Z5493,Z380,Z380⟩,⟨(R u124 Z1446 124),Z6662,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 Z2362 109),Z3540⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6070,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2587 49),Z3811⟩⟩,⟨⟨⟨Z88,(R (R Z4855 u56 56) u120 120),Z88,Z88⟩,⟨Z1114,(R (R Z6304 u16 16) u80 80),Z1114,Z1114⟩,Z1954,(R u124 Z2988 124)⟩,⟨⟨Z289,(R (R Z5023 u12 12) u76 76),Z289,Z289⟩,⟨(R u93 Z1292 93),Z6484,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2179,Z3324⟩,⟨⟨(R u1 Z414 1),Z5624,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1491 93),Z6770,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3613⟩,⟨⟨Z776,Z6114,Z776,Z776⟩,⟨Z1751,(R (R Z7417 u16 16) u80 80),Z1751,Z1751⟩,Z2628,Z3852⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4912 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,(R (R Z6342 u16 16) u80 80),Z1146,Z1146⟩,(R u103 Z2004 103),(R u124 Z3030 124)⟩,⟨⟨(R Z322 u39 39),Z5093,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1355,Z6538,Z1355,Z1355⟩,Z2230,Z3382⟩,⟨⟨Z504,Z5968,Z504,Z504⟩,⟨(R u29 Z1508 29),(R Z6873 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2507 113),Z3651⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6156,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u103 Z1808 103),(R (R Z7444 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2734,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1026 84),Z6210,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u108 Z1849 108),(R (R Z7481 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z194,(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),Z194,Z194⟩,⟨Z1196,Z6408,Z1196,Z1196⟩,(R (R Z2053 u39 39) u56 56),(R u124 Z3096 124)⟩,⟨⟨Z354,(R (R Z5309 u56 56) u120 120),Z354,Z354⟩,⟨Z1409,Z6596,Z1409,Z1409⟩,(R u109 Z2319 109),Z3493⟩,⟨⟨(R Z559 u76 76),Z6034,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1580 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2554 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z6262,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z1905 109),(R u113 Z2934 113)⟩,⟨⟨Z270,(R (R Z4996 u12 12) u76 76),Z270,Z270⟩,⟨(R u84 Z1238 84),Z6452,(R u84 Z1238 84),(R u84 Z1238 84)⟩,Z2136,Z3263⟩,⟨⟨Z386,Z5522,Z386,Z386⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z6672 u64 64),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u45 Z2385 45),Z3550⟩,⟨⟨(R Z719 u80 80),Z6082,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1653 u80 80),(R (R Z7299 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u49 Z2591 49),Z3820⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4864 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1128,(R (R Z6314 u16 16) u80 80),Z1128,Z1128⟩,Z1963,Z3012⟩,⟨⟨Z293,(R (R Z5041 u12 12) u76 76),Z293,Z293⟩,⟨Z1310,Z6496,Z1310,Z1310⟩,Z2189,Z3328⟩,⟨⟨(R u65 Z446 65),(R (R Z5694 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3619⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6124,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1759 u97 97),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R (R Z2652 u20 20) u60 60),Z3857⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4922 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1151,Z6350,Z1151,Z1151⟩,(R u103 Z2013 103),(R u124 Z3035 124)⟩,⟨⟨(R u103 Z330 103),Z5127,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1359,Z6552,Z1359,Z1359⟩,(R u108 Z2270 108),Z3417⟩,⟨⟨(R Z511 u76 76),Z5980,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1528 93),(R (R Z6934 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2515 113),Z3675⟩,⟨⟨(R u84 Z967 84),Z6164,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1819,(R (R Z7451 u16 16) u80 80),Z1819,Z1819⟩,(R u62 Z2751 62),(R (R Z4733 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4777,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1030 84),Z6224,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1854,(R (R Z7486 u16 16) u80 80),Z1854,Z1854⟩,Z2828⟩,⟨⟨(R u65 Z227 65),(R (R Z4968 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1201,Z6416,Z1201,Z1201⟩,(R u103 Z2060 103),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z360,Z5434,Z360,Z360⟩,⟨Z1414,Z6608,Z1414,Z1414⟩,(R u109 Z2323 109),Z3500⟩,⟨⟨(R Z563 u76 76),Z6046,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1590 93),(R (R Z7189 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2558 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4831,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),Z6280,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1924,(R u62 Z2953 62)⟩,⟨⟨Z281,(R (R Z5005 u12 12) u76 76),Z281,Z281⟩,⟨(R Z1251 u120 120),Z6460,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u108 Z2166 108),(R u124 Z3309 124)⟩,⟨⟨Z398,(R (R Z5547 u56 56) u120 120),Z398,Z398⟩,⟨(R (R u29 Z1483 29) u61 61),Z6694,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u45 Z2398 45),Z3582⟩,⟨⟨Z724,Z6092,Z724,Z724⟩,⟨(R Z1658 u80 80),(R (R Z7400 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2605 113),Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4890 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1135,(R (R Z6326 u16 16) u80 80),Z1135,Z1135⟩,Z1969,(R Z3020 u60 60)⟩,⟨⟨Z297,(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),Z297,Z297⟩,⟨Z1322,Z6504,Z1322,Z1322⟩,(R u108 Z2217 108),Z3351⟩,⟨⟨Z465,(R (R Z5785 u56 56) u120 120),Z465,Z465⟩,⟨(R u93 Z1499 93),(R (R Z6791 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u108 Z2478 108),Z3635⟩,⟨⟨(R u84 Z922 84),Z6134,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1763 u97 97),(R (R Z7426 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u124 Z2668 124),Z3873⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4926 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1158,Z6362,Z1158,Z1158⟩,(R u103 Z2021 103),Z3044⟩,⟨⟨Z334,(R (R Z5218 u56 56) u120 120),Z334,Z334⟩,⟨Z1368,Z6560,Z1368,Z1368⟩,(R u124 (R u108 Z2280 108) 124),Z3430⟩,⟨⟨Z530,Z5994,Z530,Z530⟩,⟨(R u93 Z1534 93),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2524 49),Z3715⟩,⟨⟨Z980,(R (R Z6176 u16 16) u80 80),Z980,Z980⟩,⟨Z1825,(R (R Z7456 u16 16) u80 80),Z1825,Z1825⟩,(R Z2757 u56 56),(R (R Z4739 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4803,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1035 84),Z6244,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u108 Z1858 108),(R Z7740 u64 64),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u103 Z2833 103)⟩,⟨⟨Z247,(R (R Z4979 u12 12) u76 76),Z247,Z247⟩,⟨Z1215,Z6428,Z1215,Z1215⟩,(R u45 Z2084 45),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z369,(R (R Z5460 u56 56) u120 120),Z369,Z369⟩,⟨Z1440,Z6624,Z1440,Z1440⟩,(R u109 Z2328 109),Z3506⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6058,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),(R (R Z7194 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2577 49),Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4842,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z6296 u16 16) u80 80),Z1105,Z1105⟩,Z1940,(R Z2970 u60 60)⟩,⟨⟨Z285,(R (R Z5014 u12 12) u76 76),Z285,Z285⟩,⟨(R Z1278 u17 17),Z6472,(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u108 Z2175 108),Z3319⟩,⟨⟨(R Z403 u80 80),(R (R Z5594 u56 56) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3591⟩,⟨⟨(R Z771 u80 80),Z6106,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1736 u33 33),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2615 113),Z3843⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4907 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1142,(R (R Z6332 u16 16) u80 80),Z1142,Z1142⟩,Z1973,(R Z3024 u60 60)⟩,⟨⟨Z302,Z5066,Z302,Z302⟩,⟨Z1347,Z6524,Z1347,Z1347⟩,(R u108 Z2222 108),Z3357⟩,⟨⟨Z491,Z5958,Z491,Z491⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6847 u64 64),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2495 49),Z3644⟩,⟨⟨Z927,Z6146,Z927,Z927⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7436 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2708 113),Z3878⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1167,Z6382,Z1167,Z1167⟩,(R u103 Z2026 103),(R u124 Z3083 124)⟩,⟨⟨(R u103 Z341 103),Z5248,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1376,Z6578,Z1376,Z1376⟩,(R u45 Z2303 45),Z3458⟩,⟨⟨(R Z537 u12 12),Z6008,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1556 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2528 49),Z3756⟩,⟨⟨(R u84 Z1018 84),Z6184,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1834,(R (R Z7462 u16 16) u80 80),Z1834,Z1834⟩,(R (R Z2782 u120 120) u126 126),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23204 ok23204)
