import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s32855 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473729) (lf 936823497874341896) (lf 286725)) (node (lf 1351843) (lf 1080987068958376032) (lf 1071957873766367280) (lf 1351843)) (node (lf 12027736550504451858498) (lf 1135002771931004974) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 1044920335634071572) (lf 6912794663) (lf 6912794663))) (node (node (lf 900799099506311300) (lf 3211639) (lf 7674584203072756809742) (lf 900799099506311300)) (node (lf 846771849111306380) (lf 9371846788543219826704) (lf 9003056050843736145988) (lf 846771849111306380)) (node (lf 130306155323589) (lf 9298059833138968330294) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735787) (lf 101165472088112) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 26939175854093) (lf 954848888547205148) (lf 9076689878363098628116) (lf 26939175854093)) (node (lf 9002857885867424759972) (lf 8265060165114212745244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672278) (lf 9371900864724097204300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549845) (lf 1062963871671484496) (lf 16980549845) (lf 16980549845))) (node (node (lf 118209782210711) (lf 1144009971319988270) (lf 747687706687225892) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 9298167906335885885470) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523620447) (lf 85221279006728) (lf 8523620447) (lf 8523620447)) (node (lf 115457138711704186097745982) (lf 675614714117668872) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1335443) (lf 3391821) (lf 6051198665889813790732) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 7822122127965194256400) (lf 1062963868517138480) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 139649654702126) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145191) (lf 1130511268676403222) (lf 16175145191) (lf 16175145191))) (node (node (lf 42334217707533) (lf 3359103) (lf 8560181040999756775438) (lf 42334217707533)) (node (lf 131403384938639) (lf 711654507326717980) (lf 9076843028238220197958) (lf 131403384938639)) (node (lf 62128917192781) (lf 13690830912) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 135250333057072) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5436219409) (lf 918841536971112478) (lf 6789140491931134230550) (lf 5436219409)) (node (lf 101717107957927) (lf 774706001621647390) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761481) (lf 138553498501216) (lf 1761481) (lf 1761481)) (node (lf 17114783959) (lf 127553751744616) (lf 17114783959) (lf 17114783959))) (node (node (lf 466953) (lf 548928) (lf 828752499980042276) (lf 466953)) (node (lf 16980091053) (lf 8264961094718503436332) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 1130512367516958732) (lf 876645) (lf 876645)) (node (lf 70926084087873) (lf 9002749773083725561864) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 8707610877302113878028) (lf 13221666949)) (node (lf 7046897703) (lf 94567664025616) (lf 9076680890955053170744) (lf 7046897703)) (node (lf 128107132035269) (lf 1135006070465888308) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478797) (lf 137999715532836) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552868493) (lf 878296495001272336) (lf 738671705970737172) (lf 112711552868493)) (node (lf 3288702993) (lf 783712101364776988) (lf 8781713156148537688168) (lf 3288702993)) (node (lf 132505178546321) (lf 1135024762163740736) (lf 132505178546321) (lf 132505178546321)) (node (lf 70926083956785) (lf 1130537659237564472) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14161207443) (lf 810742501865848876) (lf 8560117995003019984918) (lf 14161207443)) (node (lf 3825655861) (lf 8264952079822667284510) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 138002668584987) (lf 2056413) (lf 2056413)) (node (lf 2023609) (lf 6124949611188743929864) (lf 2023609) (lf 2023609))) (node (node (lf 8117414155484147122316) (lf 1080973869248479267) (lf 8781695104366632828964) (lf 8117414155484147122316)) (node (lf 17114325151) (lf 7822338316140471222316) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 738675560569667598) (lf 1990891) (lf 1990891)) (node (lf 3244303) (lf 1044909887320358920) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 8707754992490189996044) (lf 13355786375)) (node (lf 11745452171) (lf 9297969740255699828752) (lf 1071957874974769208) (lf 11745452171)) (node (lf 59928820162629) (lf 9371900851529957670964) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 882796796832153638) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961448981879765196810) (lf 1134996725959720976) (lf 1071938082557001748) (lf 9961448981879765196810)) (node (lf 64325255864357) (lf 918820090991345692) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879364) (lf 139651399532616) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662515) (lf 1130537660042870852) (lf 16443662515) (lf 16443662515))) (node (node (lf 954848892909928580) (lf 1080971124496269356) (lf 9076734915458884042774) (lf 954848892909928580)) (node (lf 94905178124558540946620442) (lf 7896107270340352737310) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 882790748243132424) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658419772) (lf 7674485120582419595272) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6509813777) (lf 14362632278) (lf 8560181054193896308774) (lf 6509813777)) (node (lf 1613893) (lf 9298167914032467279916) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1071941932995690510) (lf 15638241445) (lf 15638241445)) (node (lf 3375413) (lf 8707745983091911983112) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 9076842994153359736840) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1144046257687216240) (lf 936856480001851440) (lf 1351717)) (node (lf 1035945575462789314) (lf 7822320302841473335342) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 1071941933398343700) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 3309943) (lf 9076536752677232869390) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 116557896908816) (lf 9076861041537218084932) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 8265060179407863906358) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735727) (lf 108862053597232) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288473615) (lf 1135014318951071772) (lf 8781587009179482718228) (lf 3288473615)) (node (lf 9002857885867424645268) (lf 139648446742556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038151) (lf 9371954907919625748556) (lf 14967038151) (lf 14967038151)) (node (lf 16443416757) (lf 1098992668690514000) (lf 16443416757) (lf 16443416757))) (node (node (lf 963870385950048390) (lf 918833290969448500) (lf 936838887815643172) (lf 963870385950048390)) (node (lf 4362575901) (lf 783720897457799212) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 698139315498287116) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443547838) (lf 7674521149379438624776) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 872488965) (lf 3178833) (lf 6051207673089068548108) (lf 872488965)) (node (lf 1035927981531652258) (lf 9371648630159615164432) (lf 1071984262045827120) (lf 1035927981531652258)) (node (lf 12101424440460528091144) (lf 8855446057362144362542) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132506789388489) (lf 1044920335768289302) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 1044913187466313742) (lf 81000834017446539126980612)) (node (lf 1071961176664260750) (lf 8264852999531353325596) (lf 1062958372301406278) (lf 1071961176664260750)) (node (lf 12396644407632368042000) (lf 14227767360) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 70926084202577) (lf 882806692436803640) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 114908697043081) (lf 954852741804097566) (lf 8560027923010472411158) (lf 114908697043081)) (node (lf 100617327796375) (lf 8855211861385427648542) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159665344712) (lf 139654889193596) (lf 123159665344712) (lf 123159665344712)) (node (lf 16577650871) (lf 1130537662727225452) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286299) (lf 117660831105088) (lf 882795695508586532) (lf 1286299)) (node (lf 4362592311) (lf 11543248940) (lf 4362592311) (lf 4362592311)) (node (lf 942187) (lf 1130531059214909452) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 6789149491433807593480) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 891789696731316236) (lf 1543577607)) (node (lf 7046832165) (lf 6715398548333900709904) (lf 8781541992974418231352) (lf 7046832165)) (node (lf 128106595131529) (lf 7822320306140008218676) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792233005) (lf 1130512369127571492) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552966797) (lf 107212047908880) (lf 7674584206371291693076) (lf 112711552966797)) (node (lf 7583834161) (lf 810733699129049116) (lf 1108013060272865384) (lf 7583834161)) (node (lf 1080978823225868432) (lf 1144037459110920256) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507192074449) (lf 891820483057057819) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3556941843) (lf 918828887084204067) (lf 8707745990788493377558) (lf 3556941843)) (node (lf 466999) (lf 100066161770526) (lf 466999) (lf 466999)) (node (lf 2056415) (lf 1130481580922486792) (lf 2056415) (lf 2056415)) (node (lf 1908921) (lf 7305541231908302716936) (lf 1908921) (lf 1908921))) (node (node (lf 999886538786652302) (lf 1144024269602144328) (lf 9076861023945032040484) (lf 999886538786652302)) (node (lf 70922862534705) (lf 9298077842039919706156) (lf 70922862534705) (lf 70922862534705)) (node (lf 8929278100447367282850) (lf 137998239137806) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 74775381016584) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3162479) (lf 9003056020057410568204) (lf 11208417415)) (node (lf 26941055131685) (lf 900799095143661584) (lf 8781541999571487998020) (lf 26941055131685)) (node (lf 59928551661581) (lf 9298239976024551850036) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 936839992360697894) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96216999387271) (lf 878288799225069596) (lf 7305739396888977145876) (lf 96216999387271)) (node (lf 93091568025198314593222676) (lf 1008892084880932892) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443416787) (lf 9371954905720602493000) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 936857584546742342) (lf 2007157) (lf 2007157))) (node (node (lf 954862087519248516) (lf 1144008871808360492) (lf 9076843001849941131286) (lf 954862087519248516)) (node (lf 1548443) (lf 9298077834343338311710) (lf 1548443) (lf 1548443)) (node (lf 15101305045) (lf 936833943771676680) (lf 15101305045) (lf 15101305045)) (node (lf 139104664527037) (lf 666607514862911496) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 794653) (lf 16107044899) (lf 9076734924254977064998) (lf 794653)) (node (lf 97926681079912863791333380) (lf 819750793988456494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 698140415546802196) (lf 16443547845) (lf 16443547845)) (node (lf 3522869) (lf 7674737322161552801800) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 1062924287440945160) (lf 1335429)) (node (lf 125906229502117) (lf 1144052856904466556) (lf 107760730013744) (lf 125906229502117)) (node (lf 1035945575395639430) (lf 112161863598126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 738675561106538518) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3219847) (lf 828740400520232974) (lf 11476787339)) (node (lf 61026184060967) (lf 138548129792016) (lf 8707800060372300988486) (lf 61026184060967)) (node (lf 8707800064226900869260) (lf 138550679928886) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080995317913796782) (lf 127553751547952) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 26939175837705) (lf 878296495940796446) (lf 9076843000750429503508) (lf 26939175837705)) (node (lf 65424767508503) (lf 9371900838335818137628) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650839) (lf 123159530176596) (lf 16577650839) (lf 16577650839)) (node (lf 69826975031351) (lf 1062977065811017832) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1543675913) (lf 100066497396790) (lf 1098968476816900132) (lf 1543675913)) (node (lf 8389107765) (lf 7527082324569524437036) (lf 8389107765) (lf 8389107765)) (node (lf 17114587295) (lf 1130494775330652172) (lf 17114587295) (lf 17114587295)) (node (lf 70927023841377) (lf 675614719486377992) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9463472261) (lf 3391829) (lf 6789140486433576091660) (lf 9463472261)) (node (lf 3288653861) (lf 711647910256951312) (lf 1108015258624950320) (lf 3288653861)) (node (lf 110514274869385) (lf 7379517383576880857140) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 1071941933532561430) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787531) (lf 3244417) (lf 6789077440436839301140) (lf 112709673787531)) (node (lf 35737416622125) (lf 6420241642551826022428) (lf 8781695128555888640080) (lf 35737416622125)) (node (lf 123709085556937) (lf 16912449600) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 936849887965347896) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114358941237388) (lf 1008895937332641822) (lf 936831191234248726) (lf 114358941237388)) (node (lf 7010591510958326464662) (lf 95668115193886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 9371954913417183887446) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 1130537662861443182) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286173) (lf 138549404860480) (lf 9076689887159191650340) (lf 1286173)) (node (lf 4228309023) (lf 1080958476085624876) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 1130534357749841932) (lf 1925349) (lf 1925349)) (node (lf 3449251) (lf 8707610875103090622472) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 3162467) (lf 7305739392490930634764) (lf 2617368583)) (node (lf 3825606665) (lf 7822203192758487072784) (lf 8781587028970692018232) (lf 3825606665)) (node (lf 15638012041) (lf 8855355988668131672116) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091627) (lf 1071946881670430756) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7527046286980976582794) (lf 10939924496) (lf 7305658332095684329492) (lf 7527046286980976582794)) (node (lf 12148170899) (lf 8264952078723155656732) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 112163608428616) (lf 16309199059) (lf 16309199059)) (node (lf 1085498367919587536) (lf 1130517868833275972) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46732801187861) (lf 11543273516) (lf 882787998927192086) (lf 46732801187861)) (node (lf 532537) (lf 10603724830) (lf 532537) (lf 532537)) (node (lf 1728667) (lf 1130485978969063432) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 9002641686692668473352) (lf 1040507) (lf 1040507))) (node (node (lf 253981) (lf 954875276826345507) (lf 1044926379994775590) (lf 253981)) (node (lf 565315) (lf 138550008840236) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1130511268139532302) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 8560117987306438590472) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3375473) (lf 1071933685718958092) (lf 1122313)) (node (lf 59926403915789) (lf 1080943082922835984) (lf 8560226106682844512324) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 963870381587300406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 1062940781927301158) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6420178585566483398790) (lf 89620667170844) (lf 7305793440084505690132) (lf 6420178585566483398790)) (node (lf 103916265447589) (lf 7527172387765978988572) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832803989) (lf 117661435084876) (lf 14832803989) (lf 14832803989)) (node (lf 13724936101522781798452) (lf 1062958374113345606) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5838725143) (lf 900827139535339566) (lf 747687701318516772) (lf 5838725143)) (node (lf 1564827) (lf 123155906297886) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 1062934733338279944) (lf 14832804045) (lf 14832804045)) (node (lf 1139548160517701820) (lf 7674512142180183867400) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 532497) (lf 16912449603) (lf 1044926381605847078) (lf 532497)) (node (lf 117111747289221) (lf 8855256906177794457646) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 137998641790996) (lf 1892455) (lf 1892455)) (node (lf 3473719) (lf 9002902895471056437256) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 6051171644292049518604) (lf 1335431)) (node (lf 1026919682161262724) (lf 6715317483540607893520) (lf 1071965570347876400) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 117659421818926) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 137998776008726) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3441021) (lf 1044913185855242254) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 9372026932528314974224) (lf 936857582734803014) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 13422362688) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 130852286480432) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398541) (lf 107212987432990) (lf 1071938083765469204) (lf 44533509398541)) (node (lf 93694038668630720082395158) (lf 9371954881531346681884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101255893) (lf 131955757547606) (lf 15101255893) (lf 15101255893)) (node (lf 17114783987) (lf 1099005862830047336) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825393673) (lf 109962102112320) (lf 7305739405685070168100) (lf 3825393673)) (node (lf 12685058221) (lf 8855247897879028072492) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 1130504670935449612) (lf 15101321425) (lf 15101321425)) (node (lf 70927023611969) (lf 7305649318299359805448) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 738667313292935180) (lf 10000375941)) (node (lf 3825606695) (lf 6420241635954756255760) (lf 7305793459875714990136) (lf 3825606695)) (node (lf 15638012103) (lf 954862082686713908) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 137998776664086) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 734173610343907344) (lf 8559964871516177481748) (lf 95117487743109)) (node (lf 7583703087) (lf 94568469331996) (lf 8781713142954398154832) (lf 7583703087)) (node (lf 123709085556881) (lf 1080980466318344256) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722499121) (lf 1062950677531951160) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 1144001175226966046) (lf 1107967979624464406) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 6715425577628246376478) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 9298240000213807661152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023669) (lf 138005219115126) (lf 2023669) (lf 2023669))) (node (node (lf 846763051944411276) (lf 918844288233209928) (lf 9002947946860493013028) (lf 846763051944411276)) (node (lf 12819292319) (lf 7896107278036934131756) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 1130538755796418572) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 828737101985349640) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 828739305840508940) (lf 4765048839)) (node (lf 3154485291) (lf 9371729694952907980816) (lf 1044936277210497080) (lf 3154485291)) (node (lf 1053954476615417994) (lf 131953475846196) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 91269867372582) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603766799) (lf 954842291477438480) (lf 891794094777827348) (lf 25840603766799)) (node (lf 16308920467) (lf 7379517370382741323804) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 117661166649416) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 1130533261996294212) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626117) (lf 963877534184423468) (lf 891795198181949462) (lf 99516339626117)) (node (lf 499755) (lf 1080950779504230430) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 85221278351368) (lf 1810525) (lf 1810525)) (node (lf 2056427) (lf 6124958618387998687240) (lf 2056427) (lf 2056427))) (node (node (lf 253969) (lf 1080976073842098252) (lf 9002839861568947552294) (lf 253969)) (node (lf 1614019) (lf 8265105209906579554348) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1044920335231418382) (lf 6778560549) (lf 6778560549)) (node (lf 3457325) (lf 828737106817253384) (lf 3457325) (lf 3457325)))) (node (node (node (lf 110510650499207) (lf 3195253) (lf 738668407435853838) (lf 110510650499207)) (node (lf 130303739125901) (lf 109960827043856) (lf 9076734940747651481668) (lf 130303739125901)) (node (lf 114912724082829) (lf 1144014369366474806) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 1098969578946330662) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908614) (lf 918841536836894748) (lf 9076680871163843870740) (lf 783713206245908614)) (node (lf 134702591025301) (lf 9298059818845317169180) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 139651667968076) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549875) (lf 1130538759688732742) (lf 16980549875) (lf 16980549875))) (node (node (lf 100615985488019) (lf 13087653934) (lf 7674593222366639472676) (lf 100615985488019)) (node (lf 2056371) (lf 8265096195010743402526) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 1098963530357309448) (lf 14832738461) (lf 14832738461)) (node (lf 69826975227999) (lf 9076464691784659927048) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 303139) (lf 1080980466318344259) (lf 891813885987192880) (lf 303139)) (node (lf 8412670170696942895236) (lf 954858784151830574) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 891797948303196180) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 8707800026287440527368) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 8707908112678497615880) (lf 90119)) (node (lf 1368227) (lf 1135030262339436640) (lf 1107986671322202160) (lf 1368227)) (node (lf 12027736542807803314182) (lf 1144009971319963694) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 1130531059751780372) (lf 16040927463) (lf 16040927463))) (node (node (lf 109960357789828) (lf 3228023) (lf 8560027918612425900046) (lf 109960357789828)) (node (lf 1062952877763674276) (lf 112159850332176) (lf 9076843027138708570180) (lf 1062952877763674276)) (node (lf 114912724033677) (lf 9371846809433940754486) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090799) (lf 138001057775664) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44531361898509) (lf 954870333855924252) (lf 891794098670321684) (lf 44531361898509)) (node (lf 9002857885867424759956) (lf 117658213859356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134471) (lf 8265105227498765598796) (lf 14430134471) (lf 14430134471)) (node (lf 16980549813) (lf 1130533262801600592) (lf 16980549813) (lf 16980549813))) (node (node (lf 819742003734659206) (lf 98966985769012) (lf 828752495148138532) (lf 819742003734659206)) (node (lf 1548349) (lf 9298239963929923944478) (lf 1548349) (lf 1548349)) (node (lf 6510338079) (lf 137997837139976) (lf 6510338079) (lf 6510338079)) (node (lf 115457101795695841518534718) (lf 6789077433839769534472) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3440973) (lf 666609713886167052) (lf 1597587)) (node (lf 100617059360903) (lf 8264843985735028801552) (lf 1071971067906097200) (lf 100617059360903)) (node (lf 44535120437257) (lf 8265096203806836424750) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 891797948437413910) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217805837) (lf 3383707) (lf 8707754993589701623822) (lf 42334217805837)) (node (lf 855780147877691534) (lf 7526983236581629083676) (lf 1044943973791891526) (lf 855780147877691534)) (node (lf 62127843418129) (lf 963882476215304256) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926084202601) (lf 138005219033136) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 79724190736521) (lf 10940039198) (lf 7231862349700968775702) (lf 79724190736521)) (node (lf 105015777091751) (lf 7527046288075924013086) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843413) (lf 139653010145376) (lf 1843413) (lf 1843413)) (node (lf 17114783927) (lf 138004279591016) (lf 17114783927) (lf 17114783927))) (node (node (lf 1261038683465875464) (lf 1597504) (lf 7305793448880598712356) (lf 1261038683465875464)) (node (lf 16980091037) (lf 9297978762848117375020) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 936833944040112140) (lf 942181) (lf 942181)) (node (lf 14167680482237615964224) (lf 9076536749378697986056) (lf 14167680482237615964224) (lf 14167680482237615964224)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 747674512547692556) (lf 13221798021)) (node (lf 7046750217) (lf 9297933711458680799248) (lf 882806690624864312) (lf 7046750217)) (node (lf 114912455598217) (lf 1144013269854847028) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930637) (lf 828752501791981604) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95118293049477) (lf 783715955024183312) (lf 6789140490831622602772) (lf 95118293049477)) (node (lf 7583703085) (lf 95667980976156) (lf 9076861061328427384936) (lf 7583703085)) (node (lf 132506252353681) (lf 1144031961552699456) (lf 132506252353681) (lf 132506252353681)) (node (lf 111225898279995991998988336) (lf 1130538758749208632) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7748434236364146507923) (lf 94568939257900) (lf 7305793441184017317910) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 819741997895434270) (lf 3825655861) (lf 3825655861)) (node (lf 1810587) (lf 698134917183275016) (lf 1810587) (lf 1810587)) (node (lf 2007273) (lf 630578717843881992) (lf 2007273) (lf 2007273))) (node (node (lf 1302559) (lf 1080973874818842696) (lf 9003056033251550101540) (lf 1302559)) (node (lf 1144019320927797406) (lf 7896125292435443646508) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1925315) (lf 747682759824424974) (lf 1925315) (lf 1925315)) (node (lf 3260687) (lf 1062924286098276360) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10134610055) (lf 3244397) (lf 9002902897670079692812) (lf 10134610055)) (node (lf 15772016811) (lf 819734301314039824) (lf 7674737355146901635140) (lf 15772016811)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 1130511269750145062) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961448981879765196806) (lf 1143993478645571600) (lf 1107966880112836628) (lf 9961448981879765196806)) (node (lf 64325255864341) (lf 10469507100) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544200348022960848916) (lf 8855392028460266979400) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880275) (lf 1130538759554515012) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087519248530) (lf 1135001675037114412) (lf 936831194455736342) (lf 954862087519248530)) (node (lf 1564861) (lf 112160789856286) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1130511267736879112) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658288700) (lf 8559928836122088685576) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6510092319) (lf 15033720928) (lf 8707755006783841157158) (lf 6510092319)) (node (lf 46734412161093) (lf 9371954890327439704108) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1130534357884059662) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 9002893888271801679880) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1044909888931430408) (lf 1106053)) (node (lf 3557138469) (lf 1144046255204073539) (lf 1044942872669356080) (lf 3557138469)) (node (lf 963880284776317062) (lf 8855337970971087274030) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 1098963531162615828) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3342711) (lf 738668412804562958) (lf 9597722763)) (node (lf 1062952877763625100) (lf 117657408552976) (lf 1062957272789778500) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 117659958689846) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 138001997414448) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5435957263) (lf 1144000075715338268) (lf 9076734914359372414996) (lf 5435957263)) (node (lf 1499191) (lf 7896161312436369653788) (lf 1499191) (lf 1499191)) (node (lf 14967038103) (lf 9298239989218691383372) (lf 14967038103) (lf 14967038103)) (node (lf 139104664330421) (lf 1130537660848177232) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386419851398) (lf 12080930868) (lf 1044925280483147812) (lf 963870386419851398)) (node (lf 8389140541) (lf 95669054717996) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 1130484879725854732) (lf 15101321375) (lf 15101321375)) (node (lf 1148555359906676926) (lf 8559964864919107715080) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 675616913140924428) (lf 4630585349)) (node (lf 1035923583015338118) (lf 6346391609265000529936) (lf 1108013059601662000) (lf 1035923583015338118)) (node (lf 12101532526851584983048) (lf 9298167915131978907694) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16175145161) (lf 1130531059885998102) (lf 16175145161) (lf 16175145161))) (node (node (lf 81000834017453136398098436) (lf 3506559) (lf 9076861011850404134926) (lf 81000834017453136398098436)) (node (lf 1071961176664227982) (lf 8855148809891132719132) (lf 1071965571556163654) (lf 1071961176664227982)) (node (lf 12396716465226405969936) (lf 14362001472) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 70926084202545) (lf 1130511270958104632) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 79724123619464) (lf 954849988058832926) (lf 747680004737122326) (lf 79724123619464)) (node (lf 135801968418967) (lf 9297933719155262193694) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 9371909876321398472788) (lf 778333) (lf 778333)) (node (lf 140204310421719) (lf 1108015261108060268) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302683) (lf 123156241842240) (lf 7674737337554715590692) (lf 1302683)) (node (lf 4362592303) (lf 954857684640202796) (lf 4362592303) (lf 4362592303)) (node (lf 942115) (lf 1062934733606715404) (lf 942115) (lf 942115)) (node (lf 3219847) (lf 7305658325498614562824) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 936825693676109836) (lf 2617319431)) (node (lf 3825508361) (lf 783705504295010320) (lf 891813889879621688) (lf 3825508361)) (node (lf 15638077641) (lf 9371846808334429126708) (lf 15638077641) (lf 15638077641)) (node (lf 110016824881924623630630988) (lf 1044925283906158628) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 6346382602072256233604) (lf 900809545336029200) (lf 8560027921910960783380) (lf 6346382602072256233604)) (node (lf 7583703057) (lf 7379508363183486566428) (lf 9076870070726705397868) (lf 7583703057)) (node (lf 1080987069898653840) (lf 1135039055815114816) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507057856721) (lf 891820488761327684) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3557007381) (lf 918828892922937388) (lf 8781532967083465801750) (lf 3557007381)) (node (lf 4362543157) (lf 8264961087021922041886) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 698139315229851656) (lf 1826971) (lf 1826971)) (node (lf 135256306679992) (lf 7674476113383164837896) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 999903581552459926) (lf 13691543628) (lf 1062939680603734052) (lf 999903581552459926)) (node (lf 8657575993) (lf 117659287601196) (lf 8657575993) (lf 8657575993)) (node (lf 1876069) (lf 828747553117241358) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 7231952413996934955016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3244399) (lf 1044912087954685964) (lf 13355901063)) (node (lf 26941055082509) (lf 9664200720) (lf 9002902928456405270596) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 900819985864589366) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 1130517866820010022) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938927759) (lf 878296495806578716) (lf 7674674278363839266836) (lf 96217938927759)) (node (lf 101716973740197) (lf 1080949679992602652) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916693) (lf 9298239987019668127816) (lf 14295916693) (lf 14295916693)) (node (lf 68727329415253) (lf 1130517868967493702) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 1144021519279570988) (lf 1044917585512824854) (lf 1237015)) (node (lf 2056381) (lf 9371864810638310735902) (lf 2056381) (lf 2056381)) (node (lf 15101305037) (lf 1130517864806744072) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703836) (lf 6789068426640514777096) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4362313745) (lf 16107462768) (lf 8707908129171172032550) (lf 4362313745)) (node (lf 97926681115941660810297348) (lf 100067235512366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 738675560972320788) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 8560181037701221892104) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1071931486695702536) (lf 1597573)) (node (lf 810742502000967812) (lf 5829873768000938803216) (lf 936857579513495600) (lf 810742502000967812)) (node (lf 1646665) (lf 8265060175009817395246) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1130493676490096662) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3375485) (lf 882783596853985294) (lf 13624270987)) (node (lf 61026184060943) (lf 139647641436176) (lf 8781587036667273412678) (lf 61026184060943)) (node (lf 8707854109071898132620) (lf 8265096208204882935862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144046262788374702) (lf 138004279394352) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 44531361882121) (lf 810737553727979550) (lf 1044916486001197076) (lf 44531361882121)) (node (lf 30239992635415) (lf 8265105201110486532124) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 131955623329876) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798732086116386390070) (lf 1130533264412213352) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3825393685) (lf 12214362166) (lf 1107975676205858852) (lf 3825393685)) (node (lf 4094009373) (lf 7822230229749414133804) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 85221546786828) (lf 1843297) (lf 1843297)) (node (lf 70927023841345) (lf 6125057697579801018376) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 7231862344203410636812) (lf 10000343173)) (node (lf 3825524773) (lf 86871082516496) (lf 129750962896944) (lf 3825524773)) (node (lf 14027399367) (lf 7527091336166825705524) (lf 14027399367) (lf 14027399367)) (node (lf 15906726091) (lf 1130534358420930582) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 131954482479139) (lf 7231799298206673846292) (lf 95118293049483)) (node (lf 62125695688749) (lf 774704902110019612) (lf 9003056057440805912656) (lf 62125695688749)) (node (lf 132505178579145) (lf 17046683712) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722695729) (lf 1130517868027969592) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114358941237384) (lf 1080950779504255006) (lf 1044917583901753366) (lf 114358941237384)) (node (lf 9076653869361651925158) (lf 7895990176750040891422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 9298239994716249522262) (lf 778267) (lf 778267)) (node (lf 140204310192311) (lf 138004682244206) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1946329101) (lf 138551552344128) (lf 891802894763343908) (lf 1946329101)) (node (lf 8523341879) (lf 1144008871808335916) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 1098963530625744908) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 8781397851398063046664) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3195235) (lf 7674674273965792755724) (lf 4764852231)) (node (lf 7046897713) (lf 8264925050528321617936) (lf 936849886153408568) (lf 7046897713)) (node (lf 8560226109437932765320) (lf 9298077846437966217268) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873101) (lf 1107975678689460260) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7527046286980775231620) (lf 9664225296) (lf 7674593213570546450452) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 9297969746852769595420) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 7822338331533634011208) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990160) (lf 1044942876092203076) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 99516339626131) (lf 13087637548) (lf 7674737329858134196246) (lf 99516339626131)) (node (lf 12416639157) (lf 954849988058808350) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 738675560167014408) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 9076428662987640897544) (lf 2072827) (lf 2072827))) (node (node (lf 2080612369) (lf 954875282128011340) (lf 1107976775717486630) (lf 2080612369)) (node (lf 581699) (lf 139649520484396) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1130512367651176462) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 8707691939896383438856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 139273) (lf 3408241) (lf 6051198666989325418510) (lf 139273)) (node (lf 90673421238059478307651620) (lf 1134986279256588304) (lf 8707800059272789360708) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 1008906378532094006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368015970476) (lf 1130533259983028262) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 711647915559436422) (lf 107212853215260) (lf 7674728321559367811092) (lf 711647915559436422)) (node (lf 103916265447573) (lf 109961632350236) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416773) (lf 123158993305676) (lf 16443416773) (lf 16443416773)) (node (lf 13724936101522781667380) (lf 1130533262130511942) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5838921751) (lf 918829992434565166) (lf 6789149506826970382372) (lf 5838921751)) (node (lf 2056383) (lf 131951999451166) (lf 2056383) (lf 2056383)) (node (lf 16980353237) (lf 1130533257969762312) (lf 16980353237) (lf 16980353237)) (node (lf 9335178535360133824700) (lf 8559955857719852957704) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 794641) (lf 16913031292) (lf 9076861025044543668262) (lf 794641)) (node (lf 8412670172896167502018) (lf 9371765740242601426990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 828747553519894548) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 9076689871766028861448) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 6124958620587021942796) (lf 1597575)) (node (lf 8412526040113556504708) (lf 702640711002193936) (lf 1098987168514752560) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 123156980039726) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 828747553654112278) (lf 7047258185) (lf 7047258185))) (node (node (lf 24740957888523) (lf 3473789) (lf 78073915899918) (lf 24740957888523)) (node (lf 131403384971431) (lf 9372080975723843518480) (lf 8707908146763358076998) (lf 131403384971431)) (node (lf 53331750395977) (lf 954873077803057216) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 138004682096688) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3288473609) (lf 918821190502735902) (lf 1107966880784498708) (lf 3288473609)) (node (lf 93696104730989123407855638) (lf 9298239962830412316700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150857) (lf 138552827412566) (lf 14430150857) (lf 14430150857)) (node (lf 16577880279) (lf 1130537662458789992) (lf 16577880279) (lf 16577880279))) (node (node (lf 172041) (lf 109964249595968) (lf 7674674287159932289060) (lf 172041)) (node (lf 12685058205) (lf 9297969755648862617644) (lf 12685058205) (lf 12685058205)) (node (lf 15101305041) (lf 882790748511567884) (lf 15101305041) (lf 15101305041)) (node (lf 70926889525345) (lf 7674584199774221926408) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 747674507178983436) (lf 11074117765)) (node (lf 3288653833) (lf 774698305040252944) (lf 7674728341350577111096) (lf 3288653833)) (node (lf 13490512009) (lf 963869282075672628) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 747687708499165220) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 711647910458277904) (lf 8707538824106122330132) (lf 112709673787525)) (node (lf 62126769446959) (lf 8264916049926136627228) (lf 9076861048134287851600) (lf 62126769446959)) (node (lf 132505178579089) (lf 1144030862041055296) (lf 132505178579089) (lf 132505178579089)) (node (lf 70926084153425) (lf 1130533261190987832) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12013707411) (lf 1144021518340046878) (lf 7231952421693516349462) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 810734798640676894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 9372026976508780085344) (lf 1827037) (lf 1827037)) (node (lf 16577896633) (lf 5239505895649074839560) (lf 16577896633) (lf 16577896633))) (node (node (lf 990878240020267148) (lf 13423108168) (lf 9076734923155465437220) (lf 990878240020267148)) (node (lf 17114325175) (lf 9298059827641410191404) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 85221547442188) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 882780298319101960) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 7305793435686459179020) (lf 9597689991)) (node (lf 11745468587) (lf 810727102059282448) (lf 8781713129760258621496) (lf 11745468587)) (node (lf 1679437) (lf 139650057355316) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 137999849750566) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81604190059559036492267526) (lf 963859940119330832) (lf 936830091722620948) (lf 81604190059559036492267526)) (node (lf 8929043885775664726162) (lf 100066027552796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 123158724870216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913395) (lf 1071964473856475204) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670533) (lf 1008900885470511148) (lf 8560226081394077073430) (lf 117108525670533)) (node (lf 516147) (lf 1134993975837982750) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 137997836484616) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 639585917098639368) (lf 2072701) (lf 2072701))) (node (node (lf 532511) (lf 1135019267223158860) (lf 828753599491670054) (lf 532511)) (node (lf 1630403) (lf 8855401020266358947884) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1130531059349127182) (lf 15906709733) (lf 15906709733)) (node (lf 3506477) (lf 7305793433487435923464) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110510650499205) (lf 3277173) (lf 6789140487533087719438) (lf 110510650499205)) (node (lf 103915460010125) (lf 7822320286348798918672) (lf 936856483223175236) (lf 103915460010125)) (node (lf 112713566560397) (lf 109963377180726) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 1130537658029604902) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 783713206178758790) (lf 10940022812) (lf 7674737328758622568468) (lf 783713206178758790)) (node (lf 103915996881045) (lf 9371846795140289593372) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 7896161338824648720460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 138001997889606) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171532435) (lf 954870335063883822) (lf 8560036937906308562980) (lf 118208171532435)) (node (lf 1400987) (lf 8265105202209998159902) (lf 1400987) (lf 1400987)) (node (lf 16980353181) (lf 1130537656016338952) (lf 16980353181) (lf 16980353181)) (node (lf 69826975227967) (lf 666607520231620616) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 319523) (lf 1135023667417153620) (lf 936849882931986480) (lf 319523)) (node (lf 8412670172895966150788) (lf 963865983540789294) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 1130512368053829652) (lf 7986864231) (lf 7986864231)) (node (lf 3350935) (lf 8781587002582412951560) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 8781695088973470040072) (lf 286727)) (node (lf 1400995) (lf 1144037461594194016) (lf 101163660148784) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 7527172397661583638574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1062934734143586324) (lf 16577798375) (lf 16577798375))) (node (node (lf 109960827576454) (lf 3252619) (lf 8781388847497343172622) (lf 109960827576454)) (node (lf 1062944631225090188) (lf 8855355968876922372112) (lf 1044942874280263748) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 112162400469046) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735783) (lf 107762541953072) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 26939175854089) (lf 1008895937198424092) (lf 8560226080294565445652) (lf 26939175854089)) (node (lf 9002839869819446395028) (lf 123155772080156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650899) (lf 8855446073854818779212) (lf 16577650899) (lf 16577650899)) (node (lf 16443547861) (lf 1071971070926241872) (lf 16443547861) (lf 16443547861))) (node (node (lf 963857191810515078) (lf 900818892459933748) (lf 882795691481890852) (lf 963857191810515078)) (node (lf 4362575925) (lf 9372026940224896368670) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 698136016963354636) (lf 8523604055) (lf 8523604055)) (node (lf 1148555360443678942) (lf 7231799291609604079624) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 6789068428839538032652) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 8855139796094808195088) (lf 114357799878704) (lf 127005875364007)) (node (lf 57729259970569) (lf 9371900848231422787630) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 1130512368188047382) (lf 15638257865) (lf 15638257865))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 8707908115977032499214) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 86871887822876) (lf 8781713137456840015942) (lf 1071961176664260774)) (node (lf 62128917192777) (lf 1008918473160097856) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 10402922544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114908697059469) (lf 10603749406) (lf 7305649325995941199894) (lf 114908697059469)) (node (lf 101717107859607) (lf 7895981169550786134046) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745097) (lf 138554572243056) (lf 1745097) (lf 1745097)) (node (lf 16577781975) (lf 1130534364192292972) (lf 16577781975) (lf 16577781975))) (node (node (lf 237595) (lf 116559171977280) (lf 7674728330355460833316) (lf 237595)) (node (lf 1135011022027194524) (lf 900814488306450476) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 827459) (lf 1130517865075179532) (lf 827459) (lf 827459)) (node (lf 3162371) (lf 738665114269679624) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 828739301008605196) (lf 7231862348606289805445)) (node (lf 3825606693) (lf 9371720687753653223440) (lf 7674737348549831868472) (lf 3825606693)) (node (lf 15638012101) (lf 7527172400960118521908) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930605) (lf 882795697320525860) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112710479093893) (lf 810737552788455440) (lf 7231862348601457147924) (lf 112710479093893)) (node (lf 62126769446957) (lf 8264925057125391384604) (lf 1062977063999078504) (lf 62126769446957)) (node (lf 1080987069898653896) (lf 1080987063388209216) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107241) (lf 101165472677944) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 107213926957100) (lf 7674728322658879438870) (lf 1220629)) (node (lf 4362543159) (lf 7379517371482252951582) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 1130480481410842632) (lf 1827027) (lf 1827027)) (node (lf 16443580601) (lf 6789032397843495747592) (lf 16443580601) (lf 16443580601))) (node (node (lf 2080563215) (lf 1135017070347386952) (lf 9076843009546522525732) (lf 2080563215)) (node (lf 8657575999) (lf 8265060173910305767468) (lf 8657575999) (lf 8657575999)) (node (lf 1925283) (lf 1130494775464869902) (lf 1925283) (lf 1925283)) (node (lf 3277079) (lf 1071931485487235080) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3260781) (lf 891789700623810572) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 100065222246416) (lf 8560181070686570725444) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 9298167918430513791028) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 891803996086911014) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87420906365067) (lf 1144021517400522768) (lf 81372450783252) (lf 87420906365067)) (node (lf 64324987297813) (lf 954848888547180572) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879316) (lf 8855401035659521736776) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880243) (lf 107762542444612) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087049461892) (lf 1135014320024813612) (lf 8707908120375079010326) (lf 954862087049461892)) (node (lf 1548467) (lf 7896125284738862252062) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 891797947497889800) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672121417788) (lf 5534689829625983565832) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 237585) (lf 15033172035) (lf 9076689888258703278118) (lf 237585)) (node (lf 97926681115943860034904130) (lf 98967723868206) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 1130537656418992142) (lf 15906676933) (lf 15906676933)) (node (lf 3473717) (lf 9076680864566774104072) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 8781713103371979554824) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 1144046259834699888) (lf 1062957271447273520) (lf 88255274414894044026257412)) (node (lf 1035937878814244998) (lf 9298059828740921819182) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 1130538756333289492) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3449251) (lf 8560036925811680657422) (lf 11476770955)) (node (lf 1433647) (lf 123154966773776) (lf 1071964472044535876) (lf 1433647)) (node (lf 8707854109071898132676) (lf 123157516910646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 114359611818032) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44533509398543) (lf 1144021518205829148) (lf 8707908119275567382548) (lf 44533509398543)) (node (lf 31339772698647) (lf 8265096193911231774748) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650887) (lf 9372081008709192351820) (lf 16577650887) (lf 16577650887)) (node (lf 2023543) (lf 1130538760359821392) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 954862087988478004) (lf 1062939679261065252) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 8264925065921484406828) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 738675560435449868) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 8707538817509052563464) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 6125057699778824273932) (lf 4630618117)) (node (lf 1035927981061849222) (lf 6420178585559972954128) (lf 127551939608624) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 9371954891426951331886) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 1062934734277804054) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86321394720907) (lf 3539327) (lf 1071934785230585870) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 9297870667660967264284) (lf 1107994368575193158) (lf 8781505959233624260750)) (node (lf 12396716473473078722576) (lf 15033172032) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856716849) (lf 891813891691561016) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 936828446616682632) (lf 954870333990141982) (lf 828744798566744086) (lf 936828446616682632)) (node (lf 105015642742935) (lf 6715398556030482104350) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 9371954912317672259668) (lf 761931) (lf 761931)) (node (lf 140204310421687) (lf 1130538762238869612) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269907) (lf 131952334995520) (lf 8560181053094384680996) (lf 1269907)) (node (lf 8523358271) (lf 963864884029161516) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 1130533258238197772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 7674593206973476683784) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 1044912086343614476) (lf 4764803079)) (node (lf 7046897701) (lf 7379481334988652527632) (lf 8560226100085774745656) (lf 7046897701)) (node (lf 14027399305) (lf 7822338320538517733428) (lf 14027399305) (lf 14027399305)) (node (lf 110016824881924623630630956) (lf 1130531060825522212) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7526974222789667537028) (lf 900827137522073616) (lf 738671711339446292) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 7527082315773431414812) (lf 1071986462277091436) (lf 3691421747)) (node (lf 5839167571) (lf 1144046255204073536) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 1130512371275055172) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5704491029) (lf 918841537910636588) (lf 9002893895968383074326) (lf 5704491029)) (node (lf 4362543157) (lf 8855256897381701435422) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 1130484879457419272) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 8559919828922833928200) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552459918) (lf 13690830915) (lf 828753594659766310) (lf 999903581552459918)) (node (lf 8657575985) (lf 123156845821996) (lf 8657575985) (lf 8657575985)) (node (lf 7315726437) (lf 1130504671069667342) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 7305739390291907379208) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 9076861010750892507148) (lf 13356032135)) (node (lf 59926672416805) (lf 954842291477413904) (lf 9076689904751377694788) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 918834384642506806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167116) (lf 1044926383417786406) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911371) (lf 783715955829489692) (lf 8560117993903508357140) (lf 96217938911371)) (node (lf 99517816152213) (lf 1134992876326354972) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 9372026963314640552008) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 1044943975603830854) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080563219) (lf 95668450885678) (lf 9076861016248450646038) (lf 2080563219)) (node (lf 1564851) (lf 116558836432926) (lf 1564851) (lf 1564851)) (node (lf 16980386013) (lf 1044920334828765192) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703804) (lf 7231790284410349322248) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6509797393) (lf 16107724912) (lf 9003056034351061729318) (lf 6509797393)) (node (lf 117111747322053) (lf 7896026214343152943150) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 747682760227078164) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 8707754990291166740488) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 9076897037348888281096) (lf 1138823)) (node (lf 1026919682631049378) (lf 6346382602065745772560) (lf 1044943972181000240) (lf 1026919682631049378)) (node (lf 44535120453701) (lf 8855355985369596788782) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1130494776001740822) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3391869) (lf 891790796242944014) (lf 13624500363)) (node (lf 61026049777679) (lf 9298113855443775946768) (lf 9002947965552190685254) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 8265105215404137693238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788341934) (lf 129752774836272) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 3288473613) (lf 810734798842003486) (lf 9076861015148939018260) (lf 3288473613)) (node (lf 65424633258023) (lf 9371909845535072895004) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976533143) (lf 139652204838996) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798700558169410289718) (lf 1071984265065775208) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 188425) (lf 1008906383028650038) (lf 90168543805476) (lf 188425)) (node (lf 8389107757) (lf 7896017206044386557996) (lf 8389107757) (lf 8389107757)) (node (lf 8657838161) (lf 137998104920076) (lf 8657838161) (lf 8657838161)) (node (lf 70927023743073) (lf 738665108900970504) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074084997) (lf 3473749) (lf 7305649320498383061004) (lf 11074084997)) (node (lf 2617548809) (lf 8264852992934283558928) (lf 130850474541104) (lf 2617548809)) (node (lf 128107132035271) (lf 8264961099116549947444) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 1130537656955863062) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093899) (lf 734172510832263184) (lf 7305586274501646270484) (lf 112710479093899)) (node (lf 4362477615) (lf 7379472334386467536924) (lf 9076843033735778336848) (lf 4362477615)) (node (lf 114912724066449) (lf 963886874261880896) (lf 114912724066449) (lf 114912724066449)) (node (lf 70926084186193) (lf 1044936279022436408) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 114358941221000) (lf 1134996726899245086) (lf 1062931982679670806) (lf 114358941221000)) (node (lf 9076653869361651925142) (lf 8264925058224903012382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 9372026971011221946454) (lf 680011) (lf 680011)) (node (lf 9372058511608756486326) (lf 1130538762775740532) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85837127663780156267462668) (lf 139648916504640) (lf 8560226089090658467876) (lf 85837127663780156267462668)) (node (lf 8523341871) (lf 7527172396562072010796) (lf 8523341871) (lf 8523341871)) (node (lf 1876163) (lf 1130537656284774412) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 9002758780282980319240) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 8560117989505461846028) (lf 2617434119)) (node (lf 7046832137) (lf 8855220860888101011472) (lf 8707908139066776682552) (lf 7046832137)) (node (lf 15772262603) (lf 117659824472116) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 90170356400164) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7527046286980976582788) (lf 13087408144) (lf 828743699055116308) (lf 7527046286980976582788)) (node (lf 12282388627) (lf 9371756723147742019612) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 8855355999663247949896) (lf 16309215443) (lf 16309215443)) (node (lf 132507124957392) (lf 1130531062973005892) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 117108525670547) (lf 954857689941966892) (lf 8560181045397803286550) (lf 117108525670547)) (node (lf 12416630964) (lf 963857187447767070) (lf 12416630964) (lf 12416630964)) (node (lf 1663131) (lf 747682759421771784) (lf 1663131) (lf 1663131)) (node (lf 2089211) (lf 630578723212591112) (lf 2089211) (lf 2089211))) (node (node (lf 4362330141) (lf 1080976068271767587) (lf 91268055433254) (lf 4362330141)) (node (lf 614467) (lf 7896161321232462676012) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 936833944174329870) (lf 7315693637) (lf 7315693637)) (node (lf 3375405) (lf 8781478916191355863048) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4899086345) (lf 3482023) (lf 6051207674188580175886) (lf 4899086345)) (node (lf 90673421238059478307651596) (lf 1143993478645547024) (lf 8781587035567761784900) (lf 90673421238059478307651596)) (node (lf 114912724082885) (lf 1080963973643763766) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298226494919463764140) (lf 1071947981182058534) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783705509597364358) (lf 900809546141335580) (lf 8560172037099036901396) (lf 783705509597364358)) (node (lf 101716973625493) (lf 7822320292945868685340) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295802005) (lf 131955086458956) (lf 14295802005) (lf 14295802005)) (node (lf 13724904574675183108148) (lf 1130534361642156102) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47832447049751) (lf 11678277678) (lf 7231871364596804927524) (lf 47832447049751)) (node (lf 1466539) (lf 138549069316126) (lf 1466539) (lf 1466539)) (node (lf 14832803997) (lf 1071941932593037320) (lf 14832803997) (lf 14832803997)) (node (lf 2089087) (lf 8707529810309797806088) (lf 2089087) (lf 2089087))) (node (node (lf 794689) (lf 17047249022) (lf 1071947979370119206) (lf 794689)) (node (lf 7822338331541218279556) (lf 918829986595995694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 882790749048438804) (lf 7986815079) (lf 7986815079)) (node (lf 3359035) (lf 891787501600555016) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 8559928838321111941132) (lf 1204363)) (node (lf 1368103) (lf 7379400270195359711248) (lf 108860241657904) (lf 1368103)) (node (lf 44535120453641) (lf 131953073193006) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 1130504671606538262) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740957921293) (lf 3506557) (lf 7305793436785970806798) (lf 24740957921293)) (node (lf 131403384971407) (lf 6420178592157042720796) (lf 8781695123058330501190) (lf 131403384971407)) (node (lf 62127843418185) (lf 1008916274136809536) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084202605) (lf 134150821412912) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5435957257) (lf 918823944785068062) (lf 6125057705276382412822) (lf 5435957257)) (node (lf 93696104703966975552176150) (lf 9372080982320913285148) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761493) (lf 139652339056726) (lf 1761493) (lf 1761493)) (node (lf 16577880247) (lf 1108013062084804712) (lf 16577880247) (lf 16577880247))) (node (node (lf 466965) (lf 112163272884288) (lf 8560118002699601379364) (lf 466965)) (node (lf 16980091061) (lf 819749694476828716) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095056) (lf 1130511268005314572) (lf 123709958095056) (lf 123709958095056)) (node (lf 70926889525313) (lf 8560027915313891016712) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 7231871351402665394188) (lf 13221601413)) (node (lf 7046832167) (lf 7379472327789397770256) (lf 8560172056890246201400) (lf 7046832167)) (node (lf 128106595147913) (lf 1008905279020466228) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224444023324234301610) (lf 1130494776941264932) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293082253) (lf 878288798419763216) (lf 675621316556144660) (lf 95118293082253)) (node (lf 62125695688721) (lf 9297933718055750565916) (lf 1062963869859545168) (lf 62125695688721)) (node (lf 132506252353737) (lf 1008923970718318656) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084153393) (lf 1071957876786708536) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 7305739397988488773654) (lf 14161191059)) (node (lf 1515577) (lf 7527082316872943042590) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 9372081019704308629600) (lf 1810643) (lf 1810643)) (node (lf 2023657) (lf 5460866824533992112136) (lf 2023657) (lf 2023657))) (node (node (lf 990895282651873428) (lf 13422362691) (lf 936838891037130788) (lf 990895282651873428)) (node (lf 12819226783) (lf 9371846803936382615596) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 137998105575436) (lf 1892547) (lf 1892547)) (node (lf 3162383) (lf 891787497708060680) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 8560172032700990390284) (lf 10134560903)) (node (lf 11611234443) (lf 7379508356586416799760) (lf 9076861034940148318264) (lf 11611234443)) (node (lf 44535388921869) (lf 7896161325630509187124) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057823949) (lf 828753601303609382) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961376916589078724614) (lf 1008895936393117712) (lf 1044916484390125588) (lf 9961376916589078724614)) (node (lf 1482805) (lf 7822239228152575868956) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 131954818023496) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1130534361507938372) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136348821) (lf 1008913530458210348) (lf 8707800033984021921814) (lf 117110136348821)) (node (lf 516139) (lf 1144001175226941470) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 828747552714588168) (lf 8389402717) (lf 8389402717)) (node (lf 70926889558125) (lf 6789041405042750504968) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 794655) (lf 14228414548) (lf 8560172046994641551398) (lf 794655)) (node (lf 1663171) (lf 9298122878036193493036) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1062934733740933134) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 7674728314962298044424) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79174032212100) (lf 3309941) (lf 7231862345302922264590) (lf 79174032212100)) (node (lf 130304812884133) (lf 8855337954478412857360) (lf 8707908145663846449220) (lf 130304812884133)) (node (lf 130305886871693) (lf 7822320307239519846454) (lf 130305886871693) (lf 130305886871693)) (node (lf 110621361578709332567834670) (lf 1130538757541249062) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1187857) (lf 10469531676) (lf 8560181044298291658772) (lf 1187857)) (node (lf 134702322458773) (lf 112160655638556) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 8265096220299510841420) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 1044949473161969744) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985488007) (lf 1008901984982138926) (lf 8707610890496253411364) (lf 100615985488007)) (node (lf 2056363) (lf 8855401012569777553438) (lf 2056363) (lf 2056363)) (node (lf 1826911) (lf 1107970729612066824) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 6051207670890045292552) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 352291) (lf 1135024762163740739) (lf 1044936275599491120) (lf 352291)) (node (lf 1630279) (lf 1008901980485582894) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 936833944576983060) (lf 7449927751) (lf 7449927751)) (node (lf 3375425) (lf 9002947931467330224136) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155659) (lf 3178821) (lf 9003056017858387312648) (lf 155659)) (node (lf 1466531) (lf 1135039058432458864) (lf 891820483057057840) (lf 1466531)) (node (lf 12027736550504384708614) (lf 109962840309806) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 1130533258775068692) (lf 15638257863) (lf 15638257863))) (node (node (lf 109960827576452) (lf 3277175) (lf 9002749776382260445198) (lf 109960827576452)) (node (lf 1062952877763674252) (lf 9371864802941729341456) (lf 8781713136357328388164) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 7896125297933001785398) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192058031) (lf 138001863180336) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898505) (lf 1080971123422527516) (lf 8707800032884510294036) (lf 44531361898505)) (node (lf 9002857884217955877012) (lf 131951865233436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134423) (lf 9298167931624653324364) (lf 14430134423) (lf 14430134423)) (node (lf 16443547829) (lf 1130534362313244752) (lf 16443547829) (lf 16443547829))) (node (node (lf 963870386419851410) (lf 900818886352986164) (lf 891802890870849572) (lf 963870386419851410)) (node (lf 4362575917) (lf 9372080983420424912926) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 1130481581190922252) (lf 8523603999) (lf 8523603999)) (node (lf 1148555360443678910) (lf 7305586267904576503816) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1089541) (lf 3490125) (lf 8559955859918876213260) (lf 1089541)) (node (lf 819750800901554310) (lf 9297861653864642740240) (lf 1062977062656868400) (lf 819750800901554310)) (node (lf 57729796874249) (lf 8265105211006091182126) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145189) (lf 1130517865746268182) (lf 16175145189) (lf 16175145189))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 8781695092272004923406) (lf 81000833945388945089052676)) (node (lf 1071952929991475342) (lf 7895918118056491204636) (lf 9076861042636729712710) (lf 1071952929991475342)) (node (lf 62127843385361) (lf 1144026463994478656) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913457) (lf 16845373488) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114908697059465) (lf 13087522846) (lf 7674584207470803320854) (lf 114908697059465)) (node (lf 135802102669479) (lf 8264916051025648255006) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843401) (lf 139654083887216) (lf 1843401) (lf 1843401)) (node (lf 16577781943) (lf 1099008061853302892) (lf 16577781943) (lf 16577781943))) (node (node (lf 253979) (lf 116561319460928) (lf 8560172045895129923620) (lf 253979)) (node (lf 1564735) (lf 918828887084367916) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1044920335097200652) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 747672308155727880) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3375457) (lf 882782497342357516) (lf 1105927)) (node (lf 3288637449) (lf 6641611572038928285712) (lf 8560181064089500958776) (lf 3288637449)) (node (lf 13490495625) (lf 109963242962996) (lf 13490495625) (lf 13490495625)) (node (lf 62129722466349) (lf 891802896575283236) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552835717) (lf 89619861864464) (lf 7305649324896429572116) (lf 112711552835717)) (node (lf 4362477585) (lf 8855220867485170778140) (lf 1071984263253835880) (lf 4362477585)) (node (lf 1008921229187940496) (lf 1135030259721961536) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507192107217) (lf 138001058365496) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946329107) (lf 900827139401121836) (lf 8560172038198548529174) (lf 1946329107)) (node (lf 4362543159) (lf 7527091324072197799966) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 698136016694919176) (lf 1827019) (lf 1827019)) (node (lf 2007225) (lf 7231754255613330292744) (lf 2007225) (lf 2007225))) (node (node (lf 855771350710796430) (lf 1144024264971190339) (lf 1044925282094219300) (lf 855771350710796430)) (node (lf 4362543153) (lf 8855355984270085161004) (lf 4362543153) (lf 4362543153)) (node (lf 1990819) (lf 85221681004558) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 1098953083654111240) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 8707908114877520871436) (lf 13355835527)) (node (lf 1417261) (lf 9297978747454954586128) (lf 8707755023276515573828) (lf 1417261)) (node (lf 59929625468997) (lf 9371954894725486215220) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590605) (lf 1130512369261789222) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87420906365063) (lf 711654507528044572) (lf 7231952420594004721684) (lf 87420906365063)) (node (lf 93091568025198314593337364) (lf 963856087936139292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916741) (lf 8855446071655795523656) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056519836713138) (lf 138001863671876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957683957892) (lf 1144008874291871788) (lf 8781695096670051434518) (lf 7822230220957683957892)) (node (lf 1548459) (lf 8855355976573503766558) (lf 1548459) (lf 1548459)) (node (lf 8389369885) (lf 1130512367248523272) (lf 8389369885) (lf 8389369885)) (node (lf 114852565098911132447113276) (lf 6051198663690790535176) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 532509) (lf 15033983072) (lf 8560226090190170095654) (lf 532509)) (node (lf 97926090784102505085681668) (lf 8264952088618760306734) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 1130538755930636302) (lf 15906676901) (lf 15906676901)) (node (lf 3506485) (lf 882780302345797640) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 9076861008551869251592) (lf 1204357)) (node (lf 99517413499013) (lf 1144052854756982908) (lf 1071964470836232240) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 9371846805035894243374) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 137998642446356) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3187075) (lf 747675612059320334) (lf 13624254603)) (node (lf 26941189316623) (lf 131951059927056) (lf 8560226107782356140102) (lf 26941189316623)) (node (lf 8117504253868195217548) (lf 131953610063926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374758) (lf 138002668585008) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1140957193) (lf 774708756708950046) (lf 8781695095570539806740) (lf 1140957193)) (node (lf 65424767508519) (lf 8855392004271011168284) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430036119) (lf 117661971955796) (lf 14430036119) (lf 14430036119)) (node (lf 69826975260759) (lf 138002668978256) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 188437) (lf 1008905283517022260) (lf 1071946878650023972) (lf 188437)) (node (lf 4094074909) (lf 810742495222071340) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 747682759690207244) (lf 14967038111) (lf 14967038111)) (node (lf 70927023841393) (lf 9076473698983914684424) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 738667307924226060) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 6715326490739862650896) (lf 1071986461069115440) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 819754092523339828) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 1130533258909286422) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 3178881) (lf 6051207677487115059220) (lf 95117487743115)) (node (lf 3288719405) (lf 9371657643955939688476) (lf 8707908152260916215888) (lf 3288719405)) (node (lf 101553901350691461164236816) (lf 16107044928) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 70926084186217) (lf 1130512370469748792) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 936828446616682632) (lf 963859941058854942) (lf 882787994900496406) (lf 936828446616682632)) (node (lf 135801968320663) (lf 783713200876404766) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 9298239993616737894484) (lf 761883) (lf 761883)) (node (lf 140204310323415) (lf 138004548026476) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1269899) (lf 131954482479168) (lf 8707755005684329529380) (lf 1269899)) (node (lf 4228309039) (lf 1008900880973955116) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1071941932861472780) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 8560036922513145774088) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 76974404272140) (lf 1543626759)) (node (lf 7046733833) (lf 95667175669776) (lf 8707800052675719594040) (lf 7046733833)) (node (lf 128107132035209) (lf 8265060178308352278580) (lf 128107132035209) (lf 128107132035209)) (node (lf 110016382146554406048989228) (lf 1062939682415673380) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7527046280383705464964) (lf 918841536031588368) (lf 747678905225494548) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 7896017197248293535772) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1144052852273938496) (lf 14430150867) (lf 14430150867)) (node (lf 132507124990184) (lf 936856485035114564) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5704687637) (lf 11544059948) (lf 9076680872263355498518) (lf 5704687637)) (node (lf 466997) (lf 918821190502973470) (lf 466997) (lf 466997)) (node (lf 2056403) (lf 698140414741495816) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 8707493781512778776584) (lf 1024123) (lf 1024123))) (node (node (lf 8191210140077751713934) (lf 13691805772) (lf 936839987327270950) (lf 8191210140077751713934)) (node (lf 96718788228421268288241712) (lf 131952938975276) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852597349) (lf 882790748645785614) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 7674674271766769500168) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3309935) (lf 1062926486464200716) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 1008885487811166224) (lf 891820486949388356) (lf 59926672416781)) (node (lf 100344827885064449117683724) (lf 12214337590) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368016167084) (lf 1130531060959739942) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911367) (lf 810737553593761820) (lf 8707691946493453205524) (lf 96217938911367)) (node (lf 134702322573461) (lf 1144000075715313692) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443482325) (lf 9372081006510169096264) (lf 16443482325) (lf 16443482325)) (node (lf 13724936101522781798484) (lf 1130531063107223622) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3691241495) (lf 900815593925050414) (lf 1107967980296126486) (lf 3691241495)) (node (lf 1564843) (lf 117658348077086) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 1130531058946473992) (lf 15101304989) (lf 15101304989)) (node (lf 1139548161054572732) (lf 7305577260705321746440) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6510092317) (lf 16912769148) (lf 9076843010646034153510) (lf 6510092317)) (node (lf 112713432342661) (lf 8264961095818015064110) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 85222083657748) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424567) (lf 8781541966586139164680) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1107960283714732040) (lf 1204359)) (node (lf 1026915284114751620) (lf 6641530507245635469328) (lf 1062958370958917680) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 116559910174766) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 85222217875478) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 936826793187737614) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 9371900831738748370960) (lf 9076734941847163109446) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 9371954895824997842998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983726) (lf 138004547862576) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5435957261) (lf 89620801388574) (lf 1062930884510711828) (lf 5435957261)) (node (lf 65424633159703) (lf 9298167905236374257692) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 123159664394326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113039213249465437307715638) (lf 1130534363923857512) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 466967) (lf 1135007172595253302) (lf 7231952429390097743908) (lf 466967)) (node (lf 8389107741) (lf 8264952087519248678956) (lf 8389107741) (lf 8389107741)) (node (lf 12987084341976450695248) (lf 828747552983023628) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70927023743041) (lf 6789140484234552836104) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 8560027917512914272268) (lf 13221568645)) (node (lf 7046750245) (lf 8855148803294062952464) (lf 135248521117744) (lf 7046750245)) (node (lf 114912455614601) (lf 12080119860) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943819) (lf 1130538756467507222) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 878287698908119056) (lf 7674521155976508391444) (lf 86321394720901)) (node (lf 3288719377) (lf 7527046286976412385308) (lf 1044949471350030416) (lf 3288719377)) (node (lf 132506252353741) (lf 1008922871206674496) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084186161) (lf 1130531062167699512) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1543675923) (lf 1135014319085289502) (lf 1071939182068629526) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 9371729702649489375262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679963) (lf 9372081014206750490710) (lf 679963) (lf 679963)) (node (lf 16577896681) (lf 138005084897396) (lf 16577896681) (lf 16577896681))) (node (node (lf 103914386137229) (lf 139651063988288) (lf 8781587017975575740452) (lf 103914386137229)) (node (lf 12819292335) (lf 109962706092076) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 1107970729880502284) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 747672313524437000) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 8707691942095406694412) (lf 4764917767)) (node (lf 7046897673) (lf 9297942718657935556624) (lf 8781695115361749106744) (lf 7046897673)) (node (lf 13758980235) (lf 123157382692916) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 137999716188196) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 954852740864573456) (lf 882786895388868628) (lf 1171471)) (node (lf 16308953267) (lf 819740898383806492) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 9371864833728054919240) (lf 14430134419) (lf 14430134419)) (node (lf 132506990739664) (lf 1062957274601717828) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 117110136283283) (lf 963864889196724268) (lf 9076689879462610255894) (lf 117110136283283)) (node (lf 516157) (lf 1008893184392560670) (lf 516157) (lf 516157)) (node (lf 9224371956932425629850) (lf 1130494775062216712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056435) (lf 6051171642093026263048) (lf 2056435) (lf 2056435))) (node (node (lf 6509813789) (lf 1080976071694614604) (lf 8560118003799113007142) (lf 6509813789)) (node (lf 680003) (lf 8265096202707324796972) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1130517865209397262) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 9076626821371245559816) (lf 3391789) (lf 3391789)))) (node (node (node (lf 598025) (lf 3178869) (lf 6125057700878335901710) (lf 598025)) (node (lf 130303739125925) (lf 7527172381168909221904) (lf 9002947964452679057476) (lf 130303739125925)) (node (lf 130306155323595) (lf 1135007169977516086) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007367613317292) (lf 1130534359494672422) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 783713206245908618) (lf 900827138327379996) (lf 8707745989688981749780) (lf 783713206245908618)) (node (lf 134702591025317) (lf 7896107269240841109532) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443416725) (lf 138552156323916) (lf 16443416725) (lf 16443416725)) (node (lf 13724936101521842143284) (lf 1130537660177088582) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 84023517546408279781031942) (lf 11677491246) (lf 7305658340891777351716) (lf 84023517546408279781031942)) (node (lf 1466523) (lf 139648580960286) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 1130534357481406472) (lf 16980353229) (lf 16980353229)) (node (lf 70927023792239) (lf 8781316786604770230280) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 6510092305) (lf 1008922875703066708) (lf 882806686598234160) (lf 6510092305)) (node (lf 8412634141899923931268) (lf 11677466670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 1130511268542185492) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 8560226073697495678984) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 5534689831825006821388) (lf 1335435)) (node (lf 3691372583) (lf 85771570872336) (lf 1044949469739221040) (lf 3691372583)) (node (lf 57729259986953) (lf 138550143057966) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 882790749182656534) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42333143965709) (lf 3539325) (lf 8560172033800502018062) (lf 42333143965709)) (node (lf 131404458746023) (lf 6715326497336932417564) (lf 9003056051943247773766) (lf 131404458746023)) (node (lf 44535388905489) (lf 1144024264971190336) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946257) (lf 138005084799024) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44533509398537) (lf 918821190502998046) (lf 738672805482364950) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 6420241643651337650206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843415) (lf 131956428636256) (lf 1843415) (lf 1843415)) (node (lf 17114783975) (lf 1130538761970434152) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825377289) (lf 1335360) (lf 8707691955289546227748) (lf 3825377289)) (node (lf 12684992669) (lf 7379517379178834346028) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 891797947766325260) (lf 843877) (lf 843877)) (node (lf 70926889394241) (lf 8707601867903835865096) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 7305658327697637818380) (lf 11074183301)) (node (lf 3825524745) (lf 7527046280379342618640) (lf 8781532985775163473976) (lf 3825524745)) (node (lf 14027399365) (lf 1080962874132135988) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 90170355744804) (lf 1941613) (lf 1941613))) (node (node (lf 112710479126669) (lf 774708755769425936) (lf 6125057704176870785044) (lf 112710479126669)) (node (lf 4362477613) (lf 9371720694350722990108) (lf 1071971069114302544) (lf 4362477613)) (node (lf 123709085524113) (lf 1080981565829988416) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129454063665) (lf 1130534360702631992) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013723795) (lf 878297596391964716) (lf 7674674279463350894614) (lf 12013723795)) (node (lf 35737953558581) (lf 98966650126366) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 9372081028500401651824) (lf 1810635) (lf 1810635)) (node (lf 16577798329) (lf 6051162634893771505672) (lf 16577798329) (lf 16577798329))) (node (node (lf 990895282651873420) (lf 13423370312) (lf 8707908128071660404772) (lf 990895282651873420)) (node (lf 17114325167) (lf 112161729380396) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 1130485979371716622) (lf 1892515) (lf 1892515)) (node (lf 3211535) (lf 936823494652854280) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 8560181039900245147660) (lf 11208302727)) (node (lf 15772000427) (lf 7822230214356251344912) (lf 1062950675720011832) (lf 15772000427)) (node (lf 59928551710789) (lf 8265096207105371308084) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 1130504672680280102) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961448974183116652550) (lf 1080953530431176720) (lf 1062930883168043028) (lf 9961448974183116652550)) (node (lf 64324987412517) (lf 8264961085922410414108) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 138551887888456) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 1098986071620747332) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733704834072708) (lf 1080958479508570156) (lf 8781587010278994346006) (lf 810733704834072708)) (node (lf 417835) (lf 109961766567966) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 1130504670667014152) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366077) (lf 7231763262812585050120) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4362330129) (lf 14228676692) (lf 8707745999584586399782) (lf 4362330129)) (node (lf 1728707) (lf 8855446056262632734764) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1130533258372415502) (lf 15638241477) (lf 15638241477)) (node (lf 3457327) (lf 8560172030501967134728) (lf 3457327) (lf 3457327)))) (node (node (node (lf 900799099506311300) (lf 3162487) (lf 7305649321597894688782) (lf 900799099506311300)) (node (lf 130303739076749) (lf 9298059812248247402512) (lf 8781695121958818873412) (lf 130303739076749)) (node (lf 121510062301381) (lf 7896107283534492270646) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503521126143666995246) (lf 137999850405926) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1140973581) (lf 13087506460) (lf 8781541973183208931348) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 7822338307344378200092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 9298113888429124780108) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549861) (lf 1130531063778312272) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171532423) (lf 1135002774548742190) (lf 9002758795676143108132) (lf 118208171532423)) (node (lf 2056347) (lf 9298122870339612098590) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 1130538755527983112) (lf 6510338135) (lf 6510338135)) (node (lf 115457138711704186634616894) (lf 6124994647185017716744) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 417827) (lf 1080987066810892384) (lf 1062950674377408560) (lf 417827)) (node (lf 47833655336967) (lf 1080959575597252654) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986798663) (lf 1130517865612050452) (lf 7986798663) (lf 7986798663)) (node (lf 3408193) (lf 9076734907762302648328) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p32855 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf641fc54138806504606f940f8f822052a06c5750375502e2d88690a8070f6401e94028b4b16942d1859f09fe4f1c188880f9032203c38a53ff89ea13dc9ff91a4a8131cf43a191bd237646e43bb86db0e25501e317864ea78b181c1ed8439278950162de85bf0049500e24583f68913122423d8556a6870f6c3028439268550062fe8402a7ff175c8dc53fb8e321722444d3fb2369214e44888530b591c5e2ff83d3278e13fc40c8717101f211444447af8f5e203a9fec88f10fd4fee3a493f9a33609448c453f7903219fc422886ea7eb18c433853f3852219fa9f8c32704594fbe1e8802b07d54fb63188690a7d71b143018690a7d31d248cd53e78d8a4c8a9eec3d927b94f963628690a7c7181c1ed843908194f7602093dca7c318249a353df840608b29eec44507f14f6e1e093d98b22072a9ebc00b003617a427983f8a7ab13d40b053d38016005c27b82f902c94f3640c93cd0c3d4f462a3848ca79f170434b450b8a16141c2ab53cd908a21729e5c06d26414f262f484f326e51a4e1ec8692a78f17fc27f8404867301740414337866e0db419c47c1910a1f029e2c50f081d4f0e007800b03054f06005818488130f6c20447c590da1f129dfc451010d4ef6033840c86131c843918186860b0c241b28304a62301b4988418b8a1a10220c3c18b002e061a9ddc72326894ee62fa85cf0db6187c42b888f10fe1c4a9dbc2010076084a9dac13902bd19de00e80b525c119ce33b85b10ce54ece1b583630f154ec644d87d990ea1f629d7c1bb02724b8214cc25905314eb62f6821a839b0da41b1858b039908be1dc83bd045d4eae0ec81f1122d4ea60ec81f116b14e9e0ec81f116a14e9609c818491530a643a888a89023215c447881108054e8e09c8164a74318c433a539f8116033a911c1f303e232b2910d22124461a6c90f52f383564bcc2ab539b82aa4e6a9aec1e526b94e7618d88a70fdf22343f7539b8aea06f29ccc1d903e607c45ab41bf835206fa3b8c1f30ee14e5e0f881d903ca2a829cac08b01994e4e0d781a90199134626886e6a723216443cc89110f14e3e04580f284bb081412e8024a71b00642e4538b8c02100e1e98402a71321b443d5387808205829c2c2030c1e17229c1c1410a0e136a9c0c60f00be08aa9bfc083010e016c098537d851e293a9bdd36b10514de600b801d01e54dde213841b1acd4dd644c8833911a20ca96cc74f25b14dce1ec8447006e0fe29b8ca71144a075451b536f8b921d5c3718556a6db0eac1e7476187161d821f4c3d107d110061e98400a6d7223c40853698a86155424747618e9e1d829b3c05d00fd412e087811d0236412a858c19b032a06848584de99bd2353c0c78d4a9bd3066c0ca8de88dbf1d5c36f536587a2174421083e8a6c71a4412d83808dbf1b7c2ab470b8e161dba9b0c13902c11cce0e583c1077a03e206ac59107821e2a068c0d1001a03521f6c57107da123a296c7550b1a1ccc3c44473872a19243b241cb8356072a237c46f0a5a11ca9afc5630c864b629aec1d915554d6e9ad8cc9198a1e3c663535ba6b634ec3c98d38a6b71e5c3ce8d3c8ee307940f88ae88dbb15dc3b841698ea61dbc3b886dd0bc617220b1c163001e05a29acc201006a17ac17b8218810f021c0058084a6af017404247ab80820fd23d4c0090f561ea29aac63708b14d4e0478479019d4d463aa87190f12151437347cb911a1f2a9a7c5df07e54d362f0862ca697080c115534784064d1a9a4c2030c2a08aa9a3c32504594d161dd8786a6871434207534184061824115533f85ae0e0299ec2cf06654cee0208164a67304e40c4478d8eaa1e3299bc203044d4cc61ed933090fb0f6410080430049121e2f2848707e521a644788688f5f1ebc43e4de19bc637842ab53358bda010c1fb5333908a203a998c50f0866102a997c435265b181c993532b82760e0204bc1af012d4ca61ed840aa64f0f6c20653258c2a0a92990c3db26414c8e318868ea6431854206531f8c2608b298ec13903054b4e2b792d2a637056c0aa802488230f6c208531987b61854208531790161ee644287b890c7221443147e98ad6123a3d9c7b30fd122c644288b0a62b0e74989c7530ee120264488808a6231854116483f90c62214405483b914620ea3ebc8970fad20f6427883e8f631ec441e530f907e213c3f9530983524c2296ac57925a94c262bd93088f0f1d543c3530d9012224442c530b835606bc0795309874606fa983c6310cdd21c643886c28fc71f8c4468898a60b16ec2e0868e914316bc2d8868e90e322844518870a5d70e4c975530386760dd41565301818a06fa97fc205040e0e0297ec25b050d4bee22b85568d2b0ea434a52f9a5ca0f3a97bc38b070e2eea97ac0ef03994bce0a081caa5e30f741ef8556a5df133428052ed818e083c14452eb8ace19143b252e9859e4b9a57cc38b07122be2973c25b07320e02972c8950ffd4b8e0f88a78a5c306fc0dd839b02c90d7e14c835f06351a56166831a8d2717a41fc40f98d2616e434a40f781ee005407c4851915a0f3c401c7b310051e9e3d388510b5922a63c088a90fbf21d43ef52df853221c43eec8a30fb94b7609c8024a5b706ac0e652d98d861d944398895912e225296bc8a311414b560d480c925a70e7c0df41bd835206f2968c45509194b3e31e837b0aad) (ReplayFast.packedGroup 6 0x1d0c37385c8a75b461c12991aca71702b4012538387724d7e2c592daa60332640f381f5069a2bcc66d8c4725eb15bc1cd81bea5d715bc0dd52e18b1215ac2ce52cfa59e462c11c917aa59f09041299170a37b183c9a548a38616061a44bc615081d2246303840e911f4bc49e2488d80d246f2443c05b264d22160d493ae90eb1d3c9af486d83524b8238bc0570e2d169602b85a490ab1d64967422787b2089a427c6a1284921361e993c688e71d3c239470b8ea61c2a422c57926011d9e3a78766841b07e410641b5834a06d21f2c3d107c90f9e1e883e68d2b0cfc34a422183f60882202c3d3080921061de92f48efb1d443be47838ea21e0a3bfc7510efd20163a792ea8ec71d3c3b1440787a6101a3b2c74f0ec91e063a887808f9f20143e74837909e2132416c84f106d209e42788269033211440c47bb908a1eea412c8751049207e43a881e903b223440e4361912e0d82410c897104114e645185388fd7228c3f547f790da221a3dbc88510591eb644887b68f4b223c3d245ad90aa16b229cc8410a710d863fb836080131eb400447a58f4a00229c0c5c10cdd4d560d4940ca69f1834204534780a6500299ac3db277908be101822ea66308049d6531f84064e02268c75709a14b4e1ef938280b301649c551b98b124eca8d5c3dd26a91b763a986dc8f570f643d5519b80d64cc2243c3d9090d46261ec934ea2f301a49a351278c124d32864c1a925a5050e0d681428dcf1d5c3734265840a09923c2c7550f091e263aa87888f171d543c54229840608a222cc3dd08b106e60d481b8837706a40dd41c18352070210dc201043508661008218842b080410a42178402085a1fac3d907e90fee1ec83fa8c7b1d6431e476f8ea61dba3b6c7530ed91dae3a9876a881f0f6c20742db840e0b6a26dc3df09b5084e1008212839306ac0e441cf8356073a0e3c1ab038d1dce3a9877287ef0f641fb43f387b20fca840c069263d3e6e03493e08a5b0eec29640d58eaa0352205c3d9266908b6029805920ed089e24183f6810b02147cd912700ba102c8d5822d00a601648409179040643248dc918904a6466c192822701d64f0c2908082a37343247cd91270a424d5a864c40b235608b402c917900a642047cd912700ba021486491bd23120c94129919aa193102c8d5822d00b245e47cd912700ba01f400780330312432419291b8a37b080c0c380eb044d102e8de83db1f36449c02e850f0815500e0728024a7ff168433f51bd88763e6a145c57502c90a1614283670515449ea018f9b237a017c893805727fe46aaa01cf9b237a017c11693ff8c2a10ec99352e988624c9a8ded127237a45e2421c69b0c3d0a7e29c8361053e210a8decf9b00aa08b4030843b1f36505ca0a51bb80c246de3069326a34b18c4336422da312021411e822c90ef1794a0147f9876e4ba2116c08523563e6c8bc805f10ee08b214fc84f0ff108b68bc91a5219246ec1168819108a217404291ab0bee4ffc8db429b80be080c9c0860f05360a7ca1651bba33650ac8c451a5a2f202148d585f7237208b440c884510ba02148d291b78c3e46f404286bd231108b67cd87fb2376017c1018085235617dc1e98405278e13f48938325045a089c3079409236d46e60ce919aa34b3e6c04285cf0ba246e49e491a48ff7017c43d47d38ff61f4aa17c03327e150b6116832186420e02a15c25301094ffe7cd80850b9617449ff54298366029aa13c037088e0ce2a11c189003a03d243bc413082e21daa04c28d1f36061c0c481c3001e01f407e80eb2102500440a87c101c54fe604980f4a7e3017c04153e9801a03d298fc203065e4c7a7cdcf9b231119de2bc867690f7080c43d418b8c22062a418c89710614f1636f85570282136a98cc06d26310fae1e883eaa62317dc20151b5840646d27cdcf9b04aa02128dac325262121fe047855690f7184c9f84085810a1d248da486180d64f12407c4eb0aad10361ed840c810b02148da8607101e104c1ed8861081b0184206486190c2508c8bc4861a36a021430383db101e104c036840c810b46d49f4808510c23e6c02f917900ba449c18691ab0c02011c1e991b50e7a1d0c8dd91b909fe1b6c38a888710da205c2034861a356203c8da8419234a1d24444919b033e4322115c89110c102168da8749233646ac9fc8f9b231246d411c91790c1246d439e91bb0e8646e436d880f0826080c115822d282e0c2c86482e3010a0ffc43bd1a50f8700dc04143ff8bae137c37a4085a36a1d0c8dc880f08260a3439e91bb0db617fc43d887710da223c3e1887f28121c548db84fd09fe0ffc1509127010a020c84080fd001e038c0e181848f7b223c3de486b910a21aaa12c26f0baa11a4a0348898bbe22229eec5890b39222627a93dc8feb228c3fa8360901f46d4444880f0e9201b48bc806128473e6c11f919aa7ff4ffc9b991a4901f46d44448749101e01748cd8197224d203e8d58f9b2336203c034823f22f1203e8cd83d3008e449c39e8743237646e42ff84ff06224f1c36d880ea843176c31886c50ce1507e2e08690a83300cc03f488991123e6c8da9419283b0f6c303843d0819506e1019310a83322247cd91b50e9211448d5919b07a61cf43a191bb23721b6c0418027006e00cc8d290c90bae0b8c26f83eb0f5e1bd2a0bc033010550560c790c887f3)) (q (ReplayFast.packedGroup 6 0x9ec10953d38c1217849ef934b04321fe410b51bd8bda0862844c36f050d421e01b8443010142162f68216a0ff017403e507d806a084a83dc0610876020a83ac06128391fb602d807c892f1fb418d4491892214fc24b481b8272500c9d24811854246f2407c3b906691f162fb881089e313c44074007800e03f43e2881b00be021403e80312032046483c45a18ba2228c5b042798df21722003c085000e206c3e2908720fe09e483a805708261144223908320fa17dc2e885a120f61fec844884d26d6215c83c86bf0c3d16863e2800708a2515c84142798f8a206c02f800708a2420c13c860f27be41e4192825320f509e63e28007010a206c228908300be104c84286a528ae41ec1929339266e061c0c4828d077a007400792db00fa14ec09882a906ce096c0de80d30b4250b2046c2790c6a02329e2c02d08c64ef6255882b105220249b5943aa63f014c9a3829328214c3609c933aa3831afc352918e81c7098c2e440e181c6000c07051a990b2187a894c1c509fe2dba3e2c0850216001c228881b261a1fec3e28053010a017c0038413088e46a48e0860f263e4f7c1468325278a50048e293bd22514f160299193223e4ef6a18940f1099470602993bd23824f142fb93e0a77b462c8c2918f0bee174435293cd268d46a600384470f8a014c04284130b2a471c8d491950bee174435f93ada79a100a986c0850216001c22887c500a6021440d800708264c348ce93ad23164ef484091c50bfe100c40a87b7095a1b048e351c1a3824f149e39346a75b02142ca91c6a61b1f140298085000e104c2fb840326d6215c98685d10c3e1afca22530d810a014c20985f7080620543db930d095a1afc2239184a61b111c0428595235113e627c83faa36716e433645a18be620a43db886910b619fc2d0861e8f8b001c3e293d3261a421c04286bf0ba2206c20993ad0ff646c42fa861f10b61edc042810d236612b29d6c619275902360468264a863013ca1853d3887611448d6530d800e10ec8c3517596c2118ca0a48a3a61a187a40dc81b20ee001c83c8451047a420a40dd433010a001c40d9171114611448bd48a380a6104c2fb86bf08064dac42b844727a645d240dc00708a2001c2099433010a016440d87d3102a1f04300810b00a6512c14780e3114608f4a1e544b800e104ca198085088e512c8c248a39146038aa25d18b0ba201649b588570c02187ca22c6bb232950fea288b60a62f1754044802d04de02a498b83e8a86b0a3c0868051011200b423180df0f7e1ef43d6882901520b0c2555433800e1144003843b2865228e0e188a3044150c60e280e2a8531ef406d536588c24d92a0ad45109551f1621d87c4a81300bc085808908c650a29e9c5d10c3d4ef60cb9128a23b15b43b550af86ce06fa845c5cd0d62187a843c43b000d41ce30684108f8b111c8d140dd8782164496d40a78ad61232003c007215e50c43e24007800e017c8579431010e020c01b8031006603f444b808501ba029a0abc15702852d8601693bc8f8b037483a4007a86242bc00380dd0f892d162eb83ea8f8b1d2488e417782ee2d840b78c7e82ef05cc0b88b4481bb33640b9817118f651345af4007800e41dc84185f9286241d402a90af010a037483f824120f6063c839941727a6421c2e781770e82187c844885726d621320bbc6bb211503760309417031e41ca003c085286242bca239455009e021c07e8131006250cc8928083038a063c003917b22e242fc2fb86bf27a6100c8bf936b0b9e512a003c04f00b2205440b87c10f8a03740718007051e087c0bb84ff232f1d048c950afa15e02148cb8749215e0214a189075232e5114a1a888920e6064c83d5197a82a50243e1c0610f8542bea1890af00be225ca1f808500be020c01b94530e92065c8cb543fa15e017c44b80850f864eca8bbc363067542be8bb8749215d509601b85df07ed42be8bb9447286202148579121232e22240c790c2a15f45dca239431032e0214a298889033a42ba8bbd447010a50c4a2d942522ee50faa06c5470b3945de0e2808701fa45dca2c804f281a50cc147823d01c61f0440a840709fe51728d9c595236551763a091c4a8b7065ca1f54598bf218048d65177a2ee106c8bd545784a641e288ed121223a08e488f5455a23a44a411e911ea89b0ee40e3519985a2050a8cbd199082a465a0bacc1902ea2faa967c05f01014496967919d22e608f48c150298af206ea053d029224a448ca268089005a118c02980a70f6a1ee49b5880b2875514e8928415224551463db880aa89b5134814544f8b160722a26c1b3215d512e42b861ea89313e4349544780c24ca2a22c0611121510e2c881cea883115c04b4e499c8e39242ab543fa252106c8925303876e4c0aa1ec1c5225150ee1f4859f080550e62ed86c50c5950c602e9431067200cc01b800f030a06241dc92db0a8a14ec2c58529286f1d0c27d5435a0fe105483e543180ba0ce40078189030a0ee40428037006250c401992db0a76162c0dd8cdb03d22bca9d6d3ad233150ce8d69177047a461aa18c05d26524ece9d991ad0842468aa16c45b095550ae306840ea84b467420d9198a82b420c20d907ea81b461c20d918aa813420c210907ca80317dc35f93e188064f1e9bd84aca78b1afc35691c0a77b118c9b253b3883610548d353af8e7a) (ReplayFast.packedGroup 6 0x54460d681af2a293b96772836906f60a1c0d681af2a2209b41378d8d2a2b085c10085b5004954461b4837b050e54424a6c1ad035e252c4a68024aa27544c23284611b35544e6d184691d9d54460d681af129e254e4a98024aa1f0f644a78024aa1b541c224950baa1608c41238d54aa1738ec11d8d52aa0f541c124823d1c75541e72582311cd953fe093930a9dcb0da41bd8287035a06bc6d58ee5004a0804727826b129d3b961b4837b050e3b9473894ff0462393aa82c12701e13b962aa81ad0a8606bc101802507b216d424a8ee51b56541410b8e4eaa0b0f6476b85b50c1e09ac4a684631e02092478886c9048e18b42278d709dcb150c2aa83d9092a5414136894d1dca541ca84c2491b4d541e2a1855507b21254136894d1dca366c2308da30d92258435b8dba9dcb09b41ec846908ca3b3c1248ed30d92258435b8ee4aa0b16d41ec950504de253423482171c89540e1b4837b050e364c0d681af2a06080c01282490b6a541610b8d8caa07364c11e8d8e927f06b40d7893f127a0092a80c26d1b1953fe2da8216a9fb1304985470b8ae60e7438554fb85ee085232ec687264d194e329865d0b91535e1d1857b29ae4c4c37c94f0a9f31d6431b8556a9ef15d4049808b0aae0dac0df54f5a61200e4a6254f382f605fc01254f18cb619442e454ef8772163c0c081caa9db15fc2c08cc2a9d70ee40be81c6a9d317a479683f9018a0702a73c8f103da231aa72d2711fee106494753f58d8e4fd2a71c41508463f32a70c5750e02535a5afcb5f03b63262a6fc5470926123c020949ea9bb1584376876726ea536e26684e4a98b15eca6254d3870e0ac4a6954d98af6535e1d1876ea2fb3e7c8df824322f952a62bd94a885571c842c68788854f0aac1b782a688e7156c44e8472a9ab0abca69c25904e9534634494caa99f00942e28458a99b1624a65c3bf0f15532605f9308a98f15b49ee54c5874606f2a61c3a32612121436e54c1817e06eaa5fc793293152f60329336913345940e290a490e721cc44c54bb8ac61d92a5cc6e309b552de1928069263950f6372943ca96b01a499b54b38bce0852a58c7230f1152be2f585e70ee514de17387e10fce1fd4416853709c952b612c82b304e952ae32485630ecd52a61d19312a907158c23954678bc64fd2439c83309c921c632f86550b911d8e25c94628a630e4437687628a03519c280447190e21b0c298847110e502e61d09482815f02e405754a78cf61e02057c0af004952961678302a947151c24954a1891e527e2f283f8a93b4be43b1549b85ce1ece3d98838a9330f3c9728764a92f0e84a4ac56d0edd524e1c887e30ec5520e2b69482a92315bc0de548f90a6204aa44c39f291152362698142a91708d48e854898ade5182a43c0bd2611521605e81b895ef147c57b545b80ca00923f8c5b328b51f7e3ef87f0a907198c989489d913a20dc2cb548185ea00fc10c547f8cca0304143487190e21e02238c82108e14ec69d88272a8df0ef4a37547d8c221022a3dc7470edd1f8e3f182e6a8f305740de54778c922f3aa3ac7030edd51ce380876ea8e313a42ab477f8e221dfaa37c0eb26bd51b607582a8a8d722848e45469806a020aa33c83d11555196413889ca8c711642ab5461817a06faa2fc32503955176140825f0cd9516e2e0866ca8b300fc10954578bc20852a2acbcf19ea028c5835453842a084c2d7800b269551362b781bea89701ac99454498bc2511601a8216a5bb018c96e429f899a0a7aa1ec13b05b550d62c48788a867019c8db541f8a4210425a2c4df168920460328810a7d316eca0f52c38d9218b2918c5eb04294726301862ca01f17b48e44f2b8a1e104214dc03f1e5503869f492c30536038480782512461503e01d812e8dc31b8416d53e981c2403c12a923085fb00fc2f582fd04314f8601e83f48a2b145420853bd8bda010c1fd537f811e46aa965c433264d4aee1328380a54f18e413252898aae04f426d525d82720bd40b251f385ee08628e4c04307f1445621993208a1314242818556a15713d43d5506d8bda10fc11344418bbe11041134f2d80825122113c03d044d3cae2f082f5043110d6303843488ab115431e4435886a4cd214dc74924b909ee225862c81c33cb47959231281e49748368031222a11449618249047a47248f9827b0536038213dc2f104f5038688a843b254e104c836803124621144961823d23e6017c03e81232156014c2fb844d2576100c40a87c101fa5004965829303ba038288ad06d0062503c92e9231222a020a8b6d3e900fd41b6a07925d246241b488ac05f23e608f43a492c2a0db41b495d844d27c250cc8b6506d893241b401b844726fd41b6918906d02324f848b6928907a200b423193bd287a42ac044804f222a018402f92a723e61054a1a5115a7c245b48369231282e020c88a8035026e47240fc826b0f4a1ed4054543da7c245b402d9433a82e063c88a53bda462104c21d8451254e4b0c02b86bf27794f868369231284e4a249f08413089a114495d92c30232118c5b086bf28294f869188339006a4f848e4543188a200d419c540fa462503c11c91f2a81f48c4a078253258550b62f58218a81f48c47968f2b281e09148e4541d8b5e4c9aa08c39925f9503e01a805f27a5500e2f08216a7c309241188245258647cc7cd925c84f7))) (q (q (ReplayFast.packedGroup 6 0xdec14385550a8605446d586d9092a3b5c4a68d71006a54045c9802700f607e42268f0083f304642318a3e804f3bc40138ddd29fe3c0423184151769052651e8ab5013e2ed2013cef1006a393c2ec81f9006638141e880270112040402981b3014a1ed43dd87a50fa205241064d8983562d7a5c9c15106d20dec14388c10db23b5c4a68d71006a54042a18555092a36ac5c98d891bba04048db807b086e28fc2318f009b1306bc0d5943300f603ca5c9c151118225346b880351c9e0dec1b88231049239c47888609269610f444382a8929b05441b4837b050e25344b2c2551e2125361238e4f0bc208ec12882151ce23ae4304886786a64f7a36cc043006e254c727465d81120404054415190ce0da41bd82871182253413785550a8605441f08469092a06ac59181a9156e07545d3415186d20dec14388c10db2219c0a8894d1ac201046a5826f035206cc55c4151929a00dc01981511dca37d411882450492063c7308ea91da63e6c70f41518a86155401b8495006600d4137846912ba37ac0a88dfd0d7204645e38a3f00f62ed411884151bda37e4307865d2695054623485430aaa12541b48377089a46dc5da8df9082e38043a183070e9205424aec1a912c925366a18037006a00cca808d8d0492369c3a18d891b1a366c1b4854306ee15446d9830709f62e4a4a4c60d2595219e43386d904aa369c3018da706d20dec143823b048e09446c78d8d1b2e4f7c2f083530429219e36c88c106d20dec1438867129225344ae82551bb2545c1508e79847639b24aec25512ba3b4c0218e0b848e392a4aec111083225724a6c94d04aa3bb24a6c11104de15540d48543035618349938413085a12547058e79261612fc4a68469156e2c8c0eb8bc49cf309bc6e78dd908d21acc51f84c1178d382e088895d12992526433894908ca095477e49498aaa150c249811104de01c41b4837b050e04d451f4867848e219a0a8c5430aaa12541b481a90aa21dcc27d894917222adc5e48bc10dda0544705494988d2544c7548edf1bea1b241718b990c862e6a433c86700e2542c13788c106d20dec1438555035a150c2a881af10fa00fc2f0849504a22524a7d84fb047639846f68e7908d2258626f8bc0929308ec72e486784a21b64301811111820da41bd8287035a06bc408934b27be252443e945710ce1a0c89383530826372c754895d88d24c5a4a4c7491c85219e009836906ee00fc2f09457270a215437e830290ab0ddc2a8887b2a1d1b66460801100260da41bd82870aaa152c1b8854306ee154442a895d054a2584123825504a2252436c8e511e2a219c75e494986ee15446c68da71b2e219e2f0860910f6545236cc5430aaa23042a5855110aa0dec1b8895d054a2584123825504a24f0c24a82a9004e00440098369050e09bc36c8867129211a4a8984351d9525261378bbe90cf06a47258ed3007e11a44b28e008db31b6476985d5109e11a420c885f90ce4ccc1f446d98bfa0f4c137862f0c1254147218ea90bc2175442784690b92217c4a486d90f4d541630483770aa23e6c43d95050bc254562e4950fa9f61b9aa82c54b07fa154428b8e451c22394c23484ff17854f0e008801306ee15440218e4b2a0a390a4b0c37b06e2257415285430a9615542a88855118200440098377278625841f08ee5049209146b68d5d2a0b18242ef887b0b921d143734961a786350c137836906f60a1c2aa8543092a25846b053c386d20dec14388c106e2257415485550a8600dc01a84952a024f0c0939513177d4f0e0d781ab06f60dc44ae80f305512e4e26f82e517253b967728043006e354a772cd61006a39126ddc325278525ae0d681ab033e06447218e11064a060a4aec95d12d636ec7725503808237aa772cd532a1609549a586091c9536ee4b5895d2a16091c124934b0c1235b26dbd517025525ae4ae896b1b1a09241188da72682363a6d7c1af035654124b5c5430aaa230401b849506d20dec143895d2a0200dc4b589611c8925ae01b824904622efc2348ed3268239824b2c1b3156d25762a18555035e06b443e8495118200d41b4837b050e25746a1823b1b1e4d2c30482551b4d2576137895d12c311a45df495d9ac208ec730934b0c12253612a8ed2927f143419a48c186d20dec14395111dca0da41bd8287035a152c1b88543035e543ca8a9501129a24fc15482a5040600941ec95192a2623046d795031b4e36ec3c5931312d625943bb875d1b6e1cdc6d948c1835223ac0d58911013e11a446089610986075c4ae5519aa0206a447583d91b56393c76b809f08c62304780812712a7091c6b8493faa0224fc0d781ab01f606b40d78de10406254a4b0c3d912c21a8476d5501aa3254046d55515aa1e3b941b4837b050e15540d683710a8606bc24a83d9004a080c15295171bc224fca8c95151b555466135826f1c9d37866f08293051e39d26f0c5550a96150c2a88dc305223782a8bc1af035603eaa87cee506d20dec1438555035a0dc42a181af03563a546c98e991c7e5464138849507b2009410182a51cb224fc14a80fb1b8d3b961b4837b050e15540d68543035e3b9474a8d932a2e38fc13895192a1e1252a8cce3f04e206b40d7894d08ca11a47468e8507b2009410185b71cb20fdc22182351ab1545e1b4837b050e5442a8acd8f1b0a3634147826d127d) (ReplayFast.packedGroup 6 0x6bc42a866f0ce6170c2e285b9004a04044a48d550472542ca7d8d5c929305b401385db0d962154339866f0b720dec1b8894882030dec1b8810112932524154934a929318b439bc4b5261504066ba837b06e2355415282912a2e351c080950b1af235842a18551007e352c27d862d09be12d452847179aba360435583c917fd05b601386310d8e05b439b871690ab0da42a18a3e8f5352c434747378bb619bc30183690a960dc42a1868f0ede1cdc3c44717804e05b454281511ada18c411d824704a239b47258eb50406183c2f3951110aa004c2e4416d804e1b1c542815106f60da414085e71866318472c8da7035e06b443e8ed302da183c73c45aba6d613f45e4416d92923bb402683d1022200a436386311d023c7411d82511cda3ad4408934b27be45e46ec828d061638a4044884d102620543e0868f01b61dd40b687170b561ea2740c74104a23ad272cc73d004e1b1c318854b06e21e2470bc6030d1d37b6044941298c32a14013836906f60a046b686030bce1b1c13d4c33835e06b443e8413236e30cc8e48d6c9867104c619841923923bb2619c41323923b4a542c02706f606b41b481af150a39646308ded10fa0a046194ded882646dc70b8425083e37b270bcd65082e3582630ca8502a206b40d78e8110fa385c6304e819d0210942138ece9d0335a42108d609cb3054412a8e5918c2054272cca85082605441bd81ad06e206bc43e8e171ac2105c6b28def055208f49a48d549c2f09540a84def86f60dc40d781ab01f64c9499a4a8582a209545424ded92923b2a619c5e51865371e27983f29ab3047c0888da299a704140888d84950b05441bd854b06e235646ba8dc707b62a146698ded0866351c1548d810f160a4c6078777031635f2669cd591aea05443538cd31ac2350c6b48b6108c60464a0a4a859b8e35646ba81510d4e334c6b08d430aaa150c6f78d69091e118c08c8135150937be0d5843316bd371e0a88d591aea1a9c6698d430c3206a40d58d651b66351c6e38ded1b0204541e68b5f26e22d6457584bf03ae33126f6c1ab29fa2d7a6e3cd611a8615542a18d69091e114c2318cd09b670224080931e9ab3009c3188d4319a635840a88d811ab235a4363854b06e208f41298d551aba183c43d87890d1d356635e85d116c2202442c861f0be217d42fb8d7d1aca14342084cd382a206b40d7887d18c309246a94c3389024fd25e4c04d08092ad60d681a9007e0582171c631270905460a88e911b2606ac1718c331d1217dc55a8d59006e00d47428e3f082e093411b8bc91d02396474687fb16c236ec75088071c2e4dac02b84ff08092ad61278257048638fc7408e59007e37bc0d58dbb156930ce17181511d2231846ac824f186638fc01f8dee98c30b8c0a88e91006a10ec71f823726423962619c25704863a0472c91b5156b064470b4867835a06ac287818485c706b40d78ab5004a16d417181511d22009c5c98e85035e06b455a802507b63a2420b8bc91ab2083412b824f04863a0471f8e5910ce086255ac151156a3a425e4c1ab089a2d7a5c9c5e5087e2ade24083f685c7054474881ad035e0b8c0128ab58402080c71f82371cb10b8e74681511d22364c2aa81a90a8606ac1ec8e85091e118c47c892105c61aec75242e396c2202c3db84630842045c0eb84ae82a3364c2aa81ad0a8606bc0a882e3004a0f641ed8e851d122ad4746848f08c610544dc84511ab2044c09a88ce956b054410680270d96176c13d42e3804e176c1bd83690a8608042e2828105c61b2c3378a3f8e861dba171c151004e176c6c985550a863a341718e85091e118c4e542e3840238fc1b481a906ee22242228def07f213cc74e830705ca06cc477420d835a06bca02415182a235641068e850022004c6c9802706f60dc41718e8d26d2044c2318423147e10e4744804d156a180c30488c11d3239641528dc7052a304255ac5db06ee154455a8e990c624eba55ad3c50d523a9251fc1511ab20834742802705c63a342118d9308c6044c9b4854b06e229dc09788c128721cf474c8ea50f163a844b0c77719ad23061bd8371035e06ac3018609054a03ea171c5db0d96112c3a4862d1d02182411f8e5882a3083401385db006611440a886cb0c5a180c1714151841a114474280351c7e00cc1b4837b0502364c0d58e8d26d2118c0a8820b11823a244a6c41516bd23061b4837106ee21849a187491c2e0cd47508e8105fe0c4461947d18a861544a1b8cd28f77182431645d98d9618b2171ce991bde3a141b4854b06e2150c1bb85510e861cf43a48e9d09f63a943c58ea11d020c0c26f877705c63182106c043006e38fc1068d5887c30da42a186cb09021d0c3b78672841b092c1f040279182009c1068e85008600dc71f8d59049e092c74883e18e923a02106c0271b263a54460820d04e238fc01f8def006a066c6ac420d8a8615541f08495004e364c74a846911820da41bd8287041a00d401f8d590bb21eec74082570e863a423ddc5d90db317aca7d45d99bde0f842a185511d3a13ec4b0420d8a8615541f08495004e364c74a846911820da41bd82871c7e05446ac80450bb2083417c87731d3a2f243ae8ea48bb3356471f824b1d01083623481ab164606a40b18077046a2ed472c94b71c2e05c428d8bc282a306a455b8033036637ba013c8c106d2)) (q (ReplayFast.packedGroup 6 0x6b40d789cb00491f461b8837b05461cdc0d681af006e083401285c50fa237849f295068fa354344b74737835a06bc20a8717006e083401285c50e6e4f946f089748e2f39146e78e6104d60a3c5c5459f820205442cf87172a0d1eee53b8a1d014628f239bc36906ee104c20d949f1c9613cc27a826b1e32380418382e512811c5e013836906f6040414080490bb62304a1086c526d21124316459f86f60dc439b44a99b1e08c46c6416d89520da41bd81010502009c2aa854307b2123c0a883712a2e05b4152451b84d63912254c36906f6040414080270aaa150c1ec848f02a20dc415189791bc205b6a109506828f0a3c4bc4101815606bc0d6887d0aaa150c2478201009200d4012814702a206ac0808d9b1b1e10545af8451047a369a080c1af035a080401a802510fa0404730816d047a1d24769416d84723aa2080c1a9035604020a3c3db035206ac6cf8ecb0203118c47c81d1124102ae7348da3009205440d681a90a8615440d7823d046208e477e80851d62080443e803505364d640128ecf1bfa3c2427d84df0366240a04dc0352a21012608080491ad20544542816d0e2e09443a48eb0809312a40b6804902a20404542809b0e2d0126254804902a22a14080816d0e2e118c055823b048e09447308e451d520a6c7cd8146815712a40a881010092116c542816d0e2e009c1bd81ad06d206a40d7887d0502508405594550d5a091c72840ab835e06b443e85550a96150c2a880ab08b650841b8854b0f1606bc0d6887d0352107428d826b0146394472a8b090eee542c4a4887b1ca5146e3158bb68953012422d8151150a04040b68717004e0dec0d683690a960dc40d781ab1a8604642318d6110fa0a046a9942104d635d4520812f1b021e2c07d8bd3054a1ddc6be824510f63572024c02702a22a14080816d0e2e15540d68543035e01246a184a91aa621f42478d610b3e146a001c415005a12ac9e2882b00061eb4054459f8d8a33d43608d808a37359420a802d023206bc0d58d750d5a17f46d9804b1a8e20ac41480fb101221a414693ff07d112a60a880491a8605b46b28a8502021c5c1bd83690a961544104826b05020914a858d5d1f3621ec6a785171afa13fc5e5404982a205b42aa81ad0a96150c2a881af009210742118ecb10fa02ae1238e48809305440808a8502da1c5c024809b84a21d246cb404982a2091c024815102022a140b687170aaa0dec0d683690a96150c2a881af01360a04724950b1292080c7cd887b1c22145c72984ff12b22f0c4b580252a064da204dc15102022a140b68717013609443a48eac81370404024802902a2356404d8813102a1eb43db84a901550f9e76d83e71b9d12a60f484a88137040402481511ab22a140b6871704a2026a1f3c8111cc1026e3a4809a828f37d40c88e1e813701340d781ad10fa00a4754823b1cba026c415814710161ee432e8dcb1022012c75e4147835e06b443e8ea903560fa41f3859f09ba2f2455a84fd1be606140c88e1a81372024a1d404b8d5a12aa024c15102022a140b687170136013402580491cca388c7cd82511d59026e0a8826b02022a140b687170476094404d8e651c8e3ab47cd829b1c4606446fc409b82a20b0c15f8251047609ac0808d59150a05b438b8027035a06bc1e984ab10524dac20185f10bfa026c1ec887d1c7639443dd8e42813705441358267150a04040b68717004e15542a1848f28423b6c04d8e511d7a0a6c704409b805206a40c887d115c206b40d5809b029a051c1f388070f4a27444ea851b0d8a061471847d1828a06a4578814d0fa11c5e2aa81ad0a8606bc0d58da71ada3bf4776841d0e2e31141358e4b040221f424784531372009401f8e01047609440c88e6d10aa3ad2622cda71ada3bf47768717083a15540d681a90a8606bc1238e4b040221f4247845315e22ed44dc8025007e083c700814b18891c5e0d681af08c61c5c769416d82a22a149f18d6d035e06b41ed816d040600941238e4b007e380463081911c51318630a8f2a98671be43b74a3f8df21b9a3ddc2030bb60ddc2a886310b921d1439f86e682db4f8c0b6427b9cd2398471d846304d62ed20b6ca8504f504060a88a85020235b43dd837b02da0dc42198def055208ec9a48e6c8f772a14080815102da0dec1b88eed0f760a946b681ab04a23ad40cd81951c0252dc71448559b7638a23ddca85020235b40b68f151b4e05443dd8ed3083236cca8b8dd88f7705440d681af0e2f21f470543e1887e371a13dcd6d1cf20542080c16d02a2009c2ed86cb020209ec6ba837b06e218246aa82a505221d2438b410186d20dec0808281004e1b2c2ed816d02a20f843dd844b224e18b4303823b1b1e39d47328db31b851eee0a8836906f6040414080270d96104c0d781ad10fa176c3a4862d0c0e094475684191d510f861b4837b02020a0401386cb02da0dc41f08413224e1cde152951687c306ac2258b5e8203009c0a883e10202046c0b6802707c2040442a87370d96176c1bd8371147e1eec1524a5594aa2ebc55981d7164129561e383cd1d8928fe0b680270d9605446db9517147d1cde25a873702a2334c1bd83710552009c3658a3f947e4d046f04a3f94720b0c52a4855889621524a4c24704a2390a42ac0270d96176c33885b90c5904060b68d43004e1b2c2ed8151035a) (q (ReplayFast.packedGroup 6 0x184778841b082a3c4476b940311db509406093be9003152c6d5803b040206b40d7887d004a0f6c76b84151de108b6116805f1ae23a54400874904a23ae2400c9651ae108b60d781ad0402152c6d5803b0459152e04c854b1bba20044818e70900323b46b8821d047e200475c88f905363814476819b1ae1240e032802691f3393c4768d71048e3a52476c54b1bba026402d80268a9723b46b88103093215542a1809909260dec1b481a911f2018477889031dae241c2a58289088e102a483c0611de206ac03c8b5f284a106c788490388c61054541807919a123e64768d71093215542a18099092606b40d481af12063b5c23189cb11f1240e04c837b035a0da40d481af04f621f447d89cb0512028c4a748f9939e2bf4012803303663812476c10301ae12642aa85430132124c1bd8369035201c4143812f0a9523ae222840a919f092c72748c180d20c9499b48878e923ae2106c20d264d21560d481ab105320a457181db154920a60f381d116a1200673882431e211f46a2883e88f532bf40ea8b628e6f248c4cf81e313c51c5e47d81e703a2245a300c06d2691167e3ec88008a97287c52080a31505146e5198a1f03aa29aa221c41b280102ae0d681a927a9026e2ed862c8093009c024809b020202aa0b6c1a9035622dc45e81d5119105462da85b7004904062f2803708862ada055c0490a3600cc01a81010156026c0a882491b1a37ac0b6836906f6012401a828102a206ac08a81b316be01ec2a5416daa0e44540b6454b82a206a450a82bf1435146e04d83e7009105b6124816d082e391a080c0490a3609ec080451b8156054410082032a0d04060558da7013601240a8802706f606b41b481a9035e0404363851b0b3e0a04725854b04d6380447580330049167e0d681a9035e00d40128907059223ca2a5d5071c96183c122818f1d6a45e4714451b8366380401983e7889a020a080c0ab0092054401381010a3602ac78a815106f60dc41548dd905260f9a28dc09b29fe01221f3c0ab1b4e01240a8837b06d24d2c10680350502392c1358b8a82033c54769837b035a0dc42a18551035e39b415282912a0e08e42f3803504323ad4012935905ea3c6427d8e0109be25ea055c09b00920544013837b06d20dc42ed86cb089e18b43018609041a0a9401a8daf050237841bd8371054a2e2c16182bf17fd026e01380ab0136183c08083e71dfa146c9ef43e7809202ac080809b0c1e054401393df07ce179c01a821904a60d4c75843e78202167c0a84101809202ac101827b0a961c5c080841b08423b2a080c7170a9602ac04d860f26960a340a88101023219e4024820304f608743008ecb07ce17dc0298dec8c0306bc0d680ab0406180401281510136204408081190aaa150c024827b091e118c09888ce8c0305442a586bf004e02ac024820304f6026c30793df0a36040408c91750c011c5e0a8854b004e02ac024820304f6026c30793df0a36204408081ad035e0f6c0128035006618045b0880b0f7209246e094091bd5180601a816c8a97009c05585550a860124101827b091e026c30793df0a360544080811906f606b41b481af1da6118c2a583db004a00d401982811c963804135895c8a9709ec76981ad035e3bb420a89cf19a22a0c03d80248a37183c318854b06e2146a080c0ab0136183c01386310a960dc49ef81011b4e146e36287a882030544055809b102236140868049040606b40d78101006a009409888d4820309246c6409b82020124055820302a206b40d7809b1dfa146c1ed8025006a167e12480848a37040404d8efd1e0a0124055820304f63b3c6d18151035a06a40d781ab1dd2105c6d98dd501e62d7c03d81f90049026e02480ab040606b40d7809b006a08b20fcc8ff124e07544d1409b82a2012405581010136080c13d837b06d20a042aa8543091e2efc0b6846303f105b676982491c89026e133809b0c02080c13d851b02da10846d3826b1c9505b6101827b0a3605b40fcd5091b1905b608c826b08c6392c728943f0095040602480ab040609ec0a8837b06e206bc0d5860926960aa40b680f303f2099ca2481010b3e146c4a686019b4609ac042451b8a36366a2cfc1ad035e01ec01282bf134507e61bd837101561824024934b0552080c0d681af035603cc0fc807b045b009411684a983ce268a001c463000508b60d488fe83f30dec1b880ab0c1201249a582a90a96080c9ef816d0a8609ec2ce81f9045910f60a794dc845b150c2a88743282e13ec29441f986d201240a8837b0352152c2a881ab0e52145c3a49431050229520b6c43d110d02ae2cf80aa820315542a585430aa2367c1358e4881570dec0808151004e0dc415180ab1bc2541c31893ea815705440b6837106f60a8c055836902020a0402481a903f216fc49e88ed04d6028c723897325d24da20fcc15101560404024827b045a104ca8385550a96150c2a8932d03f109ee0d681af07b200dc012422d82a205b41bd80ab06d2040414080490aaa152c2a18551091e541c116843d03f307e4732422daa0e15542a585430aa24cb413d81f9846239220b6c10109520542055c10102a212a41b8837b0b3e0a8c2aa816d06d2040414080ab0092054401385430e6e1f44247871708c620a4116826b176a01ec0fc422d823238ec1168dc10c02022414794129053) (ReplayFast.packedGroup 6 0xd6e06a868106b5372e978816885130dbc1444dc78cc21b726e1c2070e6137061a28994904f14eca514315904e11ba14bc315052d36de02d80809b5f06b416892e69b0303bc6c04dab8db60ffa41fc83f0c9d368e0a981590049367e22b8d549b2f16bca054d8f80d24d2a6c6c3451919362610f83452399353e4ba87231a9d36161ba83670601360607680249af3072c97981889aeb32540b88b4a87ff0ffc50e4a0186020c0c01f821693ff27fc50085c89ae319145e245678ac6159c580473185a20092396c7310e5935b60a980249ad30a946b482a89acb06f46b281be81c74bfc07183809abb0eac6ae4d6980ca4f7a6b2c039019d35860df81bd00724e7a6aec3a917dd35661698380976b2ed41834d5583964b6c03180f49aa700f41fd4d4f8b220f044ba81cb25b61c8403194229a9700740c444cb890a132a037c97500de0352175c2eb0701351e2c883c10f19350e34685c88e5b1cb42e449798aea25e2669c39f01920a1a630c3b9070121161cd8844988b15342464c418c8652ea5e9c5c9168a08941994bb586ea0a22375c6eb10a52d1638e87270b91203e167880e963f0e6c0de42118732084412d8282956f1a0c34385c8956b10549e24953889e254a221c10d08852a960d494f6950b0f74a674677801a19da3bec5e90ef929de1da94a694ab15fc97748438be6210a2a5c04d0a9510f61c8843c8eff0ecc3bf4973873a25ca433c06b10cd14c62b08530943b00bc5a245158c1a145250bc05d274928561ca94aa909b0e7ca3048458aea51e20c5c3db0315015e02b884c8cff1a842fe82930c5e19fa420c1a910891b860d5884085df0bbc37044f98bd213e24eac043210927462249424912f01b444b49bb80864cc24d7c40b10ee0a024c5c1bf29ea033a4bcc1bd037e022c98d477f8b0a1dfa3fac58907761e223bec3f30af253a2299c68901a90c5696b87810efa14cc18a87f492eb16441e0878892e71c0c3b6496fa5b62d7a4b5c2a50552022ca2d49658af206fa335c66b0db925761df86890f0d256638f93fa86b70f042c880d50f121a149fd431f8782510a18ec31f06b60c7233ec62f0cf91b8609d86e089f3010427c48438b9a210a4a9c609259e12ec316494f80ba4ce243ec1ad035e21f24a6c29511f113de240866c831b018c0c6416d89ee05b24a4c0c10cd9248e1498c1c920f0f244d74903987e310c3c78c4091f30c5c5f548e98bb61762467c01b2719221e0a7814d142d21f6100803b004920062e883e8885b10b4240840a8f5f0d4c0c3427f807609fa2aad3890de902ae02080aa87ff1ebc1ff427f8bce09fc10b4543924e075447f44f7835206ac27b891903d623a227bc1d303be23ca220c29502eb05d4598443189be305a1bbc703060d09ee0b0830682a306b40d7815080df182c348402780de3c04013827b08963c4213dc02700de3c0413d844d1ae109ee12a8e9480f317ac8f94027804e002c03c8ed71b1209ec73883771bba019c02d843086ef09ec7388d8900f23b5c013800b06ee38b402e806b086335c4778841f1e224f5c21888890bbe240a1f0c74906050dde06b827b1ce201e476b8027001601bc780837b06d20dc40d583771ae2021c0948e9505460a1c1479085038a540458f437791f209ee6c480791dae009c005806f1e0201b402f8ef11ae2107c788844106f60da474a8287048e500c727407983562d7c03c8d7108323bc4013801b0016150c47c4079804e002c1bd836900c2017477884171e2201e4a01828700de09ec780407980f238b213dc129277d01e60d6836903520ddc0c78e0502c2057c27b87490601009e03c8026828f17a41f0407984f63c440378f0106f606b41b481a9035e06ac03c81291ae22d7c2128ed710fa00f4241814680f309ec788806f1e0206ac2aa8ed700f200c46b8842516bd01e613d8f1110023bc41ed81ad035e150c0128e71040201e2400c27b1e2206ac4008b5e8aab00f42aa480180de3c0420f84171ae23b5c018855589064e4a2a5c419080510c611a8e4e84f701bc780827b1ae24cbc77881ad035e012474a84411dae10644dd89bf004a091c01d8e4e84f7009c116c129041b00c40404079846e393a037c801045a01bc72781ab1d2a01e45af844904923c4203cc0791bba08347788801045a01bc727836906ee06ac20d8f112792222479383071c0a0b9459f898b038a09ec02e8e2c841b08b42a58dab007a200421880610419150e0d681af040601b4012422d80de393c2a58dab093215542a1848d1d2a08b44a9480180de393c6b8824f1e22221c03788ce845b0dec1b481a9035e00c40a3c28301a501e674a806f1c9e152c6d5849906f60da414180790246254a03cc5550352150c0d780d1019600f4246406f8a9636ac24c8555035a150c0d7803b045a39c4037887d091a4e4c74a8147024601e20a3c54b1b5606bc01d81ad00de3a541008025045a39c41bd83711bba0a8c0a3406f80de38b44918e9480df241c400822d1ce20dec1b8816b1292377474a82a3021a01bc9be49499d2a016c6b8822d047639c2491c22d1ce2017403cc23b1ae101be1bd837101ae0a3c03782a300f2301a483c0611ae208b447cce7104763a52400c54b1b5600ec209880111f235c421384231e223b5c44493d70bc2240e1b483770e920c0c10c48f99002104c2a58dab0076))))) (q (q (q (ReplayFast.packedGroup 6 0x508e27983029b0b13e46c2542180d6103a55ec6150b91122e2458abca82b093c11a91e6a8273f2c20b8fcca817482c20c9214a81348f420c9246976b2ed41fa54058eca22541d687ff079d50067e08fbb082e3ef29ffc01d001e033a9fdc13d02c14e76100939c9c4715ec3b942eb9ca20bac7498d5b1c3f090c72d44d39c46387a0abc4d302ad31860d58c609c47388c12882551d6d3e9e7248fa6a73b08141414a2ba73a0b1c51553eb8bce19d29f2d00f09212e965d283e317554f8e20583f30f5617a418253d78bba178418053318bbe0fe25dac0431769412e7a28fb902323f3a08bd3312096045c0908f429c9339249eb823d04a63ea29ebce491f5e08e47e853d58736370c18183010402368a168c0bb0049055e1688156a79f179ca224a2b94560afc9ce44ef89de51c29e2c2b51ca14f0e0ee81f503d22a826a9c5e507e52af62f28d5287130e241c3838b15794676030917b806a0202178c0351b6d0bae17882ea9cc345ec9df919d046e093c73053bfa2f6095c1208e60a33b3e5c1219172a2f745ec8ce8233049639828ced1d7046a3f428bdd19d22f608fc7ce53af8b2607d43b881e914352ed61cc803d00822ed28e8c37506ce0c1a7d3d3af239a474412b8fa6a75f4ebc7e082411f714ebe121823f23f928e62dd84da8e0b28e43824b89873606a4398d2ff0e620e02382c70517120b045254a39858e28e24b2c0bf12c94e7659082c114614e4e4908911290624da9c6c593273207740fa8a3094730ad415f8a389a9700546a54705856e0abc51d46fb8aea21322b9c6fb0e090a762b9829ca6fb5364a3394a8a6df2754a5993b709214da61058c3ca6934edca2c81b8a687176c2f1874a9aeb3aa46ba432b80c606120c6c32b070103c6078818ca1ab3ee40cd90d49b970f040d4875507464bfc6e5534187823804372c2ab03110cae19586e4a6671abc7fc5331a0963d2c08a8fbea65f24140f589aa9d0700347415325801a002c0795321806a01f2078c01d002e03c298fc207004200640c2833a8cd319a498bc6ff0ed91b9609f86e505b54c2e78c82de90a321443bf52e5a5ca4db2974c5311a213cae11b8ff69d7b052c79549bba46252cc9db89bb28b23af2973c29523a94b2e1c282e68fc70e2c3b247678fc61d9a793c61126dd367e2a38d9e9ae3053ca6d4d398b5e3c9a1b0c259071a0d82669c66519a5341e22694188ecf0e443b34d058b764f3a3ebc00d003a059216fd4c529ea0592139c7d706c20b7c1394bdf97be341c5f086471a712f7e5ef86431ae12f7e6828bde8cd70e843354c33874230ca953c3a1070147ce0a08556a393179c33651bd803a005c07a51758e461e3218dc3430635445616b833289b31364373478387661e0c3888173273942161de85bf0b8a1a3c74e4f9b8dda15840a794928f0716143c14f2b829e2c32793c5b10d2d3a867508a029e3b03e49304f198ae651ca78acd23183619ec68f4f1182e63c02784c6610ed53c161d483ad192d199e2bb86669d9f0d9c76746678cce1b7637f876a84f315dc36e876f0cae199c13c47018c0e172214ec7010ed506061dc818081230a740484f0187661c449ce877e9dfb0a0c01d8ef18bc20862776c2d709a31bec2684ee98bc20a12772c03302bd3b7e02191bc86830d0461a834b18e50d061a0834518791c1638285c88def0a1c14186f3807650b22d1c6f70b461bca6a1c68b1a8538267658e09019d0c7e0be831e9db7183c3474ed7870e09d2769c00b02c12f4e9b08bd29d9f0aa41528065271d3b2e00a800b019d3b16738876c9d7b15c424a854d09f53ae62379465290536366c6834918e53ad66bd875d1ae534163248d049d63098405a94409d5b1e4c5f14ea982e605bc5bd4ea580d20a9a750c9ab0f26281274ec20504060a9273ad1ff230609c48224bd385fe39d410b466f8bce19ba3c1c7110f051c1e16787070dfa2f4a74cc17d02f2009274ace8d00d20a8a6acc7571ab13a3615482a31d13183c9ef4e85873a51d2741c00b01e9024604892a69b9715ec0d494a91b9618c406a4d6d908a0e6c0d48579108219dc6b68b1e8e530ee43944e818b0a1c443bf84cd02e6140273cc3bb296139d617f85eb060531861678c609ce30c042f38a009cdb00cc0b04297876a1f7414b41818b1e06040e74e69849a4742732c5e30bba1b32730cfa91f2609347d74e5d8d0a1e1a238c4a3057a0ed433d84709ca339448c5948b1f8139467288243049e45c242dc86310b5396602d805f0545372e3a9897501aa16443058dca9cab0b1c15b8bfc9ca73f248ea8235232939467ca82371f4d37ce1cc820f1be5393e2de85c30d1d392e00a93369c93094412a823b23ad391e20b8fe89c8b3f1c7e4875d1f85390e0e5806325b538ee1cc8159018606e2718c07d1c5200cc0dc4e2d91264b5c3bf4e29806201f2711ce1f1abe094c6b74e1f9ab63a0c12b8e929c3701740c14ded9bda3eda708cec71e46095c6c142ed85da0e02705c05d03111fbe3f7831c9c13003c0c44e05844a0a92700c72312e937f62c28a769beb0ef497342118cbe08426f9c0c305011ca63948181066937be00593369bdb3e9411b900a9bd705cc388831c82ff05fc0e4435f8b2203544ba81cb25b619e4386816b01ae0d7a6f0c70329b137761ce8dc69bb3198c4b94dd58c0617226e7c6650509) (ReplayFast.packedGroup 6 0xa547498e9b0bc23752189c37306fa0a8c3c18e93032e0c4a3c1c3730a92073c2a0836b037e2a7411c83131b5221940d982f51c050c4e3aa83730a92073c59b87590eae0de42a782010bc21724302833b0a2e2cb4599844106261e0a5f6c54106d606fc1b9837d054615240e78dd31cce38946d08e8b051e071454e81b3032e08f46fd8eaf05363bba47cc33b11f23be24a6c37306f20cec2a481cf129a385411c8e1c929b25346e282391b9925364a68e5f1cfa39dc27f831105262fb24a6c44104723afa432ce6f04723ada30dc0350826020a308ced5082a3bfa2aac37d06d6084c10c85e7050d01e620980792082253203cc6110e0201e476a842d8e0208042f686eb207101e63088413084e186c30e8257048601e49e58e6280f30f6c1fe87590aa60dfc2a485410402010c4ea85ed1dbe1f44205900f04ce1bac79382dd0c1a116c26e842d1cbe39f473b8079280e39ec43286db0aa9193e317869b0c9d253610086111ac617b449fc6eb1aae1c0482d8d6e8c230f6c3ac837d0aa61d5c1bf854906e615041bc8201127e109430886eb1e4e1724306905500d6019c0308d5106760ab46a48d571afe25346bb5055927e109410086110dd6104c210905520bb355c82dc23d1ab5415610083db0dd60df42a983790a9e00d48ce82170672505c0a18025015e025c09390479d1e08f47354611927e109420983308b5b3acc1208e6a866317ac2f385af0ba20f441b98379266a5074023806b00da01846a88d571ae635ec6a485f9203a35dc31782950b5a35fc3a083310c2116b60fd86db062e16b43e98220a0873ad46c1493f8e0224fc6b7841320830184a344f4f86fa154c1bc854f024e04a404b8025282e0ce40a1470184021784380493f8846104c77f893f23363d3ca0d90399cde08ec7494f4f8e820dcc1bc93cb067524fe209919b1d6e0dcc1bc893f157b08fc73746118eae1d543088f4e927f506c49f88968dd71d643ab83db1579192e11586eb0c95144628890388c8319040008852a07f1c44659503da01e13d4a11503b8d7e1a9474d50398eae1d54309832f0e6940de01f925ca067105c50e44f78eb21d4c34c86bf0d6635ac27b8d72a05b174421293eea037010c1be836b203540ae75186db1d3d40763ac837d06e61d54306943305461a5a80dd06d17260a1a380c7590eae0f6c3804f55a846403a7a8c46907d110b67358e631cce10b47394f4f8a1a1cd27a4c41f084a3b3279dc31709fe3cea7a3cee70832360a7a0cd7f1df210647714f3f9aae399c20c8e629e770a445f64da7a7862aa655481db03a22ba2554cb5703ce2aa26c9c50f289528f651e841b08423b3251eceeb082e3b423e8c7590eae08041ec85ed0b911b667778ed5083235ba150c5d10b9e3b82082c4610baa1f442574081897a12dc26186c901a2041404080871e99020608284c3096e034436384bd01020a8436c8a3d1e7650cc7a484171e8e102c1248f3e947b3d3c7aa8a3d1e92105c7a3840b0b36051c79f8f510ed609b4084901c947b4f2c7a046d98542041426184b701a2020425e947314d20afc51e42a1898612dc068810501021b1c25e91bb05421b640688da7047a016c0688d9322f640b26d3c05b210e369a36cc2a1097a130c25b80d1020a020436c91bb1b4e102c124823d2059369e6d38417047a40f280cc52307e91b6626184b701a21b626c9cd932081369e11e903e8db31b6411e901a8db3130c25e823d1b4e410a150c4bd2376130c25b80d1020a02041508a790db2092480c90391b4f0f340848a689b37014c9884d9384da2eda36ccd93082e1b626c9ca79049240d253cc05f22f51b669678035006e092481940819e8612f426184b701010a8602f82a122d9020604086d92832408c9ab818f20551b6602e805b28e902068dd90491b26365420b9047006e16642cd808107ea005427391ab0aad041626184b701a21b2408286d9209a090c81d46d9898612dc06886c90d8e12f46cd8a79083e1b626cdc4c3096e034436486c7097a415481b860d236e102400a800b2356366c6d48da70b3614226cdc4250b3614641fa8d9d1b36142281bd03720bd415626184bd14f3046c53c4105898612dc06886c90d8e12f49e58104a06f418483284c3096e12f42cd811b079a29a4212905b0816051c81a90630ed609b480ec75d14851b66833906b083241740a3840b0b3641a481b876b0eba09b408d8a42820b183c408947920d6419c80e904d20be04141238251206e415420586d920ba41a420c875d223a29faa3cc25504ae41148249179083e51d62cc81c916bd51ce07e84b701a23d0c0848f3b0d923d344088f41847a3d02a38c1cb16bd519e1ce856d28e95196226822c8de70bdc379546180ba505aa2dc0bf092137066e089aa90bf08cc8ea484f88d200b442f884ea8ab1e74a28c78f196551161e081ca989733bc4b98c4aa887082c1a79182a8833e943ae8fa09da7005c7694f11859a3c42a1fc66105391e1e1df8786a8174dbc10580848c0f181c20446578cae1152439c5310dda21ca33bd40b084a107c903444380a6110a334c1a90ced159e1d0866889b315742b342d985b2136228ac06b0a2925ae74e896a9037018c40d543b87662fa28f3c2490462479aa1cc50f28412fce1d683ab07522fcaa1bc3011e5a0bfaa16c3630669509600a800b01a5)) (q (ReplayFast.packedGroup 6 0x1e416e82f51096270c506844d10d31ddc6c1484b80f221a23c1c07905ba1e0c17a884b10d31a9c6f88e871b563a7a425c755141a090c3bb835327be39fa3c1c1750f051f2e009821905ba01e476a8f1b0db60ffc70182f507cf0f9c269478380e2134a2ecc1750bce17643c1869b0d3a3c8a3c1c1751e261a8c79745d982ea17ac2f385b50b9617fc03c836b0a8208042ec8f131db23ca430f885910ae20249b5903300ae4d1c7038e2f1bbe00fc09c8063004a022c6d6802d07d613740df93608bb305d42f585cb0bfe0f4c03c862f0bb23b54770861f0db6216442b885326d607ec4e080571cc61134710917909a517660ba85eb0e1a12641fe80790a92153c2ec851702d61c343a987550a42147428f874b19da33ac6718ce7067a45e43bc87770ac2165c73f8f231e6e212c12184df0f96068a2ecc5eb0b9605d403c85d91e361c3c3bb8f228e1f1d4c3aa8d3f0cfb1d7479145d98c5e17fc1e987550c3e215c9b5886900ae4d1c2ec87a70db638d46f280630f061c3c676867d089a0a346bd934b1423090c73d478399ca2f242268d7a8bb317fc30f885726d60014988444191460fa20bac44b02ea11042ec85e110ca01e41be83730ea61d543c1873d224e0a945088a4d181e303460582cb0f1e3a9a508c755142228d60398a80942319ec53e82b71d461ddc50847838c421e0a508ce7f04763a9a3c1c5e100f21d643ab82010b9201cc46645d982ea1784432844100f2080474d87590eae046c466823b0b92182473b44418bc221940ba8441024a1764304878311f33a6c11d8e768f0701e43aa88f90d961e0c4a6cce10cf6337247cc44100f204941be855306d615043a98495050e1e0c66f8cd1176e0abc3248e968bb317843ac837d0eae0dac10085c90bb2004c14382168f07110403c8b5f01d6301a220c0790a920dcc4b7417580f215241b98175089e1104312c12712dd11060ba844f010d05d60ba86cb0896356c2f0807906fa0dcc3a9875510ca449c6bb8d57054a0a446078c0b181a1e3c6c14175888205d46b94441889e5124043821386fa0dac22041759ac617543a181750e7a35fa0bacd7b1ac6178403c86db02ea353401f8ef105ba084a1f0c6250b91084e3aa8d831d6a112c62588650eee35da0bacd7b143a137c406938920861bba03cc41300f205d410985e107c2102c39e8f410f06248c43288f91e8e28446bb8a231ae625343a18d7a94471d643a986cb0cd925363bb894c942305d420983e108161e0c109807912463d1c47c85e110ca1cf47a087590ea6106476e877714223b84511866d1db2253634e894c94471a64365894d1db128463a18212929b1d4c3aa875d0c4234fa491c923083a106476849239ad610546b148f982ea104c1f0840b0f06084c2f08f470e921d0c10087570eb217243a985d911f2356c6af8eb5079226ca3c1c17508260f8420580790426178439e8f410eb21d5c3a987550402359c76684231dd6219477a8efb0eee1e0c30485c90e8617645088ef70eba3bca3c1c17508260f8420580790426359c79f8749047e3aba1f0c2130f063b7c209900f11120f823c1c2130bc205d403c8413091a1cf47a088650f06359c77a8e8b02361d5477d86ab0eee0f3466684bb14e91e0e2098213091a05d403c8923096e1e0a491c413042612340ba80790c3612ec3c1d1270e923cfc3c188f988323a1c1288eaa90cb180c96147839ab608e46af448d8aa61504247827f09190f861b583790e120f82109c21302ea01e420986d91ade403c27a819b1c051dc67a48d67082e358a30dc36b0a920dcc2a08201062606f496a81bf108202d49a4821702a616d40128e430c234e349cc8a6f03b628d2189c771275e29bc0f38a22842701e40ba93770426107c20b8d630f0635aa109c07902ea4ddc6b38eeb084a1e0c766417580f2104c1be836b006a05d477882131dbe08642f383131dde28f4043844182520a1a189c1751dbe00d4778807908260c4c2aa8129010d0c4e51e861082eb186c02d80790626017402f837d06e60de41518441147a05d46e98e671c4a3a2c777828f0e7a23e20bac61b00f20c4c2208a3d00ba017c02d801b0eb21d5c10086110bc21724310817488830c4c30d8079082627543e8840b010e0dcc1be805b00be0a8c02e836b0eaa51fc07c81751dd6374c7338e8b08823bd20bac37306fa0a8c3aa80f910ca05d470a8e191c4e36fc71984418d5a0a3c60e41758a920dcc1be82a30eaa03e40e783790a9e05d47498dc91cb63a6c302833b0a2e11020bac75501f205d47358dc51cee1ab449141758a921d5407c8373039e05d46eb8de30e7f1ab41488c1c82eb1d5407c854906e60de42a7828f0e7e3c5c302833b0a2e05d239fc28f0a92153c5988c1d047205c43568eb318323bfc39f851690cb106c82343138c36016c02e805f00f2104c1be836b010e04a45f68313082e21944ea8101050d2196731823d1d0d1e0e80d89d4862701e430d805b00be0174209808702522fb41b9837d0546006c3ac87570a92153c10083131c5638642f085c90c0a180c28b874912990c4e5f683730a92073c3ac87570a9e08041898e6f1b8a17842e486050a2e44a473e431397da0dcc1be82a30eb21d5c2a483790a9e08041898ddb1b9217842e486050c060cec28b8de71e76378a189c7590eae08040e28313051e) (q (ReplayFast.packedGroup 6 0x3a5a086c175091a01e43ac87570ea61d5410082a11daa17840868ed90cda1b1476e8ee70802172430286231dc61ddc670410d85423b540ba8ed10eb21d5408686990d3e385c76e410d902e3b742fe8175021a0a8476a85e11da2123403c87590eae08043e287cb08ca21bc6ce88190806011c026880c902f043431f82a11daa17843ac837d0eae0dac10086030b92004c10b828705423b542f087570eb2180c4088e63119e3a1c11d880d9ac61fde09193208f970a8476a85e100f2080474387cb0be2180c3048edd1cc618bc9f947cb8eb21d5c2e489bf0c5627b23e2ccf519a2273c31185c8821b0a8476a85e102ea3b4403c82011ba21f1440a810d1d0d1f1602987590eae1d5402c8403268e398c2f88edd270a19fe34784018c5626fa086c10d0eb21d5c3a987550f6e21ac256867f1dba180c2e489f313ea1e4477342a182ea3b4403c85f7080237446cd881910ba3a1c03c825304aa1afc7558d6326b20a8430f44018bee05d476880791d0e094c12a823d0d7e3aac6b18e63006a016c9ac887b05423b8c30f885726d6100402b84fd1c4241fc387c325111917fe3ac87570ea6080413f85e71b521724311866c8bb31d643ab8753040217842e486050c4619b407045d78ba2175c78d45cb805a3d42288c46108c6381c13f8d8a87cf35cc12a8e9685e304a40df417585e211342e5817509a50bc62ec85ff0dd2172c178817507ce1d2c03c854906e6095c12094710a221c3c6ab43e786e601e42a48ec328e2144438783e68bff172c17881751d6e3c7c2d28d6f0bfe144455e45ff8b4a35bc75b81991c55176617881750bb23c6c39c8f1e8bb3172c2ec85cb05e217fc39c8ec28bff095c2d287391afd176676082531d3d172e17887470b961d0479a45cb8e8e0bc40ba80790e823c7c77185f7054216946bf8f390bb2187c42c880920664fbc70684dd206e172a2ecc6bd1d45172e2d28d7f032a38da2d5c6af1e711106357861e85e316ac2ec82f10d3217fc0ba83d300f21d1c226884b088235bc6bd85d10c3e216442b880926d640cc02b8d4d1aa2520481b84dd1381110617885d90b56212c25e84c10bfe05d403c84412902172c3e28a1110b2215c404936b27de015c26e903704aa38623e2c7470bfe1c341fe80790a920dcc2a78f1b0db61f2c28b8e2b00ae13fc40b87f70e2a072c9c68ea888830bc42ec85ab10961d1c2ff817500f21f1478d8e030bae1b6c50e84df100e20349b5938900ae2f2471584fd07fe1bbc79182dd0eba3c4c2f38441043239bc007800b064a06223e2c04d0bfe01e42e887c51421212e22681751daa358c12a8e868f97149481b45ab8bb20bc434c85ff02ea01e42a0854f0e8e16ac76a8ee10542187c36d885910ae21e49b580571c421f2c26e84fb0dde52042f38ed90eba3b9a3e5c70f1ac640dc0cd8df68b571d1c2ff80790f961c3c42585d10b56137481b89c31af6284442b936b1419284634c80790c3d28362ff854a9387174434c85ff09be187c42b936b0a9635322d5c84b0ba21a643e5870f0e8e17fc1e980790a82153c4e0948109f616ac6bd8d4d114628722d5d3ef138616ac40349c180f216bc2f391790c8228446bd46418ba21b6c30f8859101221e481683eb07ca1bbc3208d72909705d43e5870f0e8e17fc03c85410a9e3c6c6b785d70db6212c403880d26d64e245e484fd1382270c27d94810bce3c4c791875d0ddd270e2948073098629ea4e0c4dd09be40dc701484b8bae01e450e93ef1c06137481b47cb80f215241b994708cdf4f3402b45d982ea134c2d2c0790a920dcc22685a487cf0f9c72f45a58e1e51c21f3c2431abd0bc61f381750bb20bc478b8e9302ea3b542d28f130eb21d543378edb1cdd19be0ba86b700f21d4c11d82391ade3adc226874719d61d7478d45a580f21d643a9827f0bce19b43378da91d26116c133802d0b4a0fa440584410f7239bc32e88111bb5169603c85d71e361d1c75b85a51c561c3c26944419d2601e4403936b00ae08ec715870f1add0bc62ec83e70bfe01e43ac875305e23b742e887cb1e4a09fc2f3866d1b623a6c22d802d0d7a11023e5c5d10bfe01e4357861f10ae4dac02b8e330e1e35dc12a8e9a8f07377c76c80530ba24eb2178c5ff00f21d643aa80f90d1e183c3c1885705e2398c2e8861f0d7a396a178c37d06e608f41218d5b0546113409382f08f0701e49b580570f0608f41218d5b0e1e38623c1ce150e1e355c12a8e5a8e1f00d422683388bb30f9c0ba87590eaa3c8c7998ea70d1e183c11e8e7e87cf17643c1817507ce16bc2ec85ff0e1a01e43a987550f960a843a5861f10b22024a40870f1e6e3b9c8198e0e8f970ff40ba83e70b5e176438686790c2e17fc03c87590ea60bf43a387cb1dce383c2e8802f0c3e216442b880926d60fa402b845b1c7219b40348f2f08d236f4a328e108f9701e43a987550e1f1ddc6768d3f0a4e34ec3cf8ccc8bb305d41f385af00f21d643a987551e461ddc2ec8f1b0e1e3c4c13f866d1b523a4c3558ced089a12d46b7811115311c3e3bb869d0e1d176679187770e8e3adc79187551d261aac1e48ccc87cf05d403c87590eae1d5410085d90b920f9c3a387cb1e461ddc4e4844d09a51f2e3a3817500f2134c22689c30f071a9c3518ea687cf08043ab87590b92004c10c88cf02ea1f2c3c183e70eaa) (ReplayFast.packedGroup 6 0x5d603c854906e605d472d82430206356a0bac0790a920dcc11e82551aae040e21b86252339015e21993ca808f000c1008eeb0e023bfc0238f030bce1bac8234047808e000c77587011dfe040c785805704ce3b442e88d4100f21d340ba8e6b283601b418583271e1a1b6c2fa81fd1e0e3a3c359861f10ae4ff438a84fd285610ec12a8d6a83fb17d436d85d107a218bc34d88432772216442b877b0ef208ac404885327fa193c32681fd000207fc38a845f08ce1d7c14f83ea82eb000c77587011dfe08f4747410380063bac3808eff040217ac37587470b59015e0018eeb0e023bfc246807900ae36940868f0302061442086c7590ea64faa081ced10ba2172c40488590e823c3478785f50881015e0018eeb0e023bfc768807904fe00ec9db8f03042e0b742f58f0b008e0bd46ff80050d5e3c3a023c0031dd61c042888efe800b174450e83ff1012169c8d4400380f205d4086800302063bfc2fb85d108623c2c0238f03000a015c6d293b70a220bd46ff90331012216474786b30c3d015e0ba848d021a000c0818eff08623c2c02380051e0617dc03c805728b20bd4288ceb304a63a3a02bc5d10b96202442c84691e1615043a9854f1bfe13ec26f8bc119fe191430f404780f209fc2f38e8f04aa094c11e8d6b1d6639ac01a87fb2902155478680471bfd0016133810d02ea000c0818eff0ba201e478185111e0e18bc34d80051b4a11a441f85ca800b000c0ba8f0302063bfc2888f070d3618bc08684311e1617442fb83d300f2080401d8e8f0da20954129823d1ad63acc735805f0ff63c3436d884310b2215c404885326d6287400288b3080a015c9a38dff09fa389c6eb881b00f9144600181751e0604340818eff0ba217dc03c8e8f04aa094c11e86b31ad63acc73587fb0c1e3c348bc866f1c4d10c62188e8e8887095c6b5443184aa094c6b593591d65040e3a18175000601e424685e102060f847838e8f04fe36946d98dd70eb21d4c3368757040210c4304806527be1724009821906a63c3c2888e8e8863000c0ba8f0b091a178408183e11e0e3c3c747863f021a01e41be83730a821d542a78e6b054a0a4411c8eb3053637fc27d84df184a30244bd87770bb1040e2f08003021a05d43ac837d0eae0dcc2a0854f0402040c78384430b9218247358e8f054a0a4411d82391ad63acc9ac829b1e1637fc27d84308887000c0ba8f0f000605d478181031e0e3a3c350801328060df41b5828708861b4c4838eb28207000c0ba8f030bc201e43ac837d0eae0dac10086030b92004ca0181031d1e0a1c78784430a233acc1e4862b1335110e001810d02ea15043a9854f05361bcc6ff84fb1e16137c3ae89fa82071d6430187550d1d000e03c87590eae1d54100800302061784301867f0b910f863ac87530d8a19b2081c10d0206118423183e11e2609fc6d443e18006043408184630eb21d5c3a9875507c2144413f85e71b2a175c6c393851b7a110c4f9879113e91446001810d0206118c1f085f708c2144434c80790f0514460ba848d005e3c4c1f084ae8207000c0ba848d07fa01e43a98103005e144478984af1d26204435c8e6f1a16335411c84531d6e4d6433e8f1a8a2305d4081848d19ea040c0ba848d005e1ac435d8f2e895f1d641be83730eaa1a3c07c860f0545040e001810d00f21a64081851104fe36a42578d8707c320442eb87cb1cb609541f08d568f97090c11e83e11ab5175e6ca823d1b2114460ba86d6895f17442fb93cd1b35040e0ba86d7021a1a64081802d000601e42f385a11d263c8c08c84af1bb6204473744af821a05d424680790a821d4c3aa854f047608e46b78eb726b252042eb8f1b09f6380c1f484df1016340467f87b70f2212ba081c05302062ad2150cddb1b9208f46e24003821a05d424680790eb21d4c100800305421a642888f2504fe179c33a8db108c61f2c78b85a18bee16823e5c7570e7e1884438473f8c5626e2288c10d08c218fc1508175091a1b4434c80790eb21d5c10085e10f890f8602d87f68543000c0ba810d091a01e43ac8757040200bc792846105423c5c2f08e9b0d7227641f08cd4854304340018175091a00bc79284610d6233d2001c175021a123439f8003080200bc78986a519ea05d4246810d07fa1cfc0018079080200bc78986a519ba114c2318dad0a2216bc1be83730542017c9a582a90bff048c7144511821a118c0ba848d005e36b42a0854f1d2e094c75d94810de613ec2888f2909be344a017c7590ea64722001c175091a04341fe873f00f21d643ab85410ea6153c10086990f9609fc2f3867504ce000c0178871137e273c22984631b2a094c6cc948126b213ec2888db509be277a017c10d04fe05d424687590ea6179c33a8267000601e42de802f08c636541298255047a36646a28d9129024d6401a86130a2236d410c8db9008f0b746d5402f821a09fc0ba848d0eb21d4c2f3867504ce000c2e883fd00f23344229802f07d2202402340039b523a4c08c8002805f179c13f802f005a362c2ff8d952902094c6cc4047806a17f403c88131056100c255804701fa01f23e5c175091a0434366873f80f21d643ab82010bc21cfc2e489bf139e118431587590ea619b44f686ad1d2d1cfe2f087590ea61824310866d08020a861be8373054a0a82200c4610d3e33d2150ce730e7e)))) (q (q (ReplayFast.packedGroup 6 0x35bc3018d76800b00bc02586bf0d5a23e400080050fa1012e01780010fa23b7c02580571d25012e3018e9b0d523a9a017c0010fa201e4017814300da012c7498e5b00b220543db81750955012e03c80010fa200bc0a1804b000b180c00240478cca011c205404b80da013400087d10be201e411d8e6f1cee100c40a87b7009605d622d88ea82870df41b98d5b1aae35bc30182a51aee0a4460386231839043602b8ede80db000c08f81131d2e09fc6ca402f8c32000476f805720b9000e001802f00da35bc6ad8143005e000c0368d6f0d62000431f84990fa217b41ec87590eae1d549c286130da235dc6bf88691a4d01b600089d50c7e0df41b5828700f201b41b98549088e25ba036c0010086016c109402f8002275431f837d06d60a1c00187d10be201e430c87010c061824017806d089223b2036cd671ab635dc6ab862f05224fdc02c402f8d721a7c74986031d35000e03680010fa23b7c0018445005e183c02b406d80021f44017860f0006111481c405780e20df41bf837309a6095417540478a4a4ef2017c001000610bc24c844500e218fc3e885f113aa01e41be836b050e1b4401786b904aa08ec737861309a61bcc7778f1b1e2e3c7c1e9804d0ba618bc36d840313d2523a017c0010006111424c863f0da227541be836b050e10bc03887d10be23b7c03c837f06e63a2c74d8e9307a60134317869f0b9a100c4f484d305d6204c37986132056214a001c001201e148c00085530c7e126420589d50a82124c060861a8003000c000861500da507c9e540018002000c380829f2071001611d8e6e8007000c023800100063b3401580050932123403c82010bc200bc77985d508c20fa4405886300ae099c0ba8ef5021a1ad477d41758d3e501a02bc0031d9a00140178ef308c2000401580790baa0fa440385e107a21d643ab820128ae500c00985c90c120cc47338ef7047e0bdc7574001800a1264246800300f21d643ab8201000217843808ecd00ae00bc77984610f8904363ac87570c06172439f89d8805f000c3808ecd0bc2001424c848d00f21d643ab8755040209fc01783e11b423bd42318efb0e7e1724302862312c23be202bc00300021c0474580050932123434c86b9005e3bca000c0010006011e7778e8b064e000c0028ecd1dde011c7798499091a015c77a86d10801015e00180051dde011c24c88110dae12ba023c0031d9a17440028499091a01e413f802f021a3684745869904ce00b42318b61101620243dc88590cba374c19388111dea17cc30f40018402000402380571ae6179c375905c828708f46ab4057806a01e42a4837308760ce4a38404780020f6c0028499091a01e43ac837d0eae0dcc1008f131daa35bc13f85e71b521bac2e48e9308c639bc3068f17054a0a4421d8c048003000401a907a8003011c1ed800500f21d643ab82011ade35dc6b185cd0d6218341e884610b9217ac6bd80572116216442b880927fa4d941f280010c9616a482e860d283601b4185841109fa143438a8d7e80af35bc2fc85f51aae35fc036887b09a5011e0238d5b000a011c6b1846107a235bc2f985cd0d3e19e431f83db0932123403c837d06e61d4c1bc854f03fe213c3688c151a8a342c10c82a50076134c03391b510f625ac3a381431afe35ec17a86410dda3142023c0050d3e19e431f8499091a01e401a805702ea1b4402381fc843319e41be83730552180460a8293054107f6030869f0cf20df41b981fd04260aa4300823d1cc5084e091807c83fb18fc1be836b050e3674232826f178d011e230804682eb001434f86790c7e12642468e870da2118467a41039086216c3274057800a1a7c31f8ed508c219e40028499091a01e4368804788763352002c003008e001431f805702ea07f477781031add07f62f087011ace113ca2488650426086477a417580ae011c002800300f21d643ab85410ea6153c10081751d9a3bbc1e885d50bc207f414d87471bf613ec77b8a1d09be201c19885c913f61d7477d43318be2180c30286091dea3be4733862f0db607ec3d341fd80063abc00182511d1505d602380790a920dcc219919b28e1015e0ba804700ae000c0fe85a51acd07f608181fd1aed015e001822b008e015c14fc2551c3d05d6023817506620a7c6ad80571c3d0cc60018e8a853f000c0818e8a843300d433c807906fa0dcc53c8db71cce374c1568295180d040e03c854906e6040a0bac04702ea086401a8061086e020a10cc21904aa358a10cc04702ea17cc002869b0b9a01e4427821904aa35143798d7b114601e450e8d4d290210cc19842198c32134a0ffc28d052218046ab41758006001403c85cd1d9a213c6d0823d04aa399c6b3805f28c90016001807902ea3b3477985e71d1607fc777829f1ace00d410c82dd07ce3bd435382531d5e4d6417a8ef7000a37ea1f3c29f1ace4f3c133827f1b4200b40ff8eef1d1601e4363802f08b6200440587b90cba374c4088327847a399a14fc1ff1dde08ae12a8e8a83ff3a2c13f8da10bce1d643ab820114461b2c0ff8d67022208ec7338609224e172425a88d483ff3a2c03c837d06e600d4227895310ca399c77a82a50522302c3558efa82eb08041ed870102ea3c4c2f386eb1d2639bc11d8d6f006a018421b8f4f233907f621993cb203905d610081750dd6179c9e5843707cd) (ReplayFast.packedGroup 6 0x162c978852705e22332175c48f13ce0a6c2b781a903e20bac2c592f10a4e123c4f3829b0ade0bc44cd437181d60ef410cc25b055101b610c806d06e21e2a0bac3bd28d9006e00d84ae821b163c08c401b8536006c2c581ab021a148c01180130ade21b4978837326be049409183de803707e42fa810d0a3e26a448c81710046006c0c285230826170c2da801307b215bca44886d128a02fc4ce81750be219d48a48649136517d608685230b8616d4011801307b207e42b7948910da02fc2f886750c2a17d40ed892d124224441f18649251517d629181f90be2185414f85f48c2b076c49b45f58f2627d22f9c5890f0917c60118552821b0434257c48f13cd04362e185b50046004c293852313362d7c0f381ab28de162c0fe88f7021a25c4a44886d25e2251c05f82b1095e19d474b43df87b60f641ef45d98a8215242ce45d78b0229da2ead09b25ce48d22e9c0bd0501174626085ac8b9b37b411a824f23e1169e00d8013089a01fa119d12504660914124823123ad08ce2d382331cd116b631586d4895f26e44a3864913890df61be84ae88bf106c2138fda87bf248c7758d6708463b321eec5270105086624789e708be15bc0d483dd25e20f7c2ce84bd0b5a08622dec4c30b390f764d1848f13ce117c14f89f50afa16f433c8793075a1e044528895091e279c2c585990b7a1d6c22f81db05d622f4a4483dd2725172e2b084cd029e21ca2dec45f091e279c01185230aa627ca2d6c48f13ce0f7c1ed801b00260f6436484c300fe12a22d1c3b90395150e123823104923eba22fc9a30b46117c2a1848f13ce170c2de946f0d2d16ae000828088bf123c4f385890046006c22f81f88b5345cc8c1823b1f2d169e8e6823723f9168620a85a08b4b16941e583c72449169692983cd23f5168e0f8855583ce22da221c3a30885154e6f082de82eb05d44cd4517a49a48ec20b92448a23487c9048417242514368ca8441a38e08f48c043e99fce14347fa411981d604621eec3dd07b20fa21efce4f08820f7c14f81f88883393c1e085910046006c220450d882e402a27bc6b71e41134e0f288c8895f000414144aba4f64a6420b92b689531dc436c43e98af20fa21efc3df13cd123e0fa89a2891b03ac06e4467883e3f72230c73d12e911069a081ca87bf0f7c220445fa6825112220c0230036110473c818908be5114493445f83c6268a220c5910881110e6f0930a87cf0efc1f344419346078c493400587820aaa001c00500050f964b2948707c910c633194a8885b1984a5443ff8af60e8ca548dc707fd100e1d086630ed9100610582bf23050ffe331898a87bf0aac1e083de87d70c8ca048fd087bf0f6c011801b07be14b42c687210306145a1f4c0bf091d0f9e34482a887cb19c4a5443e18e861d1c7e841c1874607021bfcfbf1f7611847e143318af25302193cc410c86226c412846e8647504c20f842524710c861c5949c86170e4497c853085ef18ac36b42f187b63bec1ec8ee706d6006c00984151e8e3c3c178807e83d723940f5890c83fb15b43a983dd07be07f2175c1d903e22462150c90903d626ca14fc1a90ade01b214dc4a911fd09563c989c483fb06ac0fe422b91ca26dc1ee83df02da077c2ab858b1275086625e89be8427485c8c38271209107fe1e583cd23ed07f62c5855682eb26741f189a6828715dc3b74119877a4b6a086c56f11fd040e2128e4680f30ef40e5406d8eaa1624978405986460c8202bc6310c6a0aa2025c5af0b7219c2023c6772801010e24584f9038100be1ca86450aba1d92002c249000609348fd4003a49a091490f400180023b7c1b58379000a000c21f903c8007010c001802f1dfd010e00280011dbe0dac1bc844511123d52017c003008600bc7854043800a000c75980012792110a017c619000a000476f85ed06d60de4374830309ea4dcc2694005800600043e885f11dbe17b41ec80790eb21d5c17b802f270a00140218f0b1e0e173c023861f0d4e3a3a023c0430006000476f82f71e1600143e8802f0c263c342e786db0bda0b7442c88790dea13749b98d6b04aa3a3a021c00500021f44017875907b21d5c2f693851dbe0bdc2f882dd008601e45c9843f201e13740238f251e663cc42e6875d0d5e187c9c885a2808f000421f840b08b6010c5c980050fa200bc30985f113aa099c03c804701c216ac2e6864f10b6187a023c07900023b7c17b875907b21d5c2f6802f270a1f443098043172610fc2d280470816116c00289d504ce1d540258f371e5e173c081404b8d461ddc67684bb1469011e3a987551b0635fc6bb8eb50eee33ba002c0010fa200bc3048004805f000c00089d5203600bc3a48efe805f000c00089d52036411a002c0010bda52040018eff1c0616940cd8d6e800700044ea80430932000c223840b0106021c02d80c10261000e0008003000a00bc21680010fa23bbc3048e8b0476399a017c005000608ac10080010bda1bac30c810d000b000400185ed040224fc6b34003800612643ac800107b21d5c2f68005270a1f4430986090eaa1b5402382551e2e3c7c79186ad005d011e24c86d50eaa3a4c74d8ea31d4e40ec017c7771a4d000e24c875900020f643ab85ed000a4e143e88609000627546b98d5b1ade09fc81d8d450232011c09a8a8e800b00043e885ed005e00146ad84f70d5a)) (q (ReplayFast.packedGroup 6 0x21ae1018205077a210a434c5810f0121963a882590cf60a5a431c74112e9217e3cc8a0890bb1e7c3cc8a0e861f1d541e092fe838315ec0e0430d90ba0c34187912c861b0c5c18691cc90bb480c186913890b7080c100919510be481242cc6c5231d1a5e33c85d505260a4484742eb8d2e1b4a168c20304020b447498e41046e396a168c20304020bac1688e4c909f213c4b1895f0c86252a429c0110032020c260807c909f213c503864713b5213e324864513ad212e11e8f9c908703ac151483f8406080486090bf047a432a286c20304021432415d19f23fe09ac82b481b8b5220667dc82352399204e100808504061d8e8e78237243d0f761ee81f503d223c21eec90503ce26aa1aec01100320f72193d0b102da065c0efc19d1ec9033e40981df0b8a004401085c7003e20640d4856f133e076c291851f02ca136c0de836b019e238449a83311055033e2b780110042148c0b281bd073e0e0c43680990a4e147c1938763019e23141ae8912819f15bc0de839f003216fc20785b700220fe4010886d003e206c46f88d700fe232c067814f096e200240dc56f037a0dac2e3802109b606a42e2801f0662206c415c58b28c5206e494891d125e192421e4763917e243c1aec58b0ec50c9e3ce8327128225542e58956864f19141938331118a235c21e88da864f1914162879d064e0d341ae85311882274a1aec89b113e1f644018ed706ba0f3a193c98d130a262424e83e3064d206647d81e7133d1d8e2b7851f0352004401085c70a4616740b284db0ec6205e1b581bc902707c44cf480d83960ef407a480983e2079447847858b8a16fc3c488090f09201e406880713dd20364d889ad0f1e26d2405c5c50b6e4b541cf866d27391a46246869101a916b625e85ac86371c4418d4809877e1a42403c7930f3a28220efc5230a3e149c0ef8807101600642df840f0b6e00441fc85c70042136c0b2856d0ea6203403882df102620044048df90ec5203640585b700220fe4010816505be2034409c14d029e23ba3b1c5c5003e1d8a406c019002220340418f6c901b00642df840f00220f8c4e584b9010620023b1c5990ec5202e01082df11ea079c4cc48078a46149c01082df100e232c0f288f49013107c20c90f503421d2487348078042148c16f85270022006403f81df0b7e147c20785b707f2059440388c503ca23ba403c077029e0d3c7b78f6d1ed6105c3a48f729003200440390fb084643c2403c419083a43ca400cf6f1eda10547b841df8a4627720e9c1d303aa077c45a41d391e2074c463470980220084103820106020bfc38481608ff706a43a983a325fd0c6e166831a8c7b19443fd878b0a76151c98983670c791fee1b1836f262614fc31e464f8c9e4d123fbc0a1013e2afa0cfc7f71f1244fc0cf90b68fef1fdc7b8819921d51fde0c981911f9d0aa615482e305451fd61548e9d0ca514d6236853509c51f462c587068caf0ef49af426384c6195a3e5c3bd01d6071a3e2c71f0d1a1e1a3dcc3bd0e991ede158936c80270394009472fa5b6390c326472b8e5e1cac2d347a79c16003c9b3406d84b60a8c97e806d05011e0e2c687848e9b162c9af8013039509f62c4856d0f121d343c5427784ee09f41c0430d86220c348e9430fa2720c3c895477b811600e40094779a5b61dce1b181be8ee30e743818ec48edb15b42c583a3037a5134a7a935f0396022c009475f874230cc2b393130cb2169a3a6c60b262618c40b4473f8e461fd2398c06726511cb63aa83c125e51c1e2b584b90b391c06092939e8deb00f424583fb0bd21dca379c633011e1162009c01325b91bae00993d48db3004c6e146a980261cc2347c013171119fe0098da28ae7004c2b9467d80263a6213cc01304f119de00987068cdf004c6a1465d802635b2329c0131b01038e00980e286b7004c1ad464f80261cb2326c01312f1192e009895885c7004c1714641802621c2317c013156d18960098b448c37004ca7946158026535a2fac01329e117c600986528b93004c98d40af802602ba2e1c01310350976009825c8b6b004c9c24169802605a22d3c0130b91009600980248aab1634390878489f7106c9e38d9a89a70d4c99e44af89ea4c32254d49f09260fd2247c4cd0ac221ca1efc03707e90f6e1ed83df1722190c5cc43df8c92191462843db98a62e6c3238c6887b300cc02e8139031214640b242f1a6ba4dc2175c001049208f471e42d1849208c473742a1929a301a14dc29b0002395c1248ea6853f14a43a384fa85373c8c3a48ec70002395c1228ea684ab00cc9b3422b827a4bcc0fec363037907e69d980848163004c05882d083d7004c05b938a82db42c47b5818f1f0501b600985e705c5008e009887d0091006e00793c0802712bc175801b07b6008c00983d902da07f40fc859b0b32169c03692f106f20dac00085270a46095425487430e920c040b281bd045607ac2aa8793054108ae00d816d03f2166c2cc92f106d6004c01181fd05d601b429183db0b4e0f64293825509521d0c1bc80010e920c040b281bd09a623ca0fcc01b053607e446481d9123107e614d81f90ade0bac2ec801b053e08ac0fe87930c290a6e2ec801b02da162c978856f053507f6011801303fa07e4a6294e128ce059212ac9c904aa266a175c48f13ce0a6c2b781a900360bac46481db117a) (q (ReplayFast.packedGroup 6 0x26b2067c0cf040a08042e983990e1101f607d899f057e0ad40e982f30e1625f200fc0fb04f60b4400f89ab05e6074c16088c710d6077448b401f84f6033c00f830d1165007e13d871711ca033c1cd82d106a6264413d80fb0b8a16dc102801900420804296801f077a245c0c1816f00fa174c4b286750986201c296407d8406004400c820100fa231c0398f7f04623df2168c0fb057e0f340e9401f819e00441028019003e1a3c3a482d0861b00441028019003e1d541df868e85e72064437892284f703ec1028201133e0b1c15f82b5127a230c2e988a281f709ec07d830d0406006410088e50a3e248c1ae8e510a42505a13dc0fb10b60c3c07d858d0e421e141f28203040208cc00880190c56057404185a882bb0d441a4899081f7278401085c70dca033c186827b01f60d4c3d7899f1146057426d856f03520bcc2df8019082217142db8011040a080400f88d112ca174c54286750dd6213c26188078e921b5a375c5bf0b8e3a5c89a92170aae13fc2c4873501c11b9613d873686bb0c341018019040218aca0b8e5313c627bc3cf899e81f703ec1a8899e81f709ec18685a9142e44b442d835d0032007c40c892310be21bc07d81c5212109ee1868203040209ec42d82330dca206449183e50c56267c49685a928c24f6a372c30d04f6080c10082330022008429186eb02c109ee186820304021b9447293db100e20642c5827b0ade16743a488531ca109ee06782f304f51b9600c802126821b941a980cf10322392372c02100320c349a0933911ca0c3e28f8818861b00640108937061a24fc40c83e5061e0d8c372430f87ca0064010830f030524fe18680190042033c49f83530a3e062249fc0cf04060804119893b8e860c12186c20104060c34728893704060804119801100321d040418527103225d439b430d926e080c10087490e861cf41828337061a033c4c889970f3e265249bc50d0e92216a49ac7211a8d22a61da88a88e171e7c4bf4377873a1c2c0b083769263162c2de43e587760f922dec56d0b7924be8be892f23d608d4801492f849e08dc7d8492d868a37043cf89968dd7004400c801f019e1d0c3a486ea9253004400c808290bf245c49a879f12611c8e1cd89648a5b217c45e880687cb14b43918e0107c9217e2e285bf0b6e171c42f89ab140a1e5c4ff49238b8a16fc2db85c7124626ac501879d13fd0a2e14581b88b9b17346f691810486471a493c64525b1248e49189ad0f3626c2491c79f0f42281a40cc8191d411c2638480ce8a63157444e85309243162c43d8d5491a34eac468491d8e720c0248cd2d30aad244e2c5885d896e167240cc85d136a1e444d845a9840608042d488db10311e963cc8a9a8db31b5431886d6841f083c36c432d865a0ca41c0404f826e013c3d24911806e111c9f8490f8b5e0fda486c71d05ae0cd2484c6491d71241e0478479235524161d18e228ee707240e3853b0ee523fe23f847509ce155a47dc00f0016062247cc03527e123de14288f59dbe1242001c003010923ce1db837505ae0aa233bc3530ced22ce45980ce84ef000413b472d8b221cb2477c1ab1be9040e210810291d70d0c78848e180024f4a2ebc7950bad1fee019907e8edb1fec3b646f388a250ba23ec47d0de50df61b5837c886f10dc8dd48dd8002384a466c0011c8100be3cd802e86bf0ebc1af4273871a09ca465ce431af10a5e3a882969173352c7044677876e19da45acd53176921ce19e93be8e571634395878890170b5c3734013a7b2004c06e480984b6334a1f2c203263d074e46581d3119e0f920e9c8eb1196074c405839f11de1c5e38b880910d6228c463480b840a0804140880b017a21cc4b681f1118521ce10282010502202c05e88730ade033c439939d0406081445a88c703b622e41de858b054a1b1c2ce48b590aa081c9d5829b1be921ce43988c703e626aa405d39d0cca081410082810022007c06688f311dd074e47588cb101622d447088ef03a60c3c84248b590160e6447788f51016033c46688dd118e07bc45a48f5901623ce435871691df228c4b643e590aa0f92467c3a1119d23b60608dce83a7074c451891687cb081410383e491d70ad44cf48e58e9214321f2c3e511c91a5e34b90ad051e47d2472c753254d09461288011003201f446d42518406004400c820104720914128807d1f25174e1cf85d29197250c46582b5117e24f4435894303b6243a470c5c50b6e0814100828112924e721f2c36307ca22f41ee450d8406143446f91d5046e48b246fc231049247c246dc203040216a411882471f511a4646d88e10d22237c1d1871691bf236c34888de91c3217c47088bd1355238647089ea8d2317142df869091c3236c2e285bf0f421e5c45e8a050d2223843fd871691c30d8c46fc71707cb236c2e285b707c9236e46888d7933e22f40fb89e291ab0cfc16692ca919f198c9ce48cda65e03f40fb94e690df080c102886e90bf233442f89ac919b1e843ca89b491970b1c16089429193136ca3148c589ce4b4a45ed467019d21be1df886e84f71c240088021040e0804291874704f522ce2c480110042081c100852302c222cc3c48363116f0c1c3a382fe91671d0439c83049147079c47d488d8b16072a43ec4c327b921ee2c494d090e707c40fa88dc90e30b347cd430f83560c3a437c6890549) (ReplayFast.packedGroup 6 0x136a411c7a11a3120763d087991a691fbe3f788a6903316cc9c048138ac2158c67d43ef87de1242403c67b11511f56321864517851ee631b88ca8f67021c73047ab8eae4cfa14bc56f052d1e163c9879d1a69069e65581f11515013e0d3804e8013069c0044783868e322a361c39f0ee1185630a86d48947052c0a68c5c86af19ec32184a3057a21d4361835906ae4b7a3bec3bd035619941cc825b042250446ac837d018e08046d787f48ec34f843d592ea8a5f0e6c3b84273912a1d3c3f187610a5e09ca16ac2d504f51dee06284f88ee70b04a2142778f221e7c661406da5fa0a0403682d704ed1dc62b7944d037a00e43afc3b90ba6022c9af474d840618ba194c3290e8b04fc03481888e6f17a41f946298c521b5a397c74b0c4e202c00f430f861e1d2c3138eed003d1c96392871b003d1cae130830c8e4319bc96d46818d0218f2375c7b311a9073e2c78169039d1b961d186eb0efa1b940e04717816a031400c470b83d64c22009c3c10025133e2c784cf0aea06a40e492db0ef205a41b9887e8e13096445446f5873e5212348c58f0cde072434887788dd70104796949f12091b9624589048d2302b40b4467fa9060ac497244d789ae05ec0a991988cfb1a142aa46778cde1dca270c4e126ea2852337c0e701ca00622f8c65d077215d40e392db02f2151c0f585f109f1197607394ea8c9f0f5406e44f9815e4d521eac0e707a90fee1d1857b0dea070402084f907f6179448241a7834e07d44d041a7834e2792236c21f0639051e2e381470ed5069e0d389a08853530ca6343d581ca02bc19841a787aa069c32743f78da61be410041a78a46069c21483f703b6247a1fbc56f07ee149c05f833129be1c1a214c64107ef069c25c89cc87af00f434943d583e2234a1e8c409265216bc00583f6852f0e7c86480b3037a030c1ee41a7834e0f4414b81db12710a5e1e881a703ce242c2b782971416162c2ce81f10986238a1e8c64f07a215bc2c487550a3e0a5c22d8e7903b624cc06a83c107a74f6c4658d4b23550f462c4851f1cf20f440ed85c503e222ea1e8c5c507824f6c6a58920834f147c14b8523034e0f444fc81e703e224042a988d887a3069c3278641034e148c32786530ade157c2c5875108b6149c1e883d707a60f5424c8429104611b404c92eb289a05143d5836309c6072c4178d9324de3b243c985390b0a27f2214c3d107ae0f4c40e883309c605140a7819b163e10a44c346538ade162c291875326125314a7a946702ca161ea54847d0455069e291865d034e194c0f388e6834f157c3a883d707aa19bc4178925034e161c29c466f8ade157c1e883d709c6051458f81db029e245232ec1db1255154e261864088d74c249ff8552852f076c14b43158be61554a3e429783ce23f42359309013224943b683bd07720f0434c845b0a4e0a5ca4484c90c810a5e1e88297138e26044b4849d0c8e0e1ca5683150fb50a5e3cb89771326254415d82590cf6191c1c394ad052e1f52235c9f10a4e0f441ea86430f3a158c1c58c4111362094235849d1379194e0ea88fc84fb0efc13e464f83ce23f2326c56f073e432428681bc8c9715ac48946418b1615bc2ce462f84b60d9416a828325fa00ec00c46258c4a4a1420c92a28c4b109420f926e8c37096c37b461580ce22422facaeb15da1e3c57745f183d642bc04b45d38b16172618681ca8b8f12046a945c58ade21f2115c1a90456155a2e1c63f295116fe33186d28b1b4d142c645b7873e06fa2d4d4872992012ca5445a781d60a9a2c6cd470f06061a2b9c5730296053c57a457395960534624452d8bc618cc00f401180221caa009c01100251436008877a8823004432743e580221d7a1eec0110f710dde008874c84fb004413e435d80221cba0f5c01103d502c600880b086b7004433f430f802215ca186c0110cf909e6008827885e7004433b42d1802219ba157c0110cb909ee008865284a300441ad424780221932103c0110c95080e00886408403004431741d3802218920b4c0110c35057e008861481f700442fa40cf802217c2057c0110b9101f600880ae804b00442e14021802205a200fc0110b4d00660128011933e004449b82bf03a5004600f8691019e004400c80830042007c467807d128618ac1008983041620fc0a7814b134a53844784021803e0044010820102be53840b2407d803e233c45e80fb019e004400c8083040218ac03e850c81f70afc07d407d80320044041862b10a601f42ca881280fb22f403e94e107b901f64c78011004205944fb814f00f9080600f80110042081c1008de106ed033e00f88cf11ae080c1008251118e033c1234251803e233c45e825104f60bcc16882af12da21ac39b42f3803e081c3b885a9069e260a13dc01f119e22f4128820304020afc728827b06a216a2168c2010406394400f88bd04f71d14a6c83dc84a3080c100894301f6091e72883510e9216a2102c5771e11060e1238fb682bb08ec7d240fb9286074c4ad82b50f3224f44378966819f231c15f88be80fb080c10090c1219e08dc86e401f8406080407d801f00fa033c11c82452301033e1018201234208c48ed407d8406080400f823301f60f3403e852d0c5624a44cc85a900ee08e41228f9280fb03ec00f807d079a0944101820104660f940ae80cf11b6250c49482c30c56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c2c883c11c864f6c3aa80d51166024473c88fb11961a3c2ba8676894705cc0b88a2e8943128c567814f16150d761ae8a6b00da1d8c71d839903ba02f40dc801316a10d760ee806d0b0e1d8c1cf84a1034e296c51883c10b22372c1ae8a730a63172c53644a1873e01b42c380bd0df6521c0dc886b0b024f6c2508013027200cc208892b195615fc2984411917a04d432f86550d8e10422c0cb3b16aa2d4c2e58b5a8a034f6c06e88fb004a06e2250c0bd073e4f6c37d88fb125901b60fa806c84bb02f41cf8e3b0b6e06e432e854102a60974630437d8732096c2d588ee8407183c8bc40ef8e563182036c06d1299008e01187ab0cbe080c1008e048047096c1dc839f03524bf4141837d0166008c1c082a301de18ba17fc7110a0101b6659876305fe156c2c3858100da175c2508cab0b2e211c96b895e8baf323c65f877f0e2223ac0b988a7187e1ec442292ef197101b62c0876305fe156c348865d125632bc2cb884710924b5c44a85d717ee03ac3e5806d02f21c2c4b0435b81d625a217fccb30b0e1d8c655869105fe03ac08c87cb12d214ec47d884d12b6258a17fc5870ec632ac34882ff06b6378463788eb186d0d6e1ad896392c238b4637435b873e02f437d884d037214ec24d80e701ca0d6c33b449b839211ce4a7812a85ff1d8c34881a907720bfc3a983a302be521c4b142ff8d221d8c4b480e50cba161c65594ed12da25845fb8ba91962224c1da847325ae126424d87810c5619e436885251952172c61b839b06a60b3c1ad82ff04fe06e24b6c96901ca19741dc839f017a1bec42681b90a760d6c0e593a3006604d424c853092d30ee496d81c70a7625a24b5c0eb1d2a1f2a4adc3a312b525a632e85f102f207ac436812b006606ea4b3c3a31bc23c644acd4f512b1258e22194c50b7204ea4b0ccb129062ea24afc77f18dd256e6f08f1912b34e8ca6249579ab208024aac7991a4d254e00288d092a31e64535494d83e629aa4a5c647199525262c08cb289ab135451f4947927a1e7c58e4945965219245c140a18d0e02824a0c1dd1281250e1d1857b02be1a1c3108225054e1b5409281be80db0edc0d4839f04b602f40368218928325043cc87a1170925065ac879516b924fe3cc87a11a4d24f6576879115dd24e60a7820b219924de09881330062034a236c34908d924ce10590c0925b4e8c0dc463b8c76116247bc6430c8e2caa311c6430c8e2e8a050c6230da9027e04f80a115711fde3fb8a290146291231dc63b070120fe3d0879f1a150d5e3c783568fc71e743f142fb8d7223da176c2fb05d9174e31e883e87670ee42e9431b87660c6a468c8d126b5186e6ec861a8bff016c2ff435f87820d7a18dc17306351fd61de87f48b0f07d42c3449b893632622c3cca10b0e126c2908c98925732bc2508ca08fc7190c3f1492998021e446014925829a30e217bc4c105ed161e0fa85868f6f0e1c3db467f871619fa491c07d0261161e2c38690899f15d42c784cf016e1de233bccb1195231bc4388c368b0f161c3b1800503e619dc53580051966147426b85810a6332c46548531186d19de2c3886e89af163c26b8677016e02b43378169039124863a786ed06860b340a785368cef163c26b874d0cee05a433780968b0f161c348c1dd16a1161e3a9858f0ec615ec98494f510fa161c348476383d22b8a3a6c39b02b206e2111c58f0ea652a42bd930929ea11f4115869084372a3c527867b1525070633d8cae812f4b6c1b780970ef100ee10d803f00760702011c25b00450606a5e8180839f088c04241818302392c0e74697881626bc14145d58d2e1752111d1e70ec5008e111874d00460e023a6c2d7044a1d3248fc5db1dd1245e29d93d085fb0bf41424915a77a36120e7c1811bde073a143cefd050d244e8ea922d046e4652485c5af236524162d989018b7618b247ed22111ee4abc35392b891ef1a8435992b091e306b499548e7a8ba0a12472c0731ca2212e2a1884b1f2521be4378cb291c719f4340801e91b71e7c3cc8d2891a323443d087990f3e34fa46cc79f1a49235e65788d38f2a32ca468c8d10f221e5466548d1999a1e6c66740d981b22d42467c6d50da6188410148c787324bb229ec53d1889230e15a8a5884bf097c00f48b587e617a445a40d981b22fda45fd00f0509031e06388f6910f221c510814b14bd22f61438285007e097216dc5af0b6616c416d936291770e7c0de48b38c6e22a604984588e7721ac0de40118782195432f8010860f0c1c39d82fe808b021c02242ed80020bb2233d4e50206119c9314625875a0ed4a1d43e98c4a0fa204bc53f012d228e26a86e6913701fc9b3805b039121fe2c783bd25b6072c0bd827a90fb07cc0fa8a6a90e30d0c43847a590fa1e7c3d2487d94ea1e445394875856a291a437c7911961060e0c1918080b301643d58201054921ae00b800b02c920fe2bd883e8277007409d92ba90bf0804369474587423c6238fc7450545186e1d086630c36100a31ec6890c7a534429d895d0e3e1c6442986dd81f61b7242dc567040d214e103878688d75384235481d903a32fc3ca8cc2907f213c1df83a303521d4c6f0883f29b252a437c86ff00960b4407193bb05de0b6c9ff81c0907f0e8ca6c866704f21be441f484f8ace0f94619883f85a21c7c3c348338e320b42371c6e30282) (ReplayFast.packedGroup 6 0x196c07d872509a9010e174808d085a5364a7086e900862ebc5cb8ba1178a2f5c1c2834d059a053c2af82e70fce20b46b88bd90446076c59340438276010c07583bd107d010e13c82e9011a04ec0af8687298a5384435931d028a174431e94d90dd20e8c216857b2952010c01d838d045631cc5ab8ca5199232dc64e8343059a0ec40b787510abe0f8c29b912304d244ba115c2e9069a4c2404c83550b8504ee04694d90dd252a431f842d29c215ec17487530276372c11194c52612110c23e8145013208ac2be8275187a2f9c6278c5f18c6534c2af87db29b509d61d1827518e6332465e817308ad09d61c682b105de23543f082750fd60c6c61342ef97de324c6448c9529a6157c3ed8d7085630e3461682b1192d04ee13c808d29521944a7094d900760e8c0d482e90ea60fdc1e194c505de04ec1c088a702c90fdea6c815f295219442f182070cfa1a142c68d7506aa0d04105912084f309e461e42e9995a0ba45e643878aee198425d866707ee1daa174c08d05d2250c6d380eb070e11c40b181e7057e2b4475e893287f712ec1fd4387876e0a7478c86510cb623cc1b381d309a20aa2174ccad0dd60234a6c85f1298a4c2437481450132076c59a8b2716820d44105838704ea0ba21fdc3b90cba071c1fd813088e34edc83e812a88af1c4418d87f3107a3c649778cb686ff0dfc69143fb82f202c21f8d1fd28ae460a1bfc67b183502360468cac85a3079c580408d811a1baa13cc1db1681098e248849307e2115c00c41d5877e199c0ea827906ca0dfc1688263003d0dfe37c935083ab16e43468852811b0e8c4b28cf31a3e2f341c382c50aaa0234782837f03aa0fec3cb81e715be0d1c1e788510ffa2c4c432810d15890fee0f38b1886ff02342aa82c50c8e0e1c34a8d230f2e0dfc0868c8d05be345a1bfc797261202646468c1b068e11c216fc34710a1023637582c50c8e116c3a983a30d2a0ee41238de10b560fec16f94c5261205e447881c7011a048c092837f032a44d234ac1db16e1155634a85550dd7079c582455588b637841d18dcb29b24df478c86e90aaa076c5bd8b4b16822de42af814f0dd635c234ac45b1c024eec9be8aa888e30e1c238403b874615eca57803a8b870afc16e8401276e4112010c68112ba534429d80208563235413ac25905621f943ec85c304e90a6634a87df053124ae07c92cc90a30eb44284601808e180472849218cf60aec91a485b8ac652621ddc3bb22e90d161a29498909f0f3442747898f1248ca427c3cb23fd1e261e3925e8d170efc34541d596e20754582468b909e14eca6587890d16216a477cbaf01462ba245ec56d0b391f6e41687da8fbb38b4a41435fa6da1ff43ee87eb06bd0f4e39f83d28b3f1f7406e80d7053111c62cf94ac84fb0e8c13e84708b3f167c3db44718b1211c41b191b90f12182c39c93ed223911c62b693130ede012c39c93ed0be50d5e3138200843b087415340ff8ac6190c1ab80ff08e1229e00682648cbf189c32f86d69093354c8c486d6908f0e6c58f815303d707ac0df483f92ce071a0dcc4d7037120ee22c888e88c747dc8fd846320892076921905908c6494a3f1c5db0cda16e404d43d381aa00142b783d28f63158c3f143d38b220f043aa83d28f5720fc65047a582e605c45a3472ba7b6197406e817903d61d34337470b8e162b340a78afe8e17052c0a68c4c8b57091c4ac87ca85ff1dfc0b982fe8ab707740fa806d169d13960fa846b80da328212ec1f500da07a4570406d83ea01b42ad858704ba11ac3b185ab1b9615ec1d194a929b220747428f190c7e1ba40f994c5261253d40a293a3013232bc3ca8c43197629d426684e5290e1f2c41a8bb318061f641c694ac8e072bac3cd8aec88d709742ad858708d64f0c2d583a32952536437485e303ba4e34a628b55290e051459086710c62378478c93bb16762d4c5a1838d1ae20d0c166949a8b5701b42d5868f8f3632c22d5c25d195d14ce5ac879b16b511ae036825d12810e9e0f48aaa84bb0e9c348825d1b961d8a12ec3a70d2225d438680d50a6616441e081ab0eaa156c2c381e901ba4f6c72188b302d638041ae93411196352c47d813f15c614042ba80910d1e0e041c1846b0b5620bc61b8cb104ba32a22d5c83b14aa32a2235cbfb175a330461d8c71196a0ebc12c8920886305cc0b88b42874f01b43b1872b08621d8c03683a708d616aa33bc1730e224bba2d5c1f30f490e9e2d584310ec61a440d4806d0b0e21bc3a983a302be5364a7094c529ea110c2dc86e9028a256c3e5813b074e30dc65987510ab61eac33b838d18de32a43858bf68cef19dc98787028f572eb46388cb517f60e34385c3430e1516ae21887630d2216ac23585f182be16e41d18753077206a41ad94c50276110a123c65d0be2039412384f9015e0d9405b81eb061a5232395cde110dd1c2e16682590a6d1c0e5ce8bab0e2205cc52a4677973a0c6c5c74655841618be1a790c289370e74381897306a60b3c73844318b0e164c0f481f30b56198c218874514360bdc294425d8dda35c20dcc39f017a09743a681b9109a054c29d866f0935008e1dc839f0356096c01145d784ee33022d5c86f00db07d40364581857e2ca2280c39f017a14021aec5331a9d01b60f9806d03d21a441ae8dcb15c50d76535806d0d220374072858706ba)) (q (ReplayFast.packedGroup 6 0x1b409d842d03aa1e640f78b14827709dc2eb87991a6d01b601081b1044604ec0fa806d194506c62c981b104bb161c00282ab06c625946d341b1804206c209dc67d05560db41b184d502764c5c47141d5804232aa0d8c6e91955008601081b10f42234a0d8c25f00422554657402188d6123401081b10f4220120d8c46b091a008412f81b0804311ac12f8021074a075412e440182c62c44200814f0c5d11ae235825f004213f42c98da710b61e843ca81e90ea62bbc12e8e010b2203541e0806f0aee1ee224bc365285911ae12f8676874b1c0c3d0879f1635097e2d5825f0f320e94010849684bf138412f943f08d50f9e208892484bf0e94270855b0982097c010859508d607a41f3455b89fa164c2944537882220c2299d3292896019c0e3425f8c36097a270c3a50fc110460a5814f15c90e9601083a503864f0a1d2c021074a088c12e43a5874a1e7c01085ab03ce2ab4208825c874b0e94111846a874b00842d5846b09220e945a88491031910462488536878b0d9c6b44299a88e4ca4115c067025500863bf8593004208ac46882990c9e14cc1e280210f3e1a3a14cc0210456164c46885ab09fa0a640ee8532878b199c0ed8cca85334f6c700833111f64e8a115c02100da1eaa010c0210fc1038e37684e08043038c3cf80210aaa1e6a071c0210aaa1a42010c55b004216ac27e85f10b7e035470093db12ea0374208867902d61c3406b846b0f3e0f141e68c1f17a20a6464840218f2220b4a648021295253642f183a3077e1d540d48de10f8a1a2c37c80e326fa1e1c9dd943d298900861d1895d0d1208ac01086050daa0494984482d905a1e7c42f883c905b20b4347c68f195d20b63c8885f105a156a3c8c1f50efe21bc3c88cb290df1e6c42fc59309ca123438d94c911a110062008abe90b707a4583485387e217c2418c1e915910fc61f885cb09fa07740fa87f316a2139425d8ca907ab25941b18331017e0f523cdc1dd03ea2d6a1f8c4e503ea0fc42168cb087e307a40fa84e505ba2bb4335943f1566058c57283f112711dfea6484e48e3703ac1fb46f78cbe09421ddc5910775104606e80e727b61bd405e839f0a024e8c09c80330821189647c82848b7f15d43aa93db048e03742c883c11a96039c46584f926fe0352201c4591195097e1d08dd90cc616fc20185670dae341437b862104bd0ebe0e08cb2874f189460183af18f1075e0e08bf6836306c40eb83a687d70fac1e380468ae31c443bf402f8f3600ba131c57104c518a63cb892085ff161417f40ff8f1e03fa268c4bb09a10fc624883f089ab1c6c26a443f8c522f9a036c45b00d901661db8058828f10fc0a345978aba165a2c1c1c5226515fe2bf858316a92086324894a8a6b20844188534907f0d8c767483d83c62dd2375c6eb166120b625d868912ba1c64369440184162b521f3cab328162b221a5c34b080108ae1f38367045520160eb8b508fef0b3419f8f008c7b1fdc5434385870a0cfc428412d999e123c66140bb856a18f203dc0bb096a01ec09647f383ea1d8a3f7c57f005d1f9e3f38a2903de29d23f3c1ed03ee2bba3bfc7ef0efd1f7e1ca89268fb72f6c3ea8bdc84571a2411587868d53018c752468589e61f6a33bc6770d090fb625a83ec81230244354432ba6f20caa220c9130fbe11023f2c9470f3224f23f0c8db10dd1f7e46f89128fb7275427a83048fb311648f947cd877a3a540e345c3a5924a8c27f916a89674f5c50042119a26053458340cf877a06ac12d82110732255c1b840a18966028406785c310bd1cd601a940e8e3f0dd438f46818b6616bc39a45338d021e84299445588aa007a375c6eb16ed1b4e36986d50e4b188406746eb8cf62dca374c79f1a351a5609a81310d1b016c041468591b232ba340c5330f3e2e0a33bc79b0ccf1e8465844a581820a12017c55d005e129444e449b9bb2126a31ecab1058a2b1a314c1f517ed155625d855487ab091c1ea8155038e382c09645f18b5607d461b45d19d0636da2e4c23320fa3e9a2e1c4b30c5116ae0fa81e910fa13943918ae28b1b31bca778caa8aab02fc1988013006604d229bc3a503191346060866527ca23b218fc0e7063d0fbe25a80e70cde02c41f7415782f2055a24bc1ef1611124625d80c10cca23d44764457a76a00e4019812a831b06ac3aa83c101aa25d406e818d27b5034e099812b0976034a1b0c2cd075e0d8424b43f7897602fc09843f189764dba10ac2151a7252cca2b86ce87870fc48c1861920fa514c7d3438f871e0964402820b0c8a4ec21d8d3ed0b5e4c1a1cec24320ed0e4e1ea84ce871b0ee42e442b185623e848e1824322fd09ce13987fe8637010c69042ef9f9e3f442108fca85d30d948bb42e79d5a2f82168cfd3033643ba0c6c09103190ac61588237049e3ed2158d1ed046a401a13ac38b069a216a134c139270d057e0af82c9056a30a20afcbfd05723312046c8fb2769010e65686eb290e02340218ddd04d2010c5d78de102bd09a60218de104d20b44652426984ea010c1ce8f1904d20ac40f38cb68563028c1c980431d0a156429d89730c7e05340da87cd0fb2079c08c94d517f909e62c2867684eb010c6f08da684d3010c6f08b048457008430982a6844715dc330876b0df2371c1b186670d02081c72e801e82bf079c55d4043995a010c375413b8ca2) (ReplayFast.packedGroup 6 0x51bc61085cb05fe2f945f5852f03ce2b0a3b6c8d328de3084266879705fe1db246ac58b11791db6a378c1f17d60ee40f3876d1585234ea378bf6915751bc60b48a78fa20f4a452ca3b09862ec238cc61b03ce2ae236ec1e70c35182e4ba871901aa182c36e825090bb15ac42e489d8c862efa43fd15b249a064c882487da22645ac0c9925883bf05b485881de90df23dc591864516d121a64a28b6690bf05c40b98b4c90b712dc36b44f78d6613da3b3c343059a1bb43b34853a1be066c7e147e58fca1ee4438843e85a30b440d0819d1ee91afe96a83128bcb177c2f286d68d5b16ac10f879a85f70bec47e86ad0d7e4b0241ec38b293120de30287930be11126224803707f1041621181048043008475e483380423c521bfc02106fd057e010815e808700840214831804223ba27dc02109f504160108104868300841a0482d80422f7a415c0211e09208e0108d8c900b008472a47f3804235723f7c02114a51f9e0108b8c8fcb008461547e180422c5a3efc02114dd1f160108cf2895b008425647a380421e8a3dcc02117dd1eae0108ade8f43008461a479f804232223cdc02118e51e660108c968f2b008467e47918042324a3c3c021196d1dfe0108c228ef70084696476380422f623acc0211a2d1d5e0108b128e530084681471b804232f2381c0211a611ba60108cc68dc30084652469180422e5a347c021189d1a2e0108c5e8d130084631467d804230f233bc02118c9199e0108c668cab00845d0462f80422f1230dc021175d18160108ae88be3008458c45e380422c022ebc02115a1174e0108b0c8b7f008460945b780422b122d5c02117f9165e0108b808b2b00846644593804234222c6c0211a79161e0108c2c8aff00845f1457b804233a22bbc1cb272d0a2e0058017051616da076c0ed06191576879855ba20a105c87d455595d6076c55545379962076c0f38aac8a63162c9af8aa506ed1396a37806e89c30fd49f080371e9513565ad878f16b1132e660878f197d12463ab8759003d123e1a8834914c511ae15c82b514e110b6216844287cb15b41f24443877e50d2216c833299910461b19088880320ac136826f20610ffe2b78b1e87e3008468f43ef80420d2c55d43e780422c1218dc02106350f56608946f16c50e960339072870f1984102891707ae209a173c02105cd0df60108d2125d2315a1aec021172e2f841858bd68677120c9f042d59f7247ec0899044857b00849b48bae855700845d782c114dd09de0108cda84bf459c0e290a684bb1e4c4284223858a15843ef420f8ac6192415f949883eb008462b41f3a89e072c1b18d6083db008468841e980422f320f1c021191907860108b7083ab1e743c98b84825b008409641c18c8a190c5d3416580423482096c20b174103de0108a8c80f70084691402f995a00860fa81e915c6070410780210d2213940f981ed0b5600bc38d8a5b00f6069ca77858f10fe03dc370877a80f7008427292d50b5607cc0e08691005e1c6c52d820f0a6214940f1402f83821a444a6810d195616ac61b820f09ca4b544a680bf0d22070408681190a8e0cc40a2802f0f9604e407580210b9623ac03d824707da078203dc0210b56083c65c8bab02ca1fbc03d8c9a805f00842d5875b005e33340968bb30fde0fb464f41c1841e008434885f1129a13940e088530976077465488710b1907060ea894d0d2216ac1078bf7004213944b28363066202fc2f883910aba0ed40e08869114a22543b2863f04461264a2d8827095e072a111c021076a070443488ab106e00bc4a48596841f1d8c658877f10f907de12d839906fa083c14041ef877a0c34112930305aa0cea0f6c0ed1d61078e5348a3b1376021c03b820b1f4907866358c750fde2e72096c02f004232ec0968c4283bb0e4c1ea41d5805e32ca0d8c3e715c500be2f887f303ea00bc0028690805f25342728593005e16441e08dcb0c9e04649ed80dd1c864b542aa8331027206241dd83b107de14a2017c94d09ca15fc0d894e103aa1e6c96a852516be07745ac802f1641075601083f1195506c6010894d09ca1dfc19881450f3607745aa848f16a503de536887114c501b627a8528804300843ca87a100da32ca010c0f70f32008403688d681ef00840368d26804301b401080f70fc2036606c83fe81ef07cc036802112a21f9a06cc01d088501b601081d500da174c9d7406d83c607840fb859503aa06c4010859303da372c2bd83a3295206fc03680f716b2036426582bd212d07b60f181ed03ee2b8a0f1c1d50362008411187a103c607bc51b8dcb1449088e0108a6a83ab19dc0d8c02106ba00849c64181a76e51640dd413b879a29aa036c06d03c60784525406d945a07dc5974021827601b4010893e827701b446b80218042164c12e4021804201b441181d480db01b40d8838709c901b603685ab03021e6462d822303021e642d5813b0b0e1244036859304ee14746e382052462097c1aa81ef080109de0f387e4830304ec2c382230362060410285931b8e097e6d383650e8e1ca20c0c13b0b0e01b40c08929085a07a456041818b26088c6d3822300da16ac09d8587092217c412f851d1b8e08140b18363246206041aa8277173a104432a427782c612ec2ca8537043e434a12fc1e90fc9088e036813b0b0e10b43f041b180da1f8209dc02109ca))) (q (q (ReplayFast.packedGroup 6 0xc6c1c2811907da1914009879d1c0225d42d5867d0e361e6c386874f087a05cc1a1878706c2193c0d2860480270c6c1f6802901820acc00982730b5619f41c7860484e719140f385b70bae0d3412cc3ab04b209cc3db401386360fb43228385023200a406082b300861a6419893db002623ec1dd83b105b50fb61c2811900520304159831b00861f9c30d869107561e7438c864f069a0d721c2c02901820acc0218699105a19cc1c288d124650e1634c802901820acc021882d0ce60b6e9ed81ed21be004c70088fa83db067443191fe82bf1a64468883301f20e12060c0c1023300a4021869910660462060c0c1008606ac34c8755078238040af93db0a020e7c05e803f02f6135c47382db1269057e18d8029018200bc70087f31046145426c879d0716526432181e70bc500fe01f86f4823303e40af4029805207a401783a90c5100a601781190a8e1234014831b04ce079c0f685f107da010c34c848d11a20c6c1ad87fc87db15842b1877b0b2602fc1f641ed83ce0b1408c8547091a00a418d8645072a010c34c88d1075a0f9c0f6889f10060d441e741ed8f621d943e28561017e0fb40f6439da10220443c64235873a3d8c846823521050e761ce8f59046e3d5a1cec24f073918de31b8492900f17f42fb92c68f130214a0a8f2b1f59078601781db03c112962528cf48eb3522441446eb95fa07440f38b4e8dbb10eca2346858dd6076c0eb467b8a4e0fca233c1cb08bf147c47d426989ea09a2144c36305110ebe00d833882070ebc233810308bd18e64338de88aab456c8aa8415228d14fe7b68f7108423dca295c55503ce07445ac416f8f4a05bc5b244f386a20d2463644c583aa2e0a252ccf90cf630421d7c467075e108c20a8fea875f3f7c20e926483af075c1d78c02892b19bca2744738a7e503222dc56b0e0e209c2a394a0865b0cb4a5a43e9909e1e221bfc1db195d0dc662c814f161d0aa618d82a900520dc40fa837f07ce091ca7781ed0b961d621bfc1e7005d0dc6395863886bf0b24161861a85670acc30d82bb0fcd0d6609380dc807f00fc00942a9808605940e3c79d005d04fe348857f0ec623ac32a4029808601bc34c88d100520dfc07c83850a56030696a863880531a6402188d100de0a341de80eb06e2228498281c706b2096c15182a927960d7c01484c5027e4af406085e30c861f82060c69911a2059434c84c5027e4af40f386430dc100a6133806f038603f434c845b0182129447c9127092a42a4951906b2016014c044802909e602a21afd3cb00de1a641af84a5098a04fc912435f91f2449c1f4435986be010c34c88d1038e0dc41f3804302ca1a64450930701d623443e584570dba19149199117058a052c33e41c781d60ef4021806f021a0ea44b481c706b20cc405f847286e31a6402188d100de0dc40ba835906ce259431c435f808601bc34c835f0cf20dfc1b888d10d0a0d6634c835883c70d140f147fd8afe16541a2879886bf010c037869911a20d7c07c86850a551fe6374870983ce1f821c2d23505660e12342c7230c7300bc314c1e707cd14ae34c84c5027e4afa28ac2bb03ce16da1c2c7e70afe18a430d42b385660b142d5435f8d32010c468806f070a03ac15393cb255604643e5853b0d52211c1af81330256404c262848308324a321afc083282e00c41af44f3a8521ed224ac6b325521acc20f901087d33f2490e841f24590e1634c83bd0086234414d81ab070a096c3fc896a870b1f2c08c85150a8e14ec34c88a1008623440379307070a0174a358083006e00c424a84c5027e12aa1c2c7cb0232145434c804311a201bca3583e913aa04341de852909ea1a14279835323a225aa1afd11920e206cc1f3415f91a2057a1acc82d0ce6131409f92bc82bf057c91a413f893a1f1206bd451196101be0378c98811b12e49ee406f84ee023439f8c7b04ee0bfc15d808d27b603742c583c11c861d54a3781ab0d320d1c00287d10f1601bc9a088b30c7204fc46583810ada0e0c1af879d19bd023664c82a10f2e09dc17f867b01ae0e1434c835928de194c28f94670a4602342b980f922310d661ac8c9905421e5c13b82ff0cf6035c1d582bb25ee1c241e787fd25ae1e046fe852b100e32044328bba900f5264322851f17711c261ac8c9925ee0a843cb827705fe035c1a3834d18622e7c64086450a4631f42b0876511a6224c26b92d71bfa31fa1accc9906a209dca448c9905421e5c17f867b01ae0aeca3786990e122b641ac8af910a22bda1acd4970e8e3c72150c27719320d64a4482a086b309dc3e88bbd06b2035c6418c9904ee335c3848afb0ca633bc2b183448e13079c64c435984ee32643ce8cef0ca60a860f38afa81af09dc64c838528de1a640bc82a119c209dc1dc935f01ae1974a7782ff05761e5c66c85851bfa201c38488ad06b22edc401936d00fa4c021c2cc99117e09dc2c581c901ce072c1dc8ce10f2e235c2b788470a3e311c63d838519b1235e0f38af291a70d1c0f38ad8917f09dc17f82bb19310ea608c853b10990d16322839507520b141a248ab8ac60d123b6d0050336443a1eacd53117d0bfe29188ab05fe147ca378c1885ff234c26682ff0a4e162c1e08e4328de070c603876d07aa157c1f181e7158615bca448dcb108e2e2c60f80e317c91db625c92e085ff234c3b6879d099a) (ReplayFast.packedGroup 6 0x13cc24f848e813b058c068818702ee15cc04e901e83a71d6c34c85ab098615b40a481d30ede1d0c36a41d38eb61a642d584c302921b543ad86990b560d9431087430e7a447407d86e70a8a16f2051c349185d01660fc865b0ca2074c2c7856d00b2028c31087430e9203ec3b782d706c60ccc19a806907cd028e051858f0986052436a41ef8b6a1572051c0d90b1e148c24d816303f2198433180d100b2163c291849b0a4e021c5af86eb272e195444380771476286c0518f3c80b3163c291856d03f2196c32881d30cc6198424d81491262194c1dc816301a201643158621231203ec02287430e920b6488a890d0ede363c1b387f480b307e4330858f0ca6126c29181631262198c0a494b300b21c1436a85ad0b8e021c0f786010ae507be06890dd2046435c1918f6881db058c44382da80b309342c7893103f21984331865301a2126c29181630772162c2b6865b0ca2074c0a486d50b5a171c02280590ede517c0764059835607e432d865103a605243a986f90ed203ec02c826103dd03b61b383b905d203b415642db81a21c1487290e121c6408c3bb863c849b163c49881f90cc2198c329849b0a46196c32881d30a4e147c6a9874b02c652cc04382db110e0f840d08f67049a3dca1f0c0d1204a3dac87690e70647109404e42db810e0b4406880730f660f847a2889706460272168c351069e079456442b38aaa447214ec34f14b507e6a5481f90cbd08163108627029208146e386f906ce11520fcc14903f21b3a139c351069e19f20a4c75b0d3216ac0a486c503f31d0c88e41498a46149c28f80b928ce0a7410294d9223a058ca59934f029215cc0fc809d01a2021c79e9027049e40820fcc52705a105262918527053a081488e8d530292147c081808712620ebc2938523053a081488e8d530292040c043893128ce02e4a5981f90ca2196ca6c81630a3e09cc2da84a1099e05c425a81d305b613fc15982e5167d09ce267851104e61d0416d855d0942092427f928e8b6b16d487e841521e916d620d85b4899f133c36c46e196aa074457346d9a2b6451420b9152896b12d426745b5884243c2168c93116bd0a760a486f90dfe1d1c05c94670db216d42e441498eb61a6436386c912e60a74a5486e10dfe16ac25b84c3017212f404083f3013a147c3a3934f02c6021c02383eb05a2045413788a4813b02740a446e18d8e1a46a54911d0cbf010c189465583b6079c509461b8a320fd21cac56f25d606f4106805b0399097641886e0812346343ae919080530e6c32781b909ae06ac014875527b603741e0862f01aa23ec6a580908053193c0dc807b0e4600a43cd879f0caa1e6441585630c921e4c41194988053193c0dc807b104600a203dc38b072a186a014c64f09ae1c8c0dc88450cbe00a4370825d0b2500a632784d70e4606e4422865f005200bc3c9807a80531a2c014861a8d17158c415949910a219242bf465f8e361ca43b188130e060e2c1a3882b0c9252fa327d22301ed18be9ed806301b916fe10f8278825b04b43d045b78cbe080446745978b2e05922d5c3f102ca163e021858f0625167e04a83808b1f010c06c42ab858e0aaa13cc279261e37aa146c28d056a4cdc6c4417f8b1e039c0bf4597808603da010c02103e913c604984f08ab723ac3cd45558e861b32139c2730a2d151e0ca819b216914563559166899f1554210841b228512d60b88173169105be0b787a5190d12460ca8f74891b1f2c84088428803489c34f922882bf15b4021415d82be394c118815c87db100473a43e791460b640c2425387ce0fb48c68253237d0fb61268245244d0f9e8ff92550492467a1b0c0130b2d027613383610f76027457843bb8ea60a6c1daca8f06870d0c3ce879715350ec60cd819521790eae7bd818f1f210e4e53681e714410e3e8fd819d21b50dc662c814b06e10e161c2900d0d4640421c2c69b0d5e404a1b0c09f0f750d1618f8a8f0686079c3ce8a26868729cc3c78a74863f07c40f285f4861715bc3268d6485b70b6c18592b5082a4a0a185c41b082e49e216dd29724da108495042b3a53e4a54210926a855348ec92284191f9d09ce43f827321e6064c8a24273882e10842ad819322a5098e1a3834d0f41096633e86e90f0e21c43cd41ed83da16ac1da859483db0eb41d5858683c71884313849083071f943bf4045a96601120afc18323a9055e4228312823320143ef82b50fdd030641b87e08163053c3b340298fba1652009c02f03ce0f9c009831b0e46211401485610ac61e52014c01306361a64060802905661e740f683ab0162078c1c5804315721954391882d115618ba058c31b0f3a004c060802900861a640588ab90e461cac416867302bd02c608c831b0c8a07b41d5879d071600a406082b3077619e405887650b3e224a058c0430d320eec18f80130e5600a4060831b0ac213642e9815701620ec413184b5055107b618d879d0026030401480430d321f9c32281e70b6e1c8c33985bf0ac60d143dc872b02bf20cc49540138052030415980430d32004c4a982590fce186c34883ab069a079c1ae8ab9099e0e4c07280e7105a19cc0af80af03da437a12cc02f0636191434c80430026254c01480c1056609cca7782590f420d142b085630d160e4c3474259a9de1fcc1ca834d04b2526418585630efe0e4c2df40138052)) (q (ReplayFast.packedGroup 6 0x229c00242b38eaa0eea155c0fd055504169f083d4805700ac08242ad856e11aa154cbf3074d0a9628986e28547177c22442a185fe004a081d46702050a7e2b792eb006621b213fc10d0ce109de3c28d3284c7020c772425d8ffe22541be424d857e0ad43f3421d81a60fc210dc5230b361664944421383ae07c410d420f8c76155a03ac075007d08162af853483f321bc43441ef8da2074c54741df826603da0e9c2fb11fa100447e86a50d6248ba060c2d50182412a0e3c0fb28661b520cfc793008a33da0b6c2c702d905f60d481ab013905b616582b717fd0436021810d0eb1057e0ce8197217104360af83a1021a010c98986590b3212e40b68855024e1d4c9af81c90772147c0ba8d4b0fb105de67a82b917e905d602e8e0b270606120b6c17502da010c08684b902be0e843a9859926261dbc32c88550126155c27786df25a6136c09e832682eb147c021416d82be0e84a3d409388fa1164049812a829713bc36f92d28107003c00b808282930aec0eb40a1814200fa086c3a102be51ec02194670e8a19ac28f94970ace02e43a194890cf6043498c8527288e3e9a086c163021a149c01f413186e20b240d8411f893a00fa088c1110d7a1aec8fd4111a49a1b048fe410d83de1c2c1b881b1093a12ac28883c90a2d034601f80d111222002081c0430c9d0366a5480d881d703ac35e851481d744dc3519132808f011c01f40d3838e488c2cb40cba5b6072c46580cb0a1a205a065cd4b11f6032a067c213019e40d41369060819f09ac13791ae8183047c088905281430aa4a718fcb083a48e203ec353286d01de03b803e80d717941fc4057a8de004c1f88057019e043407587cb0182352c47d80d300fa03041de80eb28de004c1f887cb021a015c08180a125b6152429d81ab0e460e6c58f8845108e0e044a7891500d61aa409986c9098203be1f5803e81a7034c4a780ee818351bc00983f101d60fec1ad8057019e0374021807d07121fe40f380c106a204c203ed46f005d015e05087cb28de004c1f880eb077a015c1ad817d02f2115c13981490cfa18140a5807d08e20af4861407d8432096c03e89230d8e0a8c09584c10c490526a37805701d60d6c06e804302da05243c987f882db079c2f84149a8de015c1ad814903ce175a0a4d46f00ae0d6c021870928de004c1f880eb00ae0d6c050810d077a079c3ab85cb0ba6052410c825b0d061a1c246830e829311c41f74057a8de00bc086946f002616ac05080eb01ba0fc402183bd02921e4c0f380c107ee0ea42c982e704ce192442780570cea1a049a14149a8de098c00985ab071603ac3e5816b021a03741f8814907ee0ea409f816d0e061e642c982bf0d1505b607580dd28de04341d4813f00260fc41fb82630b560e2c41583bd25b615f43e5816b02da083c3cf416d82da1ca43449483059a224c96b87eb0f020c6433c821c82db23ac3ee868e829305240f3867d0e36156c2ca41498bae18142f887ab0fee1d5a050c3bd01d64b6c29d8545021a03743e5946f00260fc402180a106b60d4c1fd832508ae169c421825b04c211c449b830d09821b240a48129088203040f3867d057a09740a59020829304ac01e829e814351bc1de80eb25b614ec08687cb00260fc41aa80a1163e21144a78133098214a2077c7cb00ba0434a37801307e2020c26083bd01d6004c1f881ab01de0d9c0ba8e9505461a0c1a9817d05e60cbc182873511c21d2a098c4d903ce2ae42f185f1057e1924a024103859e1c7a077c0eb077a4b6c09981310a761524018805d108e03bc050c01307e203ac1de8e9506ce23ec38f8d4b019e4b6c0698545129e0ce42608131126e0bdc050827f0dfa0c1c37340fb88a6040c01f40ed87c600fe01f8c9881b34c540b140058e7e15bc2c48755078200141e98d9f119501be332885a807f00fc5af92e300de337202cc325054900fe13b8b5f0a46192c02281f103ce2bcc1e986410a3e016426181a714fe29ec3c985cb1d0229742978c7a802302f42808011007e0a1202ccb5f0af6079c0f88af315020a842a98cec802b10242dd85b900290116022875b0d3201642d5946706a9034629f80d121e6109c87a40d1884a108c8824015a652005400b88c8808b074c06c804501da1d6c34c80590b5612dc25e81d328ce15b43a9816301a2147c2cc80fb0ca2052404383268293061c6a583bd080503ee02280ed01a203ec0a486ce81f71d6c34c80590b5615b40a486cb0c424c4c1b183c481db1d6c34c85230b550346068875b0d3216aca3381630eb61a6402c85ab0b1606ac02284b7097a074c2b687530a3e03b41938d4b1aaa0d8c989876f0ca220ea076c7a70ba20722068c75b0d3201642d58045097a074ca33851f0a46069c0c38163010e05b40ef843102e605c41a68b38813b4e5c28d4045833e074c3ad869900b216ac05c94670a4e148c043809d0ca605dc02280d105a2123a068c16307c2221c2b9807505dd01160e9875b0d3216ac04e86530172067c06881770a4e519c291816303f201142b6860b010e052431087430e7a03ec3b782d906ce1fd438280ed05a20b520fcc75b0d3216ac0a482b2833f052433082050d9905de3ad86990b56148c293814907e6354c732911c813b01643ad86990b56147c0c381d30a4e021c29180b928ce15b406c859d02c60e1c04e819f02da) (q (ReplayFast.packedGroup 6 0x3f408c83550c22046c09083bd04f635ac6d7409f81160aac07e8119013e1fb408b409f84b6208c07e800d00164c94060932105020e7c189408b8a4e01be1488295013e02441aa9223018e0a4404f826100de01d407e8115024207c408b81e509c23f7404580c90736147c1858641034e10c47c440c995ca03b457040c781fa148c063815706a9031e04f82950522024204fc0c90a46031a040c6cf013e0202063c1f100de03f4264812f0192031c066806f00ea0a4407e887b01e2069c079840b2312354c1fa86cf00163a2447240f398de328465980ed0e221d047f240f18a3e0322066c2c71951031e064806f00ea0a541488109018e07647ae80f1020e05b4066823e81e30a540378075052204247ae80c7019203f4078858b01e61c1438083bd08cd03ce06480f10b160a4414a806f00ea031c0848f5d011603f406694bd1aaa3a0c07a8fa906c60dbc9ca80670d2e3f347e582d11fa21b2436582871faa211408e40cd8b16022c03a81e503e203f41de82970aee03341018ae111f63f2c076851915c903c6064829500ea0a440848f5d03b2031c0f880fd14564e5c5a1938f0c9a01947c18e491f520c5c39e8fd6819301bc07e84c680df03f403786bf0555024608d81211f9d01be0378090818f046c08a8f44818303040fb835480df0a4425b826100de50cc28f861480df148c07e829100de1c1425b82610402031c2b58295019203040458877038e1b14325939701e620fc39d82d30dfa12ca064c2910e9203ec2458116818f0a4425b80fd04c21b5c325932510ba245c291933080df0a4425b82610ad60a5433280f106aa031c06080c900de4e5c37b85230e7a1d0c99882eb0b6e0b6413d40f180de07c407888090efa4e5a078c0fd0a3e069c03a8291096e098414a80f1058205cc15b8be885831d247c142018da60d5c10042a38dce007a14ac3c7069231ba078c51f0c9603c2051c34f014508060e386d50bca0802148c0fd010d08fe163823e84c3046c08481211ec1095e25e8090823b0a4408e80ed058e2fd211fc2cb16b108b67f282cf1fe5023e93c929705aa3ffa02ac08f00a908867f882cf1ff9080e01e84832729077e15b8ac082cf1d74658406d80da32a2097c2b717ed047607e82c706b5044e1768166820f0b1c16582c11761034e16380d281ef0b1c01740d385822ea2048c2c7059632ba036c0ed1941015623c8458809b04e47288069064a2304a5b8e89003209843fa402b80aa01342268f9500e60154026802b097e13041d5402b809a01542268f950056462c12b91831ca203dc25e9195151e0654351911f0406463a026c0550a4e0154026918708763e54042802b231639440369079020e077a036c0851022470436a83f0809b01348c2808500560ff407d806d000e02442ff902e812300ac8c585a101a64652036c52100a9013602a802b2316111c7ca804d04ae460a026c055088e3e542179187009a00ac8c585f7010a1d0429285210e8e464c0369191232a173c35d821d06321b5c42b848b26d640bc187811309fe03dc88f870f1ca101b67ca808520f2041c07b84fb025e1ac4245918c80ab01540158e510056462c02a8f9505de08fa02ac02b231601548b889110546461202ac09109fa00ac8c585f9023a0ec48c1851f0e821d1c28e91932322465436d821d00da447c02a83170e2a222c3e98221010e049c25d907907be0a548c2918f05a210dc8c3406d8a3a147c08e802b2316143c8c382d1230a01b41ef40918056462c36e918705a246149e491910b9e047408085f90762460c0419427223e08b43a09193232a1b6c27f80910e2a220443c86ef0de2137416e814f26764302116c3b123060c5c8cb411d8056462c116808480db11fc23a8483006e233471f93670a1601b408e43b1832e067488f946121810a8e168823fa796461a116c2f305ae46143e19186805708fc8c3802b1f2a11441d8822d010a0b3c8c282a3006e14643468006845b00ac7ca874923060ec42288197033a447c860805d027200cc12a822d024e05d428c829f26c10ec63a49183232a0f2c0174315879632c208ec043205e43040d98481097640a48c6828507e21f843228ab8805700ac042823f230e112c16a91851112066c860402b847e461c16d8527075608fc8c382db088a461408e869900560c548c685fd10b10c5634c82db062a4dec2a5431180160fe211fc43920ea3e54188851f0e92225c8c1823f22e10c46430911f0e921cf43a191952306464c8c8821d01a60c4436d83b1231e1b1404885aa8763034c2fd87770e26220c45883510f450eae10e91948753511c3988132874f3fdc80586b520050e863a184b284ef0e84265879704ed0e8669b878519850e2e2918527293d0e267fb84651e990bae037866525a2188417543878c921f121b0c04306c216aa1c0c60d284109f6086842904f90df616b82d124ed0ab60b682ad14950d6e5fc82b714d90d3690a91e1046246b2191d1dd241608c48d343198826187a18ac41309590c3e2098404807f10ac01f430d8c3a00fa183c425007d0bfe24f803e85f7129c01f42f7884600fa179c421007d0bbe20f803e85b7107401f42d7883600fa16ac419007d0b4620b803e859f105401f42cd884e00fa071c55f01c501f6167807c857f0ec41d542bd88660c520adc15b0a610a2e1cf828a800b) (ReplayFast.packedGroup 6 0x2a3c1cf877125aa123c86480b3018615bc0de837707820dbc329834312160a0ca40920480e701bc0f88073219202cc061839f0ade06f41bb83c12912162c09b81450ee2147c0d38c6f069205cc81f8fb903460d5417a87490e821f1c8048fa30fd608dc18e406f873e1dc403790c90166030c2b781bd06ee0f0414b9489043e087453182b51491087e4618a74843b52241cf877100de123c14b821d079a292c10f851f0a46069c13c835a843b52241cf877100de123c14b851f034e05cc2b8821f149623ac7408875108a294207fd0c90166030c1cf856f037a0ddc1e087710452522496a80ff043a01bc15682c9151d0876a4490c90b160e7c2b781bd026e1dc40fd8fb90a4e01da07fc34909e60d4424783e5191e31dc63c80ff17d107ee1aa82f50e92394209bc5ff0ff60722079c6c90991002600486c901e60874094844f0c064d34142835f246503ce004844f0d920146301862d28d61cf418c4009889a002402883ab086e03cc09b805d28d208f411891be81e703cc9134137a3d60b448f140518012183c47c917904a5002621b8009089a04dc0289165031e50bc886405185a2014209bd149031e50bc87b4051a42e23e412491ae801304a4093844d0756014400483ad244e47ac11c823124aa505c8df82f508e20a2c131405180a20b4402990a480a3428c02891e2801303f41d583ad244e419c85291eb22ca44340168089051e07ec09b80090f82226406d43ad85a2485c11e91e2875748348ef823d24f90d7e1af83f0874b0e941d5929b059e4aba1d5c2f305a24a421d2d27d24ce0b5c93942fb85f60bfc67a4389a51a4aac16a901286af3d1416a9050869b1a8419f40cf819e3fea19fc34d24110326064927a85c300ac19f82e11f720b548fc433fa4360b547e342c79eb6424c16a9094821f0cfc93940cf858e49d2060c2d50182290c0879048813f00ac06782d5013d0d367df82d524250cfe94882d51ff10c8e8ae81951ff10c662f984431b2d0c5e0f38afc858b09d435c869f241e0bdc7e2427584ea0b3c16d8fe084eb499c17b8fec84430c8c167834c811b0234655420581da0812046c319097233c404683ad062e1e5c18c84b90ade213419f884529c20b141108d1b04ea3152110c69904410cfe18c84b9097e0c5c34c856f109a1d8419f8673058a08841ab920c867f0c6418b808d0f2e0a6c34c81a9298a53642d494a90df214b410d408d811a347218cc52306310b161628bca8633031c2938317011a15bc4268761067e33c408f80ed06310cfe5ea8d2b19f60b143cb811f24490c5e68c84c30c820c5c6554319a4f60f34904427d81da49ea0ddd163032a4002058c6d5074a03ea04bd44d06c615bc0dd858b0cde025c1bb408d811a229c19f408d8b8a09f4453808d1962076c5bf408d8ade023418c80b119450c66453856f109a1f542e2827d0ce60eac18c40b18ac6229c1c4856f109a1f541c885230e7e32d40588c70871315bc42687d50b8a09f4339838918762e541d5c79d058a48ca1c4c56f109a2f2c1c48ca303b62d921c4c56f27ba4bd404c8845093212fc655879d12120d5e0768d0e867f17141bf8b7c8633076c592431783b62dba189c6e103b6079c55341f783ee33dc3238bd0861f515465887971a510c2e7b982d71edd0b9618582e505ee0bcc7e8430ba4763f3c183924c85db4c2433942eb83b62dca172cfcb059a48f216ec11f0242076c5b142d985aa4a8a169d15b05ee451a165c19522c90b1e16a82f725250b062b78846856f1d2449d42ab869e30e214ac797170d0a1e076914885030b548a940c789720cc405f80c684f7427c7b182d5214109868a3915505aa3e2a12dc25b059e0b6c7f3425b9fea0bdc937415782ae4a547fe82d524ed095e95782f7200508fe17983071ff1088632387da84073fcc183926c838f071c19f83da8403404495482d5251507de322889c83bf33d4a3b8d24838f323c3118c848383167c2ab415782ae49ac16d8fe282af0bdc11041478f2619fa097c58b035615b478c93130ede012c37c852d111d048608f8ca0823b04e40ba41199962070408c8bb08237046c0cd818f1f19046e24890ba823319144108cf4820b10bc30d840e810307c40d840218e16354c1ef83f30b5e0084040810510920dc2082c11f020a4ccc800410583220bbc08286af22c650e494c4105a52250e48ae408180420f7c9f08d5323121c2c03b811880430fcc2f483df27c2354c2f69189033602048018f4d1f3a401c172900b0eba00840d98ad30b36051a040c0210102130c18683708103221c010870b0992354c8c48105010104661c49002822f2db40e881db15c904569f083df0269042616a8fd881ef493491d82d1248903ce168921681e3021c08b40cda422487416a8fc88193400416a9298818f15ac2ce8473104e1fa4020838a8183486c90b875d2439027e7a182711f850246105802a8117130425e864e804701bc07e8023100a1c1436181f103ca077a011d22303e2079457181f103ca022c03783b90b16072c07e80230a5e15bc0c08527010e0244192874911c902460f88ba90ee630da045c107052e0242037c08b00de095c07b409185962baa045c0fd01160464155825b01221f349cc409181fa022c08c82ab04b602441aa80c11be60c4a048c09f0bfe022c41180908183027c2ff808b0556))))) (q (q (q (ReplayFast.packedGroup 6 0x6f4420944d016a0f74382837706da043c021858b03524d4c25884b70aae0194a278169111e4b4c2d985bb14025204316804c80cb00442bc92d5015e010c0118841289a02d40de837700b20abc1ee870506da1dc403280a280b300442bc8023015e06f4420944d016a0f7409d944f01ea148c4354023802202bc96a858b06c6390c0e5802301861902011c58b06c6072c00890290272008c006808a80470044057839b06c6162c0e58e43039a03d432084b7096215e496a818107460d9c02180b706aa0c9439f805900f651ac01183b50b9902de0d480110af2162c96a80af06d60e8c1b181cb0736190425b8e4309f2032c0c080c5004602dc54740cb88ee206448c40c580220d8c1cd90290b16072c09c8e43268201ea05bc023018a0fb41648a3a815f12e405f896503ba0cc409a83630cd200cc1bb40118022004a014c8c10b464cda008c0290736162c1ff815302b2004416084d7291219bc24a8e4302ea01a41b68133097e130c0578077016e0be417a86530ce605743a48543125e0f34a208cb0816f0e8472440af805200441ff815902a619bc26b849502ea162c1608e4306da01a41cd94890a5e028e0fd83a11f4d0046014852f0736513400880cb0a3e22e2037c351014500a600880130b1615bc03780ff005202dc984944d25d61de41b180e701ca22341bb80af006604d4261845f29de02340968c59026f077c689843d1a4904b615c82a0816f04dc009806f016e04b4a27813b8a464e8a09bc01300de15bc0de81cd025b0494320410f8ade0dcc1b58377037903fe03788a7002501be00983d300dd034e13a810e80df004c008806f0086032c293856f0302034c062807701fe0d541928749109503fe09d8fd8818b0f1c14e40c19faa3f647eb8777079a32ca037c06f0a4e004a037c0110026032c062807b0ade35840db804301821d2403740c58022004c065856f0b1607343bc8771037a359476593ff031214643eb40c18022004c065806301820044009856f018a010c0c08872818b004400980cb008601ec06281a10a3e148c44b87610171032e2b7858b03e5030603d80130052010c008864101860304062c0c529de0d54a0d80b2818b22e444b83250165030e2b7858b018a1c5c23c875f027205ec0fe80ca818300a40098011008615bc0c08e5080f701ec03940bd85a23e6411b8faa813f3f2c91c82ef247901ee00992eb027215bc2c5808b289a0d8c03d83650ef24c240148043002206040158527017a10d428f87490e7a1d0c47d83330c1223a4060824b1f763914170809f173503067dc91f707da030205ec0130ade149c008818100564bac09c808b289a0d8c03d80290086466c28f88fb0172092c05983251ca102e67dd8fbd05a23f02059d1f91f720bbc8fe408ba89a0dac1b1858b0ade1de497581ab06ee13c4436407ba67613b40ad40738c82004a021c04300ba1fec71492ea8087162ca2781cb00b60d8c7184029802615bc0148771289a06f402185ff07b2513a021c01300521dc41aa856f037a513402181330a1a01cc7dc8195225901ce0d081971f01010e009856f005206f4a2680ad016e0ddc1b9836f0ee20d544b28057002206040d581250986513c19680431036194c039404381f20d5405181d7240100a602b80130ade00440c08363039a223403d8355297a00a402180a3024e206a03dc1cd01ca0d8c44683a300ae091c1d98179016e0a7c9758135267612fc25c84c30ce603e403b8f431f763f0c7e28469094900a61d1856f03020d54a5e80290086049c261881b00e719cc0d081c71f85010e0218135036e01be86a81a1033a3da2021c5ff07b24baa014c4b9017e0cc41ec813480270044017864f00520e0c1cd8073002607d402b834106aa010c096807b0412070c1b0824d00de0d2c0bf828d0fcd010e12683c28027015c00983f10086091c0f6824d042a00ac03d808b05ce1e4c105867681170934045833d04ba0f3a045c273240901ce2c88029073601cc73c835480e700a4327801307e203741b1859127b60e74008839b04a2189c2e44029805e00443278057049a070c039818d0e5600a41b04073802200bc327807312ca015c1268043011616342bf85870b260d4433f864901664d2403d802a8167015c42380290a8225a4630835301ca099431a884e8117193c008802f06a22594021805700e602cc04581e9108e15640f6824d02ca1e4c1c3883c811707b4126934904e600ac04582e706b902ce2ba939b03d5022e105868f087e051c33b407380ae09340e1862f0cba05fc039836080f715fc105866680e701ec014934906aa01bc2bf94430ccd01be015812d0f260b7c09f94430d110046037864f0df61bd442680bd0a7615640dc87d70022004c1f894ef071a00cc09a808b0a51004600983f10372015c05e80430dea1bec18d801110d64cdc1aa8273028a0aa403980b301721e1c33e86ad0dda0e443b391d90c7e0bf205cc793051a161a059c79b0f261e62039c35504b2060c15a828d06421e84376879080df4b541cf948921921dc42c582970ade026406180b3037a05141bb8137078201bc039848f01fe02e4293851f00ee190429181a7093208745328fc900ee05cc0d187c70f921fac10f8a87040a2a5a10fc1730e221e4c2368a4a843b295c5338a9b0b7e2a5207fc07300de0a5c07f85af2912) (ReplayFast.packedGroup 6 0x9ec16382d90d7a041484e42d982620b4417783cd0d7a3d7c7c281c516b10aee15d82d105de3f9a162c10f010215442a7821b25a60c9a160c1b90506049405b82c1021a1fc416281c9021e4b4a162c2c103be20a2160c1b90506154405b867305825314a7094d9027a1b7c04084da829715442a781cd0392052c3b742c389d2223a160c2830a9e06e405b8673024a06e405b8081105204be0e6812f03910a0e42a82bc844f06e40de822727c2102c01e88770b62070c02a81d309ce0a0c15ec55700030dac000428383520da41bd81510506509215dd00b05aa4a120a4c0b700ae03540a482a0809b01340408b030e222b6a15acb0b0e222b72026c2b5009a2c2403981d502ca04940e6404d96125314198822b16ee020404681df021e02b40ed8cbb099a076c6588ca71766013462142b58e1a25d4102836302ca20a2151c7430c4e0a8a159c0ed168d09f60c7910b22020b3c87c421fa2a20b3c8b14111821e04440f581f383ea031c41441eb822a07cc08f81eb244a087c5b681db1951087e15082bb195107ce0f98073062e32820f9cb6303b632820f5c11f04f90446087944b02220c3c126810312b220a2088c699038207ac0fe81f3030e04544ba8863043e03542308739022218c414783a5055f0f2c0b3402f921e00ba156c2c5019e034c162834c855306747b8429f942e253c0198179877205e4390428f851e0a7c17982cf253d0a7e93582d725010a76904920b05ae481a0fcc1f922090a5e16b9146852b3e247c282f31f150a4690982d124110a3e959837d25290a3694b92b505a249e2033c1ab03ba072c0338731077a4fe4284428b96da076c65c427983be0bb20fcd0fb05a243ca08cc1f903b6046213ac181035e4bea0bdd143020b041465c417782a60f1c0bd80ed19ea05dc16182a7174e449c142410581da33d2017c105005d0146028802e812f025c017412f825e00ba139c319005d0236046802e84cb4bd401740c7818e00ba131c8bd005d09761c5802e800b0014017425b853e00ba0bac175005d086e10d802e814f029c0174259a92a00ba129d019005d09461ca802e849f0af4017424d91aa00ba125c495005d091e22d802e847b11cc0174239911a00ba115c3ff005d08a6216802e843f1394017421d888600ba10cc761005d08563af802e841f4f74017420b8be600ba104c64b005d0816a1a802e83fb1cfc01741fb87ba00ba0fac7d1005d07ce383802e83db195c01741eba98e00ba0f4d497005d078ea26802e83c34d7c01741dfa91200ba0eed44f005d0756975802e839b073401741d38b3200ba0e3c519005d070e2b4802e8383162401741bf8b1600ba0dec4bf005d06e625c802e836f12dc01741a38b3a00ba0c6c59b005d060e2b7802e830315ac017417b99720b0c15c8bab17f2104410c4121824232ba0a9c11d01350166051805905a207fa098c61901720bbc1839206823b012c086890a812718cc0494025805e0cf40d08197071e3efc8988033004a047200fc02f0c1e15ac1718637003d043e291802e8103147c017403985ae0bbc7ff4001805e0dcc01c8001015a0a6c040810f0262021c093935f0ea61d5429594550a6d04c6017852302c6147c05684b703c6130c1ef86dd110e380c6fb82d11bf5043e04080ad05210206017810f000200e42918163015a01d40408d4c821f00bc00080390a46058c28f80ad06e6043c0f184c3110e3534701809d05de14cc6fd410f805e000401c8523015a058c03b8d4d0262356a056c527005d00060178039000215241bc851f0a46149c45b8ed3015a1c1c855932902a6505c03b810e82a700041bc87490e860c02056c02f0a463b4c05682b305361d4c3aa831e815b00bc68385270a3e12dc0f190ab2652043c0d0818d02f60d4c99c4039805e00e405684c3002502b60178541037a054c28f818105361d4c3aa8277015a04fca448965058205c433981831c3238bc35b837e830700bc28f800106e60de403487af030e24742694181805e15241b987710396390c0c440ad85361d4c3aa8180807300bc291802f0a4e00bc2a081bd10d6147c9948541037e0cec0de8039015a4e8c4358d0703060636087819511ba093c130418386e60de439e8749066a01bc0bd410f9ace35bc1688d62815b00bc2a081bf037a00e43a9875512ca02b409484bf098642ac087829b0a3e04fc291827710d64e8c0b893291aa2389416a8e20820f176401740918daa07bc0e98107179e024462c4181856605fe0ec813e82f73abc6af82d51d5505a61a88a6a82cb5244017415d894607c4218415ba28e4a0c27f926482b345148a982d122b5051e0f881d9168604fc5ae88eb167504fe09f84d516b904fe0ea82950989032e17d80cb150504ee0ed8a32825b1834084d32700c208aa07fc05d025503d638e911481cf23ec19c40c5806e0312072c2cf1f0d038e3a48f91032e3f62065c11f05f62a3a064c25b0191031601e81348187492c0d0819d032e3fd4881825522b102de261802f805e078205acfcd1fa20b4404f40afa4b2490c168924a8147487416892108117492c0849242805f00bc008862880f70f1c1e580cc80cb492c1e68059a3f20f2c90e404d81da038a021c1c1041d008e94282d92015004e009802303b629aa011c0111465004e9d380118026190400892d5015e016442285790046)) (q (ReplayFast.packedGroup 6 0x444c15e803327f5025e0de81b900860fcc02c80b7012e18fc08e80e9025a02ec05186a7022d03a60dc80b7234a04349fa409780b206f404b80e9001202e409886bd03a103a602c81bd0d5e1acc05c80a2812f016408480590093012496686a72465012635e86a3245d010e02c80b70086228404b8109009216bc0dc81bd01d204b409292292582171c93f83cd00d904b635e86a3245e171c907830705a23f142069218824b1aac91592270eee171c9058cf901da3452074c059016e010c4508097021201540dc81bd024a4b1c91692c50292171c13c80e8824b016405b80431142025c08485af037a049435392330b8e02ec051412580b202dc02188a1012e04242d781bd259a171c05d8117a51a0b44955410981ce042434d86b32469042607392c70d4248b2073c69d0d6e1abc91440978372015448f85db0bba1a4404b81f700b1025e2ed85dd0d2206f402a891f0bc2177c021805903720c3c8e5928b20de48cc13582c9174a2e9a024c1d300920dac1b48363008616c42d9805503720204340809710520754132821b0fae116204bc5b10b6601540dc81cb02f24b4c094404983a6063402a80e70092025c2d885b30372078c41481e1039622a407fd2d3057903a602c81b9037a1bac08b80ed251a4844353928481cf01540f1805501fe20a204bc05503c6010c0408681077220a2021c04300aa07043c5836301aa078c4144043831a02dc6cb809701d206e41398017077e07043aa85b300aa04ac72c837506ce0dec021850509b5025e02a8049016e365c1df80570eaa16c42d981b904e607f43a08309012e049c0738459012a3a32073c5b30eaa015402481bd016e09cc3a08d9700ae0c2404b8081031a07042ab808309b5025e0408055037204ac19388b3043501660dc81bd012e016405b81091b2e039a084c055016e06e40de809721560754092409780b206f405b8055037233d410e81090172025c09680f9816e015c1ac80f8825b016408481bd016e01540dc8cf5043a02e404b8009030a14ac086937c812f04b43a4809703a104b603d808b109e07fc2348356821302dc02c81b9023a4fb4084867326fa049602b852a821306e405b8059023a4fb402b80c183be14aa05cc055037a04b202cc081037a01640dc8055021e042202ec0ed03fd01660de80b900ba016405d821d0182025e1e6804680bb06e40de805d0816016405c80b7024a04bc02b8caf03ce025c008934b278a2b1a04bc0b7037206f402a803707be025c583412f816e06e40de80550a5642ac0ea409783aa055404b40ff8016005c125866f01fd04960de81b90016094a084c3f307ea16cc2d8800f09b604a202ec0b900b202ec02a81b9016e06f402e852b03be09e49848119258a4aa4168928a80bb06f405c80590176074409381d3031a015405b8057195e07743bc81e700ba2b1c06c85d4817701540de810880b301640de80b70372015409280b901020a640e881270176184c3a087270baa0a9c0578bff068e2fc205dc1bd016e06e402a818d03a6049402c80b901020a640e88127023a0a6c087861711f20a14097818900ae32bc0ee81e10ef2079c05d829f0772013491b4189837202dc67a81bd05160614076928a825f52a4097852a80b302dc0dc811d00b252a4117852a80b316bc2dc8207016e06e408e810f010202e40de8125040209dc02c8617045e06141138189044a1a12117c0b9016e06e4100818d037a01540e98125195e079c1e68047024e1de45834059837a02dc0dc81250e8232bc1e683cb00b247f2113c0b7037233d40de828b030a061c42f8286840f081c105420180aa06f404082988253074c0c6800d0016116402482bc824b16bc073c10f07e502e605c873d041502e602a81bd043a06e4060812b086a02e2060c1bd024e03040df81c903c20ee404080e68183015405b81bd021e020c12d852a8173043c3a4873d231201ec045806503fe0b54049c0c11f7101560e9818d037a02e402a85b9012602042044093817201542dc85b10252089c0de8125008e02e40de8129044e01542d885b9024a024c0e8c2bb254649bc1838ff48127024c011822e812704a405c81b90126089c0de820126fe01542d885b9024a06240e886ab045f0f3410ec0b7195d0746098922683134b0495282d1250d049605b81bd0c5903763bb8cb281730a0c05c8129016e06f43a489050589036611781e08173020405b82c10506089c0948125037a087405c8141020a1dac06c818500ae03740f080f90772062403481d1002202dc0ebccaf03ce2c1a0e8c2a100461754098869d245106160dc80b70232077c375852b0c8614da082c5510a9e0b0a06cc1290582089c10e81bd04020a0c05c8141024a03640f083b9021e23ec082801102c1041609280dd016e015c07c812910a60f3465781d70d7a1db206cc1290582089c10e81bd04020a0c05c8141016e061c00d818500d207f409f81d103b6043c2fa92d303be16cc10b892e8173087405b82c10506089c0948125037206f40ee80b90402046c27580d9027a52e426d817b020a04fa05cc1bd0252089c05c812503ba06e405b80230a56077ca54811880471adc3598022817302e409881952265087614181bd08124ca42dd8017021e136a0bdc20b043a4fa2082c105079a0b1c0988582820b04140e2826102620b6435e817a820b) (q (ReplayFast.packedGroup 6 0xbbc933402380460c1c1688fec807745240ca8fe0805f02b40cb81a11eca00bc85a8059007500be0d081971eca00bc01dc03b216d00be0cb81a11eca00bc02a82f320ea057a017c061006e00ba02cc2d7059e057c4e890b280ab065c859404f809e0b5c17990f0809f43f416790f4809b435c16790d8809301dc0238371061a0e9a023c30b1ee100e6023804900720a3417982d724d900e601d8038809300e4023804d0092403c48891b1046e4792024c039009a403c024804705ae0214488823723d10136023804909ea013401c818f009e0b5ca139156809f00dc19c9160809b440416b910a809300e401b8047001206349b3810f006e00246db81dd00fe005c08080e106760f7c43681b71cda012435782f08093446c0c7916e8073011c01c804904060b441778fe4807300e47f982cd252d012608780090b8e03840248ff3255a01d40cd86af151e44040db90aa8093171c070900f06760bbc6bf8d7d202e3d4c7d186af04e201240208f7903aa063c0d98f8f1572013445a8020809b01040e9818d08ea06dc2ab850b06e204148e888c68093171c07082ef202e1abc34983f5202a1a440db8048808f4a84023900905aa0b6c94192b5031a06540cd9169222209a427a804102720cec4364047a54200ec95a82cf250600dc9158047222213d480791c527e208c48f74047808e063c8b4404780764ad41679427250500ee0048086804b023c11682f705b649b2003c00901020ea4023803b00b2013c02a80250e921d0407d828d000e0dfc1a98083009a077c039858116b101360878e6d195e079c026405983ea031c2954055808e002402785a5195d013e023800903ae048403982ea8077011c004810f00760452023c1f30102002408883a9021e04540238055009e009435586bd0d6e0164036927080b300243a4805d032e45748af811d00b10176928924f0c0601662ed93ed04524c8a012c08100120094029874923f5013e00485a5079a1d2402740558012043c0f540538012013e148921e808f02040048111021e047c09082dd03d61e5c3ce824d27b6343201dc0090302083c04083a9021e031412e83f9008e091a003c1d718b2020436e8009021e077c0638073011a2f3c67a8115051613342af80ed029e138c41a8825009e0264091813712b2536401d87430e8e1ce4003829d02b6014c136846e80a70b5c090926f079648e2027d309026d011e02381f5017e14aa023c0470dfe1a42023c009003a00c40918047021e4f841d2804f0bd6014c3a3823280a716bc02f80d901820462027c009003a00c40918047021e4f841d288a10bde0a3c02488f9054e175460e40498eba3492023c8a10bba0ce434881dd27e20a9c60e8caf0baa076c262401d8012043c11e88a1003a177c2ee8749055a032406980a70d22055c67a875d1a5e0174665401d91420072021c2ef05ae3dc200ec00901f6043c08a80bf003a075a019d2a3059a3fd2004c10f0011007600e8109009100b60e181d309ce0af2011d29b05aa400a004c0b7037a00240288022805705ec9824023804602dc0dc81bd02a60022011c009037a06e402183f3005a008c919920d0e92213c0364023805a01640de81b900860fcc00480230d3a483c3a49201079601b2011c02d004606f40dc804307e6002402a80cd2422413c0938469194200cca248bbf04e200aa019c1d300aa06e40ef841125b61ea2016c059004606f40dc804307e6002402a80b7005a1adc3508389251a049c3a4817724c100b602c81bd0372010c1f98009005a1aac945874907d201b2016c023037a06e402183f30012015405b92a5250e0b5480681270e9205dc92d40238012015483a84350255002602c80970066002405c801d803a042491340098066025c0de81b900860fcc02c8047003a0024011900324fa0b5494d401d82124b1435592c08013049c02381d3031a06f40dc804307e600cc04b805900aa03f400480f909ee1adc8359285254642a41378469005a022402980a90f6a029415e94f9235604a400e8095014645ac0e2891b1646013c0ef82850822044c88940a580aa41ac07e81272152022405487b50f7a0164052916b038a0ae406d4047837a06e402183f30066025c02c8055245a489c826920b008e039c234812701f2426406f80a50175037e04b8127213201649168033244e039c07c8055209a06f40dc804307e6482c2348e9103a60634a7c8129014602ee89981c516c5028e0de83388067025c0de81b900860fcc02c80b7023a03a442a8033245a482c05d8047024e06340e990990146029415e863304fe19b2052c507028205d2051c0eb03ba07145b680ed16c500ce05b81b9023a02ec42a804301d2025c0de81b907e6016405b80330d560f3494e927f05aa40140c681d3024e029408687f10cda18cc15e92d304be077405140a580b200cc3558097008603a40de929d03720fcc93f82d5200a049c0e9818d079a215405b86710ce6170431982bd02964b4c12f80a396da03b45a74033837a06e402183f310aa03a405b809700aa03f4963906b03a24a8c0938807215206340e980890526014c06f87bf0f821eb440a840709fa00cc33885c10c660af496984db0b8604f43a0887c8067015404b81bd037241ac09390a90112074c0c6804307e64a1401680b704f2215407e8267021a029433681b30c66) (ReplayFast.packedGroup 6 0x439c16790e8809b007c00680ad009a0e3c0ce804f28620914042404d803e0034056819d009e0134a188061048a4312030c2cf048a431a02acc43087a330a018c0ad00620ce200fc00d015a0204050801f026a04cc2868063033a034200fc055015a003407d8743003e011a025c10f020653640b140478bb61f8c31681e90095007e056800d01f61cf4012874302ae1b6c06480a10d8a082c02c807b008e007a02ac0ad001a03ec064874302ae008c3ae8691062a0282024c0a3079232c2023c0cb008e05a417f819f1941011e67c82ff1525010627982ff091d00f67bb910905b643fa01bc60327cd003642a80ad021e00cc004833b004e075404e8033000206340e98855015a0204087800d0772072c01b805d08ea02ea01bc001031a074c056810f2312177c0db84750aae2404969400d8066074c00480ad0102043c00680612661003605680330012074c01b8855004e043c19d81d50b8e011c8078081007a0104006800b11f62032020c033031a02b4040810f07f21a4c1fa874b08ea1a0439693db0c5e4d0201ed2db03ba07340f6836d051223ec5e9870500de02ca01bc037113500ce0568033037e010401e808f27b500f60408033007a06fc024805500c323ec0e481cb077a3a0a02ac10f010202b442a8033007a06fc0208049020e0fe4a4f83f50412015445080f103dd01560c085b3037e11ec24488cb25a6136c1de91bd039100f601981bf008202b401e4041815a043c0309188807b06fc1dc8003039500ce056810f00aa086401e8033017e025a019c10f015a015401e93310306083c3728047008201ac043803280d705fc1da404180d600f601e804103a9015604e8049815a043c062806b000d011e040810f015a0152021c081015a181a01dc03b228a0a047c4403b81520b6c17b9142806b087c8ac402d85e60b3c8aa4021815a021a00fc0250192033c2fd86ab0eee1e8c45793fd06921c4a00ec29702b1000e040810f0006034c0878003006a01f400e81d5003e0d4c01d8381284e01dc0248047005a008200ec003284e00ec1c08035003e00740878033064a0d4c3a3807d201e00f443b821500461a44195807705621e2411a80470eba042c54a814f14c1007e087803b000600d4047801d201e007c01e83d707f216cc2d785b125a62284397832f0f65007e087803b0702000c01a807d284e0754021802d003d010e9f18021008e010c0d090ec805b08f40c082090926006c12e401f8006509c00e8035021e01f401d808f201e00b498288a1003e1eca01dc10f000600d403e900f0122030439b86930302029a016c0cb005a00ea048c091021e000c6c9803500fa509c06680d384ba121c0534091821e000c01a807d003a403c10c81d525aa08ac43b809080fb403c13484af073601f2066c6cd009103061a983048177155c05cc88f054a1d2a021c04700860b3487d408f83fa00d202bc2b5162100d60408057047a00d202bc003021e060447d83f4806b00d4001810f11f612a201ac003021e00f49f083f90b664b4c0838081006a12240df8186806b06ac0c3401d8006509c0878135007a0fe42d992d327c200d4099810700c6054424481c110ee00f4035801c806b143ca1085af011d000e05c80bb0672518401a800300ae364c029804f033a022446080998132073a001c0831c36518419c8d93017600d402780530182073c6dd80028183067404483250133026411082f305ae468a027c04f03f102ee9ab80b99b2603ea05bc29505a60c1c1669144815303947c24033816e00cc05482db201502de95b929905de4002054c2d70065029e00d80a5837e068a044c08901ed028e004805980b20cfa029c00900a60a7416782f3242902661248220812f002434a408981120b3c1799246812b0c0c18283992891023e00480c507f1022691e82d7247101d648b80618302068a02cc059059e0bdc7de40599f760b6c903403b85523f3a016c19b034243aa011c03b005a008c069810f23120604998803d104e068a01dc023005a00ec7f68ff905ae400a01dc03b059a0b6c94d403ba55e0bbc9484027831a074c85584f5090611d402c82bc804701dc01190030e92009c011803b2005017e087806c80773f4c80883cb201a1cf4070820b01b9009e01190030d920142011c02d004e1864011803b036e42ac08d810f00bb06340e983f507e600342d985b1118a116415e403b80760e140168619004606340e98d730012009c264848308ea23fc2ab80591eea0754108403b805a1864011818d03a635cc004802700761324241847511fe155c015811b00b3010409e886d27f500ae96982a5005500ee0168619004606dc2058fc304923e7a016c027005a017c01d800903a6063402c90031ae6364c0c5806701c2046c030805d036e0204087801480c306348db934f002e002c0e3850902c2241c436405da0220024127900d070a1ddc54781d9170901666c98307059500ee02f802d047e095a016c02d00b24f2c01d91eb0476489a01dc05d0075017e040860680bb177c303932d0016071c1fc402d805a01667f0808100b100b6166803b00ba0f44013802d00aa13d488381911b26457202ec2cd004e143c02e802d06450176855811a80b3043c02ad329081216bc188402d831a074c23a802d057a140c9948409002e28e201dcd930075008e011927d1fc2)))) (q (q (ReplayFast.packedGroup 6 0x21b426d8479057900f694e830724d100ee01d80871fdd00ee44b86dd1f6640141208fd4805f003c00680ad005e00d496382d1251900d61e58024805f495c168923e804b007c01081b7001229ac65781d903ca2d4457180d52986035a007c0210012007c0db87430e7a0094105800f005e00ec10980351faa0f2c6598caf033a1e3c7bb804b196100d60108009003e06dc39e80250416003c1098081015a181c00680350342492201ac2d5034248fa017c00f0e7a00941058081015a007c0108607001206dc006821300760e22007c0ad003e00840db8905001e008400f8081006a00240c0810f005e004401b8a6b03ce287a01bc1e503e22b8a017c01b110a0272007c7430042007c01a8037005e11dc34881d3001e01e439e80250416020400f80210012069c0db8181021e02740f1825b10da1d3424b803d028e0ed2007c7430042007c056873d004a00bc23b86910002074c13a820b036e0024007801700fe0c9c0fd806b007b02040568607001a01ea01bc081015a00840008009021e15342a892d309b6086c007801700fe0c9a01ac081015a007c01080010012043c23c802f0aa24b4c26d821b002e0834193402f83a606041414025815a007c01081b700a1008604080ad005e181c39e8743003e003408780350042031c0fa8187003607f49b083af0142055c01280c900de00fc022862709a2012410b875d060a008c15581b1006e01543bb803c807f02b40038021803e06040408035004202940c340218082011401a803f00d2020419480ad001a00bc303802101921d0c0ab80a10e7a007c1a88cb10eba008c392820907cd0106017803f0c1202b4006801f013601d201fc1fd015a0034040802f0c0e00d401080c901421cf43a1801f021e00fc07a933d06664b4c1b2814300820d441a7890280830604310872525a21cba01fc1fd015a0034017802101921cf43a1801f021e0db41b183b7028600fc9698041076a05b402c4041805e1cf400f8181001a188439292d1054500fe40589050a7a19943828058806b00d401dc0ad010e07cc00f4035810202b40178607001a00ec0cb80a0805f0034056803501f6364c01780b6806b0204056800d0dba00d4001801c806b003405680810dba065c044402f832e0b92016c0ed0059007e01a80ad0102007c44b802f1f4d00b60168b4e806b010c00f402f803e020436e401f815a003400f803f00b601343a1914d005e00d402083cb00be011c34881672291017e39e800d229e1d0c8a6804519621d748a486c5041603748a5405b815a00bc00f800d007e00d402083cb015a017a020d13f227a0b3c89d403f809a00bc00f808100b600fc032804100da0c4a03bced3282d01be05080c90792028a036c73d0e860034056817102e601b402581e7155a2a7c0fe8337155e1bcc3c980c88083019401f805b009a1cf400f800d021e01bc0368041101e058a037c00d010208e40ff83b90f06490a032c05b005e007c056808100de01dc11c83b90f06019416785a480ef0204037803f062501be056810f02e205cc03b804105662db2020c04d015a0034017873d00b601bc05080c9004a06641e484ff014601047f4406f809a00fc02d873d0e8600bc00f800d015a043c04182391cda09f41b684ff012a01bc032407782e200fc02d801f00ee06fc2d14077815a043c5b680ed03ce2a8a01fc05b009a1cf43a1802f003e00340568081021e01cca6c806102e22db401f80ed02de2da40168337092e03242e586f3294a2cf201fc04d005e01cc087808100c205c45b6874329b21cf400f800d015a01dc0b78b690ac200fa03bc00d0e7a02040308073021e05c45b68173015a157c01f8b4880db01b427f9239032643c2036d241032643e201fc4cd0c320cdc24b806d09c620d440f803f0de6059201fc0a1004a066427f803e80db05140b2405b805e020402d807300c205c45a84061811a069a02dc0ad001a007c017804d00da016c3a1800d015a043c0a281930362028404a836d0471016e0df819703920284030805b282d01b6026873d0e8600bc00f800d015a043c036817108622db45508b4f03fa125c266814d034a15940768b5d04b2138c3a8858516b620bc41c83970a721f3c0cb81b508ba48ea036c081062500b60b78b6903fa1e4c5b5401d82b200b400e404d805e02b40068089003e043c0cb8035079601b400ec01d228500be03b801f001a02b4017807d009a44ec1689140809b00bc03b80ad001a065402680b480fb00bc03b8009015a00349239239060e021c7e6402f815a003400f800900ee01f408781a10796065c0ce802f001201b45358f8503b2341c5a8805b03b901f605780c3032e4544168916a80ef002405684c9008a007c006810f0e861b2c043807700f7022c0d080e280ef008c031807703fe07c40768a8280ef01b403b401f803e002405684c9008a01ec026800d00fa1d0c365802300ef01dc7e58fe7055e3f8a03ec1d1013e0f2c53581e500262b8a03dc01f009a0034056810f00f603bc036407b80f61cf400f804d001202b4079820b00ee024a03dc01f009a0034056807b00bd018e65481f1151101360048020806300040c681d30102043c05c82bc803f02b400f8087003e02040188a17037e0a7a018c01f001a02b4087804d011250c401882b703aa01840d8870b103a0f342314061a1d6) (ReplayFast.packedGroup 5 0x40028749015a000a000c009015a0204087818d03a6000436e80172652002c00a81af035206b431c8ed30031002600480ad010e003c0088013000a218c08780ad067607543a385c70d22403c004817d03a61d24040801b001a0c9402e81b7068a173200dc33b03aa002403c81dd057e0d140db8e8307e9004e056810f067600240ea809c80230024007817d031a074c00287470e821d240568081021e0744009806129b222ec0ea816506ca0d8c01c82050022007c00d9353057a4b4c1f38ecb036e121401583b5275204240114013801e074c00480050e8e1d043a480ad0102043c01c809d10c600841a983b903960c94012801321a243f41218f6e804b06c40f888868043069c01080250026053401381f115de1c4456b402794521c4450c401380260b5417790f4804b009487e8f6f060e43c2012c19b1fe2137c7ed40218726079402b401f803e151c010818f1edd004e7b982d11ed9003e00287410e9202b4040800f007200240d38025003e004c0104025800a0204087802506a61ebc99c80111da500960b1886b00224e92009c081000a1d1c0258749015a003c0e88009034e043c0ca81711fd63f6c00981fd06a6058c008813f16da06dc016401382d60014056800903a6043c01282f50026027476980bd00f200a2012c355000900868aa8f87060e450a00fc4ff04c20bbc1688f84801f02ac013400d831a074c47d818707f20fd40d585b308ea03fa002c021003e06dc0e98005001a07640f8800f0e662d42007c025004200240be800f003e0604040810f006211e444280110035009601b800d80420024535801f004206dc0048a8f000a19e424c810f03ce018c50f94c325aa2a44520879d044500160108009001a00bc0ec81e503e200945a88ae3000a32ca017ca9314d6035409d400d8042002400f81b7015a00d401d802f001e074c00687750426009453581db03ce1e5c519803d143d00960568021001200d400781d3001a07640f281f116a22b8c012803d80f200fc15d403b951e07c46574035821e0204056801f0042005c0078009001a00ec01e8045008600d40208fcc808b02b40108009021e020400f8017018605f4007869d0d46491c94d819708ee00c48aa4043803e00840db8009151e4ea40f880d51999010605680210012043c040801f002e00340db800f0076030c0e98775042600d492386a3151e07949d481f100822baa01ac081015a0084004801f021e005c01a80c2808301e401fc25504a100f604080ad001a008400f800f021e005c03881d1006a491c1839238807700f401d40178002074c00481811b26019c9948409013a005c00585bb0352)) (q (ReplayFast.packedGroup 2 0x3636e800b803a063c0274009800200143a480ad010203ec1d480050e9200040568009016e020407d8897001a002c994400d801200040028749015a02040df886300e6072413181a3016206041a280cb0375002e00287410102043c0d3809d02ba0d4c174886b02c9002600080050e9203ec0568d928007) (q (ReplayFast.packedGroup 1 0x1a001c003001200040028749015a020408780770019001e0408003000a02b400480010e92031c0ef86dd000e014c00586d50dae50bc9d085e70131) (ReplayFast.packedGroup 0 0x180010065000e0568009010e00143a3800329b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32855 : (runProg 6 (evenMask 217) (s32855,get4 s32855 0) p32855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h76 h80 h84 h88 h96 h103 h108 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32855 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,(R Z6862 u128 128),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4696,(R Z7639 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1786 u39 39),(R Z5540 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),Z6210,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3852,Z7087,(R Z190 u84 84)⟩,⟨(R Z1142 u88 88),Z4867,Z7756,(R Z1142 u88 88)⟩,⟨Z1962,Z5670,Z1962,Z1962⟩,⟨Z2815,(R Z6450 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z356,Z4163,Z7263,Z356⟩,⟨Z1355,Z5160,Z1355,Z1355⟩,⟨(R Z2212 u44 44),Z5801,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z2984 124),Z6610,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z557,Z4419,(R Z7500 u128 128),Z557⟩,⟨(R u93 Z1499 93),Z5305,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2385 45),(R Z6026 u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3235,(R Z6767 u88 88),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z6903,(R u65 Z31 65)⟩,⟨Z962,Z4761,(R Z7662 u88 88),Z962⟩,⟨Z1830,(R (R Z5565 u39 39) u103 103),Z1830,Z1830⟩,⟨(R u124 Z2659 124),Z6256,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z263,Z3880,Z7139,Z263⟩,⟨Z1193,(R Z5062 u96 96),Z7785,Z1193⟩,⟨Z2044,(R (R (R Z5717 u39 39) u96 96) u103 103),Z2044,Z2044⟩,⟨Z2844,(R Z6486 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u16 Z373 16),Z4220,Z7309,(R u16 Z373 16)⟩,⟨Z1388,(R Z5211 u96 96),Z1388,Z1388⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z5830 u39 39) u103 103),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3031 124),(R Z6670 u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R (R Z4523 u39 39) u96 96) u103 103),(R Z7521 u128 128),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1535 93),Z5449,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),Z6068,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3284,Z6803,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z6966,(R u65 Z70 65)⟩,⟨(R u20 Z998 20),(R (R Z4805 u39 39) u103 103),Z7695,(R u20 Z998 20)⟩,⟨Z1856,(R Z5606 u96 96),Z1856,Z1856⟩,⟨Z2742,(R Z6356 u88 88),Z2742,Z2742⟩⟩,⟨⟨Z289,Z3992,(R Z7203 u88 88),Z289⟩,⟨(R u20 Z1213 20),(R Z5104 u96 96),Z7833,(R u20 Z1213 20)⟩,⟨Z2075,(R Z5741 u96 96),Z2075,Z2075⟩,⟨Z2860,Z6524,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z447 65),Z4318,Z7347,(R u65 Z447 65)⟩,⟨(R u20 Z1415 20),Z5242,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2316 109),Z5922,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6718,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z722,Z4573,Z7553,Z722⟩,⟨(R u93 Z1595 93),Z5474,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),Z6114,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3385,(R Z6823 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,Z7004,(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z4836,(R Z7729 u128 128),(R u93 Z1082 93)⟩,⟨Z1936,Z5637,Z1936,Z1936⟩,⟨Z2774,Z6410,Z2774,Z2774⟩⟩,⟨⟨(R Z324 u39 39),Z4042,(R Z7234 u88 88),(R Z324 u39 39)⟩,⟨Z1322,(R Z5139 u96 96),Z1322,Z1322⟩,⟨(R Z2157 u44 44),(R (R Z5767 u39 39) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2928 113),Z6560,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4356,Z7375,(R Z507 u76 76)⟩,⟨(R u29 Z1483 29),Z5271,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),Z5990,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3180,Z6740,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4626 u39 39) u103 103),Z7599,(R u16 Z786 16)⟩,⟨Z1712,Z5501,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6154,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3563,Z6843,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z6872,(R u1 Z18 1)⟩,⟨Z883,Z4718,(R Z7644 u88 88),Z883⟩,⟨(R Z1812 u103 103),Z5544,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),Z6218,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3856,Z7093,(R u1 Z195 1)⟩,⟨Z1146,(R (R Z4876 u39 39) u103 103),Z7761,Z1146⟩,⟨Z1968,Z5675,Z1968,Z1968⟩,⟨Z2822,(R Z6458 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u16 Z361 16),Z4184,Z7268,(R u16 Z361 16)⟩,⟨Z1359,(R (R Z5171 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u108 Z2220 108),Z5810,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z2988 124),Z6618,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4434,(R Z7504 u88 88),(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),(R Z5420 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),Z6034,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3260 u128 128),Z6771,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,Z6918,(R u1 Z36 1)⟩,⟨(R Z984 u84 84),Z4767,(R Z7674 u88 88),(R Z984 u84 84)⟩,⟨(R Z1840 u44 44),Z5577,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2666,Z6270,Z2666,Z2666⟩⟩,⟨⟨Z270,Z3884,(R Z7162 u128 128),Z270⟩,⟨(R Z1198 u88 88),Z5068,(R Z7790 u128 128),(R Z1198 u88 88)⟩,⟨(R Z2052 u39 39),(R (R (R Z5725 u39 39) u96 96) u103 103),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2848,Z6494,Z2848,Z2848⟩⟩,⟨⟨Z392,Z4226,Z7314,Z392⟩,⟨Z1400,Z5218,Z1400,Z1400⟩,⟨(R u108 (R Z2290 u76 76) 108),(R (R Z5837 u39 39) u103 103),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u124 Z3035 124),Z6680,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4532 u96 96),(R Z7530 u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2499 49),Z6080,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3319,Z6807,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R Z6973 u88 88),(R u1 Z90 1)⟩,⟨(R u20 Z1002 20),Z4814,Z7701,(R u20 Z1002 20)⟩,⟨Z1860,Z5610,Z1860,Z1860⟩,⟨Z2754,Z6368,Z2754,Z2754⟩⟩,⟨⟨Z293,(R Z4008 u96 96),Z7207,Z293⟩,⟨(R u20 Z1219 20),(R Z5116 u96 96),(R Z7842 u128 128),(R u20 Z1219 20)⟩,⟨(R Z2079 u103 103),(R Z5746 u96 96),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2872,Z6533,Z2872,Z2872⟩⟩,⟨⟨(R u12 Z462 12),Z4333,Z7357,(R u12 Z462 12)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R Z5250 u39 39) u103 103),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2320 109),Z5960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6722,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4588,Z7559,(R Z772 u80 80)⟩,⟨Z1624,Z5479,Z1624,Z1624⟩,⟨(R u113 Z2521 113),(R Z6124 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3433,(R (R Z6828 u88 88) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3818,Z7024,(R u65 Z128 65)⟩,⟨Z1096,(R Z4849 u96 96),Z7737,Z1096⟩,⟨Z1943,Z5648,Z1943,Z1943⟩,⟨Z2778,Z6418,Z2778,Z2778⟩⟩,⟨⟨Z332,Z4124,Z7239,Z332⟩,⟨Z1333,(R Z5143 u96 96),Z1333,Z1333⟩,⟨(R u108 Z2165 108),Z5782,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2946,Z6570,Z2946,Z2946⟩⟩,⟨⟨(R Z511 u76 76),Z4367,Z7386,(R Z511 u76 76)⟩,⟨(R u93 Z1487 93),Z5283,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2356 109),Z5998,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3202,(R Z6752 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R (R Z4633 u39 39) u103 103),Z7610,(R u16 (R u12 Z790 12) 16)⟩,⟨Z1735,(R Z5521 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6170,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3570,Z6848,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R Z6877 u128 128),(R u65 Z22 65)⟩,⟨Z927,Z4732,(R (R Z7651 u88 88) u128 128),Z927⟩,⟨(R Z1817 u103 103),(R (R Z5551 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z6238,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R Z7107 u88 88),(R u65 Z232 65)⟩,⟨Z1155,(R (R Z4881 u39 39) u103 103),Z7771,Z1155⟩,⟨Z1973,(R (R Z5685 u39 39) u103 103),Z1973,Z1973⟩,⟨(R Z2836 u103 103),(R Z6470 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z365,Z4196,Z7281,Z365⟩,⟨Z1370,Z5177,Z1370,Z1370⟩,⟨(R u108 Z2225 108),(R (R Z5818 u39 39) u103 103),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3018,Z6654,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z567 12),(R Z4470 u96 96),(R Z7509 u88 88),(R u12 Z567 12)⟩,⟨(R u29 Z1507 29),Z5434,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2424 109),Z6052,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3267,(R Z6778 u128 128),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3708,Z6948,(R u65 Z62 65)⟩,⟨(R u20 Z990 20),(R Z4773 u96 96),(R Z7680 u88 88),(R u20 Z990 20)⟩,⟨Z1848,Z5588,Z1848,Z1848⟩,⟨(R u113 Z2708 113),Z6278,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z277,Z3889,Z7177,Z277⟩,⟨Z1203,Z5088,Z7804,Z1203⟩,⟨Z2067,(R (R (R Z5730 u39 39) u96 96) u103 103),Z2067,Z2067⟩,⟨Z2852,Z6502,Z2852,Z2852⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4234,(R Z7335 u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1407,(R (R Z5227 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z5856,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,Z6692,Z3043,Z3043⟩⟩,⟨⟨Z671,(R Z4546 u96 96),Z7537,Z671⟩,⟨(R u29 Z1565 29),(R Z5460 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z6088,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3333,Z6813,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,Z6983,(R u1 Z100 1)⟩,⟨(R u20 Z1006 20),Z4819,Z7708,(R u20 Z1006 20)⟩,⟨(R u108 Z1864 108),Z5621,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2762,Z6386,Z2762,Z2762⟩⟩,⟨⟨Z297,(R (R Z4018 u39 39) u103 103),Z7218,Z297⟩,⟨(R u93 Z1286 93),Z5122,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2889 u88 88),Z6540,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z478,(R (R Z4339 u39 39) u103 103),(R Z7361 u128 128),Z478⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2324 109),Z5968,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6728,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z4593,(R Z7572 u88 88),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5486 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z6132,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3495,Z6833,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3826,(R Z7033 u128 128),Z141⟩,⟨Z1114,(R Z4855 u96 96),Z7742,Z1114⟩,⟨Z1948,(R Z5657 u96 96),Z1948,Z1948⟩,⟨Z2783,Z6430,Z2783,Z2783⟩⟩,⟨⟨Z347,(R Z4146 u96 96),Z7248,Z347⟩,⟨Z1344,Z5148,Z1344,Z1344⟩,⟨(R u108 Z2175 108),(R (R Z5790 u39 39) u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2968 u60 60),Z6582,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4384,(R Z7489 u88 88),(R u12 Z519 12)⟩,⟨(R u93 Z1491 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z6010,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3208 u128 128),Z6756,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R (R Z4643 u39 39) u103 103),(R Z7622 u128 128),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1756,Z5528,Z1756,Z1756⟩,⟨Z2575,(R Z6188 u88 88),Z2575,Z2575⟩,⟨Z3577,Z6853,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,Z6887,(R u65 Z26 65)⟩,⟨(R Z933 u84 84),Z4756,(R Z7656 u88 88),(R Z933 u84 84)⟩,⟨Z1822,(R (R Z5560 u39 39) u103 103),Z1822,Z1822⟩,⟨Z2628,(R Z6248 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z247,Z3876,(R Z7112 u88 88),Z247⟩,⟨Z1172,Z4900,(R Z7775 u128 128),Z1172⟩,⟨Z2030,(R (R (R Z5709 u39 39) u96 96) u103 103),Z2030,Z2030⟩,⟨Z2840,(R Z6478 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z369,(R Z4212 u96 96),(R Z7289 u128 128),Z369⟩,⟨Z1381,Z5186,Z1381,Z1381⟩,⟨(R u108 Z2269 108),(R (R Z5824 u39 39) u103 103),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3026 124),Z6662,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4514 u96 96),Z7513,(R u12 Z573 12)⟩,⟨(R u93 Z1531 93),Z5439,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u108 Z2466 108),Z6060,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3274,Z6797,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R Z6958 u128 128),(R u65 Z66 65)⟩,⟨(R u20 Z994 20),Z4799,Z7688,(R u20 Z994 20)⟩,⟨(R u108 Z1852 108),(R Z5601 u96 96),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2720 113),(R Z6292 u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z285,Z3982,Z7182,Z285⟩,⟨(R u20 Z1208 20),(R (R Z5094 u39 39) u103 103),Z7808,(R u20 Z1208 20)⟩,⟨Z2071,(R Z5734 u96 96),Z2071,Z2071⟩,⟨Z2856,Z6514,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z434 65),Z4251,(R Z7341 u88 88),(R u65 Z434 65)⟩,⟨Z1411,Z5235,Z1411,Z1411⟩,⟨(R u45 Z2312 45),Z5864,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z6712 u128 128),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4556,Z7543,(R Z718 u80 80)⟩,⟨(R u93 Z1591 93),Z5467,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),Z6096,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3375,(R Z6818 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R Z6991 u128 128),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z4825,(R Z7722 u128 128),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),(R (R Z5628 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,(R Z6402 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z308,Z4023,(R Z7229 u88 88),Z308⟩,⟨(R u93 Z1299 93),Z5128,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R (R Z5762 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,Z6552,Z2893,Z2893⟩⟩,⟨⟨Z502,Z4348,(R Z7369 u128 128),Z502⟩,⟨(R u29 Z1470 29),(R Z5264 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R Z5982 u88 88),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6735,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4608,Z7585,(R u16 (R u12 Z782 12) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5494,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z6146,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3531,(R Z6838 u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z174,Z3843,(R Z7083 u88 88),Z174⟩,⟨Z1131,(R (R Z4860 u39 39) u103 103),Z7746,Z1131⟩,⟨Z1954,(R Z5662 u96 96),Z1954,Z1954⟩,⟨Z2787,Z6438,Z2787,Z2787⟩⟩,⟨⟨(R Z351 u103 103),Z4156,Z7255,(R Z351 u103 103)⟩,⟨Z1349,Z5155,Z1349,Z1349⟩,⟨Z2182,(R (R Z5795 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u124 Z2973 124),Z6596,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z550,(R (R Z4392 u39 39) u103 103),Z7493,Z550⟩,⟨(R u93 Z1495 93),Z5293,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),Z6018,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3228,Z6762,Z3228,Z3228⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4659,(R Z7634 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1762,(R Z5535 u96 96),Z1762,Z1762⟩,⟨(R u49 Z2579 49),Z6198,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3595,Z6858,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,Z6869,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4702,(R Z7641 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),(R Z5541 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),Z6212,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3853,Z7089,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1143 u88 88),(R (R Z4868 u39 39) u103 103),Z7757,(R Z1143 u88 88)⟩,⟨Z1963,Z5671,Z1963,Z1963⟩,⟨Z2817,(R Z6452 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z357,Z4164,(R Z7264 u128 128),Z357⟩,⟨Z1356,(R (R Z5166 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u108 Z2217 108),Z5802,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z2985 124),Z6612,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4426 u96 96),(R Z7501 u88 88),(R Z559 u76 76)⟩,⟨Z1500,Z5308,Z1500,Z1500⟩,⟨(R u45 Z2386 45),(R Z6028 u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3237,Z6768,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,(R Z6905 u88 88),(R u65 Z32 65)⟩,⟨Z979,Z4763,(R Z7663 u88 88),Z979⟩,⟨Z1831,Z5567,Z1831,Z1831⟩,⟨Z2660,Z6258,Z2660,Z2660⟩⟩,⟨⟨Z267,Z3881,Z7140,Z267⟩,⟨(R Z1195 u88 88),Z5064,(R Z7786 u128 128),(R Z1195 u88 88)⟩,⟨Z2046,(R Z5719 u96 96),Z2046,Z2046⟩,⟨Z2845,(R Z6488 u88 88),Z2845,Z2845⟩⟩,⟨⟨Z380,(R (R Z4222 u39 39) u103 103),Z7310,Z380⟩,⟨Z1391,Z5213,Z1391,Z1391⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z5831 u39 39) u103 103),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3032 124),(R Z6672 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R (R Z4524 u39 39) u96 96) u103 103),Z7522,(R (R u12 Z589 12) u44 44)⟩,⟨(R u93 Z1536 93),Z5452,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),Z6070,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3289 u60 60),Z6804,(R Z3289 u60 60),(R Z3289 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z6970 u128 128),(R u65 Z71 65)⟩,⟨(R u20 Z999 20),Z4811,(R Z7696 u128 128),(R u20 Z999 20)⟩,⟨Z1857,(R Z5607 u96 96),Z1857,Z1857⟩,⟨Z2748,Z6358,Z2748,Z2748⟩⟩,⟨⟨Z290,Z3994,Z7204,Z290⟩,⟨(R u20 Z1214 20),(R (R Z5107 u39 39) u103 103),Z7835,(R u20 Z1214 20)⟩,⟨Z2076,(R Z5742 u96 96),Z2076,Z2076⟩,⟨Z2864,Z6528,Z2864,Z2864⟩⟩,⟨⟨Z455,(R Z4326 u96 96),Z7353,Z455⟩,⟨(R u12 Z1416 12),(R Z5247 u96 96),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2317 109),Z5954,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z6719 u88 88),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z724,Z4576,Z7554,Z724⟩,⟨(R Z1604 u96 96),Z5475,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 Z2516 113),Z6118,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3386,(R Z6824 u88 88),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,Z7006,(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R Z4838 u96 96),Z7733,(R u93 Z1083 93)⟩,⟨Z1937,Z5638,Z1937,Z1937⟩,⟨Z2775,Z6412,Z2775,Z2775⟩⟩,⟨⟨(R Z325 u39 39),Z4047,(R Z7236 u88 88),(R Z325 u39 39)⟩,⟨Z1323,(R (R (R Z5140 u39 39) u96 96) u103 103),Z1323,Z1323⟩,⟨(R Z2158 u44 44),Z5770,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2933 113),Z6564,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4362,(R Z7376 u128 128),(R Z508 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z5992,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3181,Z6742,Z3181,Z3181⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4630 u39 39) u103 103),Z7600,(R u16 Z787 16)⟩,⟨Z1723,Z5502,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6156,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3566,Z6845,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R Z6873 u128 128),(R u65 Z19 65)⟩,⟨(R u20 Z894 20),Z4719,(R Z7646 u88 88),(R u20 Z894 20)⟩,⟨(R Z1813 u103 103),Z5547,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),Z6222,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3857,(R Z7094 u128 128),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),(R (R Z4877 u39 39) u103 103),(R Z7762 u128 128),(R Z1147 u88 88)⟩,⟨Z1969,(R (R Z5681 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2828,(R Z6460 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z362 16),Z4187,Z7270,(R u16 Z362 16)⟩,⟨Z1360,Z5172,Z1360,Z1360⟩,⟨(R u108 Z2222 108),Z5812,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2991,Z6620,Z2991,Z2991⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4438 u39 39) u103 103),(R Z7506 u88 88),(R Z563 u76 76)⟩,⟨(R u29 Z1504 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),Z6036,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3261 u128 128),Z6773,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R Z6920 u88 88),(R u1 Z39 1)⟩,⟨(R Z985 u84 84),Z4769,(R Z7676 u88 88),(R Z985 u84 84)⟩,⟨(R Z1842 u44 44),Z5579,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u124 Z2671 124),Z6272,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z273,Z3885,Z7165,Z273⟩,⟨(R Z1199 u88 88),Z5069,(R Z7793 u128 128),(R Z1199 u88 88)⟩,⟨(R Z2053 u39 39),(R (R (R Z5726 u39 39) u96 96) u103 103),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2849,Z6496,Z2849,Z2849⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4227,(R Z7320 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1402,Z5220,Z1402,Z1402⟩,⟨(R u45 Z2297 45),Z5842,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3037,Z6682,Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4534 u96 96),Z7531,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5457 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2503 49),Z6082,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3320,Z6809,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z6974 u88 88),(R u1 Z91 1)⟩,⟨(R u20 Z1003 20),(R Z4815 u96 96),(R Z7704 u128 128),(R u20 Z1003 20)⟩,⟨(R u108 Z1861 108),Z5616,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2755,Z6378,Z2755,Z2755⟩⟩,⟨⟨Z294,Z4010,Z7209,Z294⟩,⟨(R u20 Z1220 20),Z5117,Z7844,(R u20 Z1220 20)⟩,⟨(R Z2080 u103 103),(R Z5748 u96 96),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2878,Z6534,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z471 12),Z4334,Z7358,(R u12 Z471 12)⟩,⟨(R u20 Z1424 20),Z5253,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2321 109),Z5962,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6723,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4590 u39 39) u103 103),(R Z7560 u128 128),(R Z773 u80 80)⟩,⟨(R u16 Z1625 16),(R (R Z5482 u39 39) u103 103),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2522,Z6126,Z2522,Z2522⟩,⟨Z3434,Z6829,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3821,(R Z7026 u128 128),(R u65 Z129 65)⟩,⟨Z1107,(R (R (R Z4851 u39 39) u96 96) u103 103),Z7738,Z1107⟩,⟨Z1945,(R Z5653 u96 96),Z1945,Z1945⟩,⟨Z2780,Z6420,Z2780,Z2780⟩⟩,⟨⟨Z334,Z4132,Z7240,Z334⟩,⟨Z1335,(R Z5144 u96 96),Z1335,Z1335⟩,⟨(R u108 Z2166 108),Z5784,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2952,Z6572,Z2952,Z2952⟩⟩,⟨⟨Z512,Z4368,(R Z7387 u128 128),Z512⟩,⟨(R u93 Z1488 93),Z5284,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2357 109),Z6000,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3205 u128 128),Z6753,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4634 u39 39) u103 103),Z7618,(R u16 Z791 16)⟩,⟨Z1736,(R (R Z5524 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6178,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,Z6850,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R Z6880 u128 128),(R u65 Z23 65)⟩,⟨(R Z930 u84 84),Z4751,(R Z7652 u88 88),(R Z930 u84 84)⟩,⟨Z1818,Z5554,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6240,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R Z7108 u88 88),(R u65 Z233 65)⟩,⟨Z1158,(R (R Z4882 u39 39) u103 103),Z7772,Z1158⟩,⟨Z1974,Z5688,Z1974,Z1974⟩,⟨(R Z2837 u103 103),(R Z6472 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z366,Z4202,(R Z7282 u128 128),Z366⟩,⟨Z1374,Z5178,Z1374,Z1374⟩,⟨Z2231,(R (R Z5819 u39 39) u103 103),Z2231,Z2231⟩,⟨(R Z3021 u60 60),Z6656,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4483 u39 39) u103 103),(R Z7510 u88 88),(R u12 Z568 12)⟩,⟨(R u29 Z1508 29),Z5436,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R Z6054 u88 88),Z2435,Z2435⟩,⟨Z3268,Z6793,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,Z6949,(R u65 Z63 65)⟩,⟨(R u20 Z991 20),(R (R Z4776 u39 39) u103 103),(R (R Z7681 u88 88) u128 128),(R u20 Z991 20)⟩,⟨(R u108 Z1849 108),Z5589,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2713 113),Z6280,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z281,Z3958,Z7178,Z281⟩,⟨Z1205,(R Z5091 u96 96),Z7805,Z1205⟩,⟨Z2068,(R (R (R Z5731 u39 39) u96 96) u103 103),Z2068,Z2068⟩,⟨Z2853,Z6504,Z2853,Z2853⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4239,(R Z7337 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1408,Z5229,Z1408,Z1408⟩,⟨(R u45 Z2305 45),Z5858,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3044,(R Z6700 u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u16 Z682 16),(R Z4548 u96 96),(R Z7538 u128 128),(R u16 Z682 16)⟩,⟨(R u29 Z1566 29),(R Z5463 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),Z6090,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,Z6814,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,Z6984,(R u1 Z101 1)⟩,⟨(R u20 Z1007 20),Z4821,(R Z7711 u128 128),(R u20 Z1007 20)⟩,⟨Z1867,Z5623,Z1867,Z1867⟩,⟨Z2763,Z6394,Z2763,Z2763⟩⟩,⟨⟨Z298,(R (R Z4019 u39 39) u103 103),Z7219,Z298⟩,⟨(R u93 Z1287 93),Z5125,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z5754,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6546,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z491,(R (R Z4340 u39 39) u103 103),Z7362,Z491⟩,⟨(R u124 Z1443 124),(R Z5261 u96 96),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2325 109),Z5974,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6729,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 Z779 16),Z4594,(R Z7576 u88 88),(R u16 Z779 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5487 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),Z6136,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3506,Z6834,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3827,Z7039,(R u20 (R u12 Z158 12) 20)⟩,⟨Z1117,(R Z4857 u96 96),Z7743,Z1117⟩,⟨Z1950,(R Z5658 u96 96),Z1950,Z1950⟩,⟨Z2784,Z6432,Z2784,Z2784⟩⟩,⟨⟨(R Z348 u103 103),(R Z4148 u96 96),Z7249,(R Z348 u103 103)⟩,⟨Z1345,(R (R Z5149 u39 39) u103 103),Z1345,Z1345⟩,⟨(R u108 Z2176 108),(R (R Z5791 u39 39) u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2969 u60 60),Z6584,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4386,Z7490,(R u12 Z522 12)⟩,⟨(R u93 Z1492 93),(R (R Z5288 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2361 109),Z6012,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3209,Z6758,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R (R Z4644 u39 39) u103 103),Z7625,(R u16 (R u12 Z795 12) 16)⟩,⟨Z1759,Z5531,Z1759,Z1759⟩,⟨(R u49 Z2576 49),Z6190,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3578,Z6854,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,Z6888,(R u65 Z27 65)⟩,⟨Z934,(R Z4757 u96 96),(R Z7657 u88 88),Z934⟩,⟨Z1824,(R (R Z5561 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u20 Z2644 20),Z6250,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z255,Z3877,(R (R Z7117 u88 88) u128 128),Z255⟩,⟨Z1187,Z4903,Z7782,Z1187⟩,⟨Z2041,(R Z5710 u96 96),Z2041,Z2041⟩,⟨Z2841,(R Z6480 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z370 16),Z4217,(R Z7292 u128 128),(R u16 Z370 16)⟩,⟨Z1383,Z5188,Z1383,Z1383⟩,⟨(R u108 Z2270 108),(R (R Z5826 u39 39) u103 103),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3028 124),Z6664,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z4516 u96 96),Z7514,(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1532 93),Z5441,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u108 Z2472 108),Z6062,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3278,Z6798,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R Z6959 u88 88),(R u65 Z67 65)⟩,⟨(R u20 Z995 20),(R Z4802 u96 96),Z7689,(R u20 Z995 20)⟩,⟨(R u108 Z1853 108),(R Z5602 u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2726 113),Z6350,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z286,Z3983,Z7183,Z286⟩,⟨Z1210,Z5097,Z7810,Z1210⟩,⟨Z2072,(R Z5737 u96 96),Z2072,Z2072⟩,⟨Z2857,Z6516,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z440 65),Z4252,Z7343,(R u65 Z440 65)⟩,⟨Z1412,(R Z5236 u96 96),Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z5865,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3082 124),Z6713,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4558 u39 39) u103 103),Z7544,(R Z719 u80 80)⟩,⟨(R u93 Z1592 93),Z5471,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),(R Z6098 u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3378,(R Z6819 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,Z6992,(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R Z4827 u96 96),Z7723,(R u93 Z1070 93)⟩,⟨Z1924,(R (R Z5631 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2771,(R Z6404 u88 88),Z2771,Z2771⟩⟩,⟨⟨Z321,Z4026,(R Z7230 u88 88),Z321⟩,⟨Z1304,(R (R Z5130 u39 39) u103 103),Z1304,Z1304⟩,⟨Z2133,(R (R Z5763 u39 39) u103 103),Z2133,Z2133⟩,⟨(R u49 Z2895 49),Z6554,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z503,Z4350,Z7371,Z503⟩,⟨(R u29 Z1473 29),(R Z5266 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R Z5984 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,(R Z6736 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4614,(R Z7587 u128 128),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5495,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),Z6148,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3533,Z6839,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z180,Z3847,Z7084,Z180⟩,⟨Z1138,Z4861,(R Z7747 u128 128),Z1138⟩,⟨Z1957,(R (R Z5664 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2796,Z6440,Z2796,Z2796⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4158 u39 39) u103 103),Z7257,(R Z352 u103 103)⟩,⟨Z1350,Z5156,Z1350,Z1350⟩,⟨Z2187,Z5796,Z2187,Z2187⟩,⟨(R u124 Z2975 124),(R Z6600 u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z551,Z4396,Z7495,Z551⟩,⟨(R u93 Z1496 93),Z5298,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2365 109),Z6020,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3229,(R Z6763 u128 128),Z3229,Z3229⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4668,(R Z7635 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1763,(R Z5536 u96 96),Z1763,Z1763⟩,⟨(R u49 Z2586 49),Z6200,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3613,Z6859,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3620,Z6870,(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4706,(R (R Z7642 u88 88) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z5542,Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z6214,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3854,Z7091,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1144 u88 88),Z4872,(R Z7758 u128 128),(R Z1144 u88 88)⟩,⟨Z1966,(R (R Z5672 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2818,(R Z6454 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z359,Z4170,Z7266,Z359⟩,⟨Z1357,(R (R Z5167 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u108 Z2218 108),Z5807,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 Z2986 124),Z6614,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4430,(R Z7502 u88 88),(R Z560 u76 76)⟩,⟨(R u29 Z1501 29),Z5309,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),Z6030,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3258 u128 128),Z6769,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,Z6906,(R u65 Z34 65)⟩,⟨Z980,Z4764,(R (R Z7666 u88 88) u128 128),Z980⟩,⟨Z1834,Z5571,Z1834,Z1834⟩,⟨(R u124 Z2662 124),Z6260,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z268,Z3882,Z7158,Z268⟩,⟨(R Z1196 u88 88),(R (R Z5065 u39 39) u103 103),Z7787,(R Z1196 u88 88)⟩,⟨Z2047,(R Z5720 u96 96),Z2047,Z2047⟩,⟨Z2846,(R (R Z6490 u88 88) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z383,(R (R Z4223 u39 39) u103 103),Z7311,Z383⟩,⟨Z1394,Z5216,Z1394,Z1394⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z5833 u39 39) u103 103),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3033 124),Z6676,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4526 u96 96),Z7523,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1552 u96 96),(R Z5454 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u49 Z2493 49),Z6072,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3317,(R Z6805 u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3756,(R Z6971 u88 88),Z87⟩,⟨(R u20 Z1000 20),Z4812,Z7697,(R u20 Z1000 20)⟩,⟨(R u108 Z1858 108),Z5608,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2749,Z6362,Z2749,Z2749⟩⟩,⟨⟨Z291,Z3998,Z7205,Z291⟩,⟨Z1216,Z5110,(R Z7836 u128 128),Z1216⟩,⟨(R Z2077 u103 103),(R Z5743 u96 96),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2867,(R Z6530 u128 128),Z2867,Z2867⟩⟩,⟨⟨Z459,(R Z4328 u96 96),Z7354,Z459⟩,⟨(R u20 Z1418 20),Z5248,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2318 109),Z5956,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3093 124),Z6720,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4584,Z7555,(R u16 Z729 16)⟩,⟨(R u16 Z1616 16),Z5476,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2517 113),Z6120,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3427,(R Z6825 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R Z7008 u128 128),(R u65 Z126 65)⟩,⟨Z1091,(R (R Z4841 u39 39) u103 103),Z7735,Z1091⟩,⟨Z1940,Z5645,Z1940,Z1940⟩,⟨Z2776,Z6414,Z2776,Z2776⟩⟩,⟨⟨Z328,Z4048,(R (R Z7237 u88 88) u128 128),Z328⟩,⟨Z1327,(R Z5141 u96 96),Z1327,Z1327⟩,⟨(R Z2159 u44 44),Z5775,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2934 113),(R Z6566 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4364,Z7383,(R Z509 u76 76)⟩,⟨(R u93 Z1485 93),Z5279,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z5994,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3182,Z6748,Z3182,Z3182⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R (R Z4631 u39 39) u103 103),Z7603,(R u16 (R u12 Z788 12) 16)⟩,⟨Z1733,(R (R Z5513 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2554 113),Z6160,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3568,Z6846,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z6874,(R u65 Z20 65)⟩,⟨Z908,Z4720,(R Z7647 u88 88),Z908⟩,⟨(R Z1814 u103 103),Z5549,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),Z6228,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,Z7101,(R u65 Z226 65)⟩,⟨Z1148,(R (R Z4878 u39 39) u103 103),(R Z7765 u128 128),Z1148⟩,⟨Z1971,(R (R Z5682 u39 39) u103 103),Z1971,Z1971⟩,⟨Z2831,(R Z6462 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z363,Z4188,Z7278,Z363⟩,⟨Z1368,Z5173,Z1368,Z1368⟩,⟨(R u108 Z2223 108),Z5816,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2999,Z6624,Z2999,Z2999⟩⟩,⟨⟨Z564,Z4442,(R Z7507 u88 88),Z564⟩,⟨(R u29 Z1505 29),Z5426,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6046,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,Z6774,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,Z6946,(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z4770,(R (R Z7677 u88 88) u128 128),(R Z986 u84 84)⟩,⟨Z1845,Z5580,Z1845,Z1845⟩,⟨(R Z2677 u84 84),Z6274,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z275,Z3886,(R Z7169 u128 128),Z275⟩,⟨Z1200,Z5071,(R Z7796 u128 128),Z1200⟩,⟨(R Z2055 u39 39),(R (R (R Z5727 u39 39) u96 96) u103 103),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2850,Z6498,Z2850,Z2850⟩⟩,⟨⟨(R Z401 u80 80),Z4228,(R Z7332 u88 88),(R Z401 u80 80)⟩,⟨Z1403,Z5223,Z1403,Z1403⟩,⟨(R u45 Z2299 45),Z5846,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3038,Z6684,Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4538 u96 96),Z7533,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5458 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),Z6084,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3321,Z6810,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R Z6976 u88 88),(R u1 Z92 1)⟩,⟨(R u20 Z1004 20),Z4816,Z7706,(R u20 Z1004 20)⟩,⟨(R u108 Z1862 108),Z5618,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2756,Z6380,Z2756,Z2756⟩⟩,⟨⟨Z295,Z4012,(R Z7214 u128 128),Z295⟩,⟨(R u29 Z1255 29),Z5118,(R Z7845 u128 128),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R Z5749 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2887 u128 128),Z6536,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u12 Z472 12),Z4336,Z7359,(R u12 Z472 12)⟩,⟨(R u12 Z1425 12),Z5254,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2322 109),Z5964,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,Z6725,Z3105,Z3105⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4591 u39 39) u103 103),(R Z7567 u88 88),(R Z774 u80 80)⟩,⟨(R u16 Z1626 16),(R (R Z5483 u39 39) u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2523 49),Z6128,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,Z6830,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,Z7029,(R u65 Z130 65)⟩,⟨Z1108,(R Z4852 u96 96),Z7739,Z1108⟩,⟨Z1946,(R Z5654 u96 96),Z1946,Z1946⟩,⟨Z2781,Z6426,Z2781,Z2781⟩⟩,⟨⟨Z340,Z4134,Z7242,Z340⟩,⟨Z1341,(R Z5146 u96 96),Z1341,Z1341⟩,⟨Z2171,Z5785,Z2171,Z2171⟩,⟨Z2965,Z6578,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z513 12),(R Z4378 u96 96),Z7390,(R u12 Z513 12)⟩,⟨(R u93 Z1489 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2358 109),Z6006,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3206 u128 128),Z6754,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4636 u39 39) u103 103),Z7620,(R u16 Z792 16)⟩,⟨Z1749,Z5526,Z1749,Z1749⟩,⟨(R u113 Z2558 113),Z6182,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3574,Z6851,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,Z6881,(R u65 Z24 65)⟩,⟨(R Z931 u84 84),Z4753,(R Z7654 u88 88),(R Z931 u84 84)⟩,⟨Z1819,Z5555,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6244,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R Z7109 u88 88),(R u65 Z239 65)⟩,⟨Z1167,Z4887,Z7773,Z1167⟩,⟨Z1975,Z5693,Z1975,Z1975⟩,⟨(R Z2838 u103 103),(R Z6474 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u16 Z367 16),Z4203,Z7285,(R u16 Z367 16)⟩,⟨Z1375,Z5182,Z1375,Z1375⟩,⟨Z2233,(R (R Z5822 u39 39) u103 103),Z2233,Z2233⟩,⟨(R Z3023 u60 60),Z6658,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4494,(R (R Z7511 u88 88) u128 128),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1509 29),Z5437,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u16 Z2455 16),(R Z6056 u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3272,(R Z6794 u88 88),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3712,Z6950,(R u65 Z64 65)⟩,⟨(R u20 Z992 20),Z4779,(R (R Z7684 u88 88) u128 128),(R u20 Z992 20)⟩,⟨Z1850,Z5593,Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z6284,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z282,Z3978,Z7179,Z282⟩,⟨(R u20 Z1206 20),Z5092,Z7806,(R u20 Z1206 20)⟩,⟨Z2069,(R Z5732 u96 96),Z2069,Z2069⟩,⟨Z2854,Z6510,Z2854,Z2854⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4246,(R Z7338 u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1409,Z5230,Z1409,Z1409⟩,⟨(R u45 Z2306 45),Z5859,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3051,Z6704,Z3051,Z3051⟩⟩,⟨⟨Z696,(R Z4550 u96 96),Z7540,Z696⟩,⟨(R u29 Z1568 29),Z5464,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2509 113),Z6092,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3372,Z6815,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,Z6986,(R u1 Z102 1)⟩,⟨(R u20 Z1008 20),Z4822,Z7718,(R u20 Z1008 20)⟩,⟨(R u109 Z1905 109),(R (R Z5626 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,(R Z6398 u128 128),Z2764,Z2764⟩⟩,⟨⟨Z299,(R (R Z4020 u39 39) u103 103),(R Z7227 u88 88),Z299⟩,⟨(R u93 Z1292 93),Z5126,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5757,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6548,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z492,Z4342,Z7364,Z492⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z5262 u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2326 109),Z5978,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6730 u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z780 16),Z4605,(R (R Z7577 u88 88) u128 128),(R u16 Z780 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5488,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6138,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3527,Z6835,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3830,Z7054,(R u12 Z159 12)⟩,⟨Z1119,(R Z4858 u96 96),Z7744,Z1119⟩,⟨Z1951,(R Z5659 u96 96),Z1951,Z1951⟩,⟨Z2785,Z6434,Z2785,Z2785⟩⟩,⟨⟨(R Z349 u103 103),Z4150,Z7251,(R Z349 u103 103)⟩,⟨Z1347,Z5150,Z1347,Z1347⟩,⟨(R u108 Z2177 108),(R (R Z5792 u39 39) u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2970 u60 60),Z6588,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z531,(R (R Z4390 u39 39) u103 103),Z7491,Z531⟩,⟨(R u93 Z1493 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2362 109),Z6014,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3211,Z6759,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z4648 u39 39) u103 103),(R Z7629 u128 128),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1760,(R Z5533 u96 96),Z1760,Z1760⟩,⟨(R u49 Z2577 49),Z6194,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3589,(R Z6855 u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,Z6895,(R u65 Z28 65)⟩,⟨Z936,Z4758,(R (R Z7659 u88 88) u128 128),Z936⟩,⟨Z1825,(R (R Z5562 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u20 Z2647 20),Z6252,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z261,Z3878,Z7128,Z261⟩,⟨Z1190,Z5059,Z7783,Z1190⟩,⟨Z2042,(R Z5712 u96 96),Z2042,Z2042⟩,⟨Z2842,(R Z6482 u88 88),Z2842,Z2842⟩⟩,⟨⟨(R u16 Z371 16),Z4218,Z7307,(R u16 Z371 16)⟩,⟨Z1384,Z5192,Z1384,Z1384⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z5827 u39 39) u103 103),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3029 124),Z6666,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z4520 u96 96),Z7516,(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1533 93),(R Z5443 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6064,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3279,Z6800,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,Z6961,(R u65 Z68 65)⟩,⟨(R u20 Z996 20),Z4803,Z7691,(R u20 Z996 20)⟩,⟨Z1854,(R Z5603 u96 96),Z1854,Z1854⟩,⟨Z2731,Z6352,Z2731,Z2731⟩⟩,⟨⟨Z287,Z3984,(R Z7187 u128 128),Z287⟩,⟨Z1211,Z5100,(R Z7811 u128 128),Z1211⟩,⟨Z2073,(R Z5738 u96 96),Z2073,Z2073⟩,⟨Z2858,Z6518,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z441 65),Z4314,Z7344,(R u65 Z441 65)⟩,⟨Z1413,Z5238,Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z5868,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6714,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4559 u39 39) u103 103),(R Z7545 u128 128),(R Z720 u80 80)⟩,⟨(R u93 Z1593 93),Z5472,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R Z6100 u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3382,(R Z6820 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,Z6995,(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z4828,Z7725,(R u93 Z1076 93)⟩,⟨Z1928,Z5632,Z1928,Z1928⟩,⟨Z2772,Z6406,Z2772,Z2772⟩⟩,⟨⟨(R Z322 u39 39),Z4030,(R Z7232 u88 88),(R Z322 u39 39)⟩,⟨Z1307,Z5131,Z1307,Z1307⟩,⟨Z2136,(R (R Z5764 u39 39) u103 103),Z2136,Z2136⟩,⟨(R u113 Z2921 113),Z6556,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z504,Z4352,Z7372,Z504⟩,⟨(R u29 Z1474 29),(R Z5267 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z5986,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3169,Z6737,Z3169,Z3169⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R Z4622 u39 39) u103 103),Z7591,(R u16 (R u12 Z784 12) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5497,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),Z6150,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3536,Z6840,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3848,Z7085,(R (R Z188 u76 76) u84 84)⟩,⟨Z1139,Z4864,Z7754,Z1139⟩,⟨Z1960,Z5665,Z1960,Z1960⟩,⟨Z2809,Z6444,Z2809,Z2809⟩⟩,⟨⟨Z353,(R (R Z4159 u39 39) u103 103),Z7259,Z353⟩,⟨Z1353,(R (R Z5157 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2189,Z5797,Z2189,Z2189⟩,⟨(R u124 Z2976 124),Z6606,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z555,Z4402,Z7496,Z555⟩,⟨(R u93 Z1497 93),Z5299,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2382,Z6022,Z2382,Z2382⟩,⟨Z3233,Z6765,Z3233,Z3233⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4687,(R Z7637 u88 88),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,(R Z5537 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6202,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3614,Z6860,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3632,Z6871,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4714,(R Z7643 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),(R (R Z5543 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2604 113),Z6216,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3855,Z7092,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1145 u88 88),Z4875,Z7759,(R Z1145 u88 88)⟩,⟨Z1967,Z5674,Z1967,Z1967⟩,⟨Z2820,(R Z6456 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z360,Z4176,Z7267,Z360⟩,⟨Z1358,(R (R Z5168 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u108 Z2219 108),Z5809,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z2987 124),Z6616,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4431,(R Z7503 u88 88),(R Z561 u76 76)⟩,⟨(R u29 Z1502 29),Z5312,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),Z6032,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3259 u128 128),Z6770,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z6911,Z35⟩,⟨(R Z983 u84 84),Z4766,(R Z7673 u88 88),(R Z983 u84 84)⟩,⟨Z1837,Z5572,Z1837,Z1837⟩,⟨(R u124 Z2665 124),Z6264,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z269,Z3883,Z7159,Z269⟩,⟨(R Z1197 u88 88),Z5067,Z7789,(R Z1197 u88 88)⟩,⟨Z2049,(R Z5724 u96 96),Z2049,Z2049⟩,⟨Z2847,(R (R Z6492 u88 88) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z386,(R (R Z4224 u39 39) u103 103),Z7312,Z386⟩,⟨Z1395,Z5217,Z1395,Z1395⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z5834 u39 39) u103 103),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3034 124),Z6678,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4528 u96 96),Z7525,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R Z5455 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z6078,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3318,(R Z6806 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z6972 u88 88),Z88⟩,⟨(R u20 Z1001 20),Z4813,Z7699,(R u20 Z1001 20)⟩,⟨(R u108 Z1859 108),(R (R Z5609 u39 39) u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2750,Z6366,Z2750,Z2750⟩⟩,⟨⟨Z292,(R Z4006 u96 96),Z7206,Z292⟩,⟨(R u20 Z1218 20),Z5111,(R Z7839 u128 128),(R u20 Z1218 20)⟩,⟨(R Z2078 u103 103),(R Z5745 u96 96),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2869,(R Z6532 u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z460 12),Z4332,Z7356,(R u12 Z460 12)⟩,⟨(R u12 Z1419 12),Z5249,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2319 109),Z5958,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6721,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R Z771 u80 80),Z4587,(R Z7556 u128 128),(R Z771 u80 80)⟩,⟨(R u16 Z1623 16),Z5477,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2519 113),(R Z6122 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3432,(R Z6826 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,Z7022,(R u65 Z127 65)⟩,⟨Z1095,Z4847,Z7736,Z1095⟩,⟨Z1941,Z5646,Z1941,Z1941⟩,⟨Z2777,Z6416,Z2777,Z2777⟩⟩,⟨⟨Z331,Z4123,Z7238,Z331⟩,⟨Z1330,(R Z5142 u96 96),Z1330,Z1330⟩,⟨(R u108 Z2164 108),Z5779,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2942,(R Z6568 u128 128),Z2942,Z2942⟩⟩,⟨⟨Z510,Z4366,Z7384,Z510⟩,⟨(R u93 Z1486 93),Z5281,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2339 45),Z5996,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3183,Z6750,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R (R Z4632 u39 39) u103 103),Z7606,(R u16 (R u12 Z789 12) 16)⟩,⟨Z1734,Z5516,Z1734,Z1734⟩,⟨(R u113 Z2555 113),Z6164,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3569,(R Z6847 u128 128),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z6876,(R u65 Z21 65)⟩,⟨Z926,Z4730,(R Z7648 u88 88),Z926⟩,⟨Z1815,Z5550,Z1815,Z1815⟩,⟨(R u113 Z2614 113),(R Z6232 u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R Z7106 u128 128),(R u65 Z227 65)⟩,⟨Z1154,(R (R Z4879 u39 39) u103 103),Z7770,Z1154⟩,⟨Z1972,(R (R Z5683 u39 39) u103 103),Z1972,Z1972⟩,⟨(R Z2834 u103 103),(R Z6464 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u16 Z364 16),Z4194,Z7279,(R u16 Z364 16)⟩,⟨Z1369,Z5174,Z1369,Z1369⟩,⟨(R u108 Z2224 108),(R (R Z5817 u39 39) u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3011,(R Z6628 u128 128),Z3011,Z3011⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4450,(R Z7508 u88 88),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u29 Z1506 29),(R Z5432 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z6050,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3266,Z6777,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R Z6947 u88 88),(R u1 Z44 1)⟩,⟨Z988,Z4772,(R Z7678 u88 88),Z988⟩,⟨(R u108 Z1846 108),(R Z5587 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2682 49),Z6276,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,Z3887,Z7174,Z276⟩,⟨(R u20 Z1202 20),Z5072,Z7803,(R u20 Z1202 20)⟩,⟨Z2056,(R (R (R Z5728 u39 39) u96 96) u103 103),Z2056,Z2056⟩,⟨Z2851,Z6500,Z2851,Z2851⟩⟩,⟨⟨(R Z402 u88 88),Z4230,(R Z7333 u88 88),(R Z402 u88 88)⟩,⟨Z1406,(R Z5224 u96 96),Z1406,Z1406⟩,⟨(R u45 Z2301 45),Z5848,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3042,(R Z6688 u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4540 u96 96),Z7534,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5459 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z6086,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,Z6812,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,(R (R Z6981 u88 88) u128 128),(R u1 Z99 1)⟩,⟨(R u20 Z1005 20),(R (R Z4818 u39 39) u103 103),Z7707,(R u20 Z1005 20)⟩,⟨Z1863,Z5620,Z1863,Z1863⟩,⟨Z2757,Z6382,Z2757,Z2757⟩⟩,⟨⟨Z296,Z4016,(R Z7215 u88 88),Z296⟩,⟨(R u93 Z1281 93),Z5121,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R Z5752 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6538,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4338 u39 39) u103 103),Z7360,(R u12 Z475 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z5259 u96 96),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2323 109),Z5966,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6726,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z776,(R (R Z4592 u39 39) u103 103),(R Z7570 u88 88),Z776⟩,⟨Z1628,(R (R Z5484 u39 39) u103 103),Z1628,Z1628⟩,⟨(R u49 Z2524 49),Z6130,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z6831,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3824,(R Z7030 u128 128),Z139⟩,⟨Z1111,(R Z4854 u96 96),(R Z7740 u128 128),Z1111⟩,⟨Z1947,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1947,Z1947⟩,⟨Z2782,Z6428,Z2782,Z2782⟩⟩,⟨⟨Z343,Z4138,Z7243,Z343⟩,⟨Z1343,(R Z5147 u96 96),Z1343,Z1343⟩,⟨(R u108 Z2174 108),Z5788,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2967 u60 60),Z6580,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u12 Z518 12),Z4382,(R Z7397 u128 128),(R u12 Z518 12)⟩,⟨(R u93 Z1490 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z6008,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3207 u128 128),Z6755,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4642 u39 39) u103 103),Z7621,(R u16 Z793 16)⟩,⟨Z1751,Z5527,Z1751,Z1751⟩,⟨Z2574,(R Z6186 u88 88),Z2574,Z2574⟩,⟨Z3575,Z6852,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R Z6883 u128 128),(R u65 Z25 65)⟩,⟨(R Z932 u84 84),Z4755,(R Z7655 u88 88),(R Z932 u84 84)⟩,⟨Z1821,(R (R Z5559 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2626,(R Z6246 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z244,Z3875,(R Z7110 u88 88),Z244⟩,⟨Z1170,Z4888,Z7774,Z1170⟩,⟨Z1976,Z5701,Z1976,Z1976⟩,⟨(R Z2839 u103 103),(R Z6476 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4210 u96 96),(R Z7286 u128 128),(R u16 Z368 16)⟩,⟨Z1380,Z5185,Z1380,Z1380⟩,⟨Z2241,(R (R Z5823 u39 39) u103 103),Z2241,Z2241⟩,⟨Z3025,Z6660,Z3025,Z3025⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4506,Z7512,(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1510 29),Z5438,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2456 u44 44),Z6058,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3273,Z6795,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,Z6953,(R u65 Z65 65)⟩,⟨(R u20 Z993 20),Z4780,(R (R Z7687 u88 88) u128 128),(R u20 Z993 20)⟩,⟨Z1851,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1851,Z1851⟩,⟨(R u113 Z2719 113),Z6288,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z284,Z3980,Z7180,Z284⟩,⟨(R u20 Z1207 20),Z5093,(R Z7807 u128 128),(R u20 Z1207 20)⟩,⟨Z2070,(R Z5733 u96 96),Z2070,Z2070⟩,⟨Z2855,Z6512,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z408 1),Z4248,(R Z7339 u88 88),(R u1 Z408 1)⟩,⟨Z1410,Z5234,Z1410,Z1410⟩,⟨(R u45 Z2308 45),Z5862,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3080 124),(R Z6708 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z714,(R Z4552 u96 96),Z7542,Z714⟩,⟨(R u93 Z1590 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z6094,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3373,(R Z6817 u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,Z6987,(R u1 Z103 1)⟩,⟨(R u20 Z1009 20),Z4824,Z7719,(R u20 Z1009 20)⟩,⟨(R u109 Z1906 109),(R (R Z5627 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R Z6400 u128 128),Z2768,Z2768⟩⟩,⟨⟨Z300,Z4022,(R Z7228 u88 88),Z300⟩,⟨(R u93 Z1293 93),(R Z5127 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z5760,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6550,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z495,Z4346,Z7368,Z495⟩,⟨(R u29 Z1468 29),(R Z5263 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2328 109),Z5980,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6734,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z781 16),Z4606,Z7582,(R u16 Z781 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5489,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6140,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3528,Z6837,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3842,Z7082,(R u20 (R u12 Z161 12) 20)⟩,⟨Z1128,Z4859,Z7745,Z1128⟩,⟨Z1953,(R Z5661 u96 96),Z1953,Z1953⟩,⟨Z2786,Z6436,Z2786,Z2786⟩⟩,⟨⟨(R Z350 u103 103),Z4152,Z7252,(R Z350 u103 103)⟩,⟨Z1348,Z5151,Z1348,Z1348⟩,⟨(R u108 Z2178 108),(R (R Z5794 u39 39) u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2972 u60 60),Z6592,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z538,(R (R Z4391 u39 39) u103 103),Z7492,Z538⟩,⟨(R u93 Z1494 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),Z6016,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3216,Z6760,Z3216,Z3216⟩⟩,⟨⟨(R u16 Z797 16),Z4654,(R Z7633 u88 88),(R u16 Z797 16)⟩,⟨Z1761,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2578 49),Z6196,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3591,Z6857,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,Z6901,(R u65 Z29 65)⟩,⟨(R u20 Z941 20),(R (R Z4760 u39 39) u103 103),(R Z7661 u88 88),(R u20 Z941 20)⟩,⟨Z1828,(R (R Z5564 u39 39) u103 103),Z1828,Z1828⟩,⟨(R Z2649 u60 60),Z6254,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z262,Z3879,Z7131,Z262⟩,⟨Z1192,Z5061,Z7784,Z1192⟩,⟨Z2043,(R Z5716 u96 96),Z2043,Z2043⟩,⟨Z2843,(R Z6484 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z372,Z4219,(R Z7308 u88 88),Z372⟩,⟨Z1385,Z5208,Z1385,Z1385⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R Z5828 u39 39) u103 103),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3030 124),Z6668,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4522 u39 39) u96 96) u103 103),Z7517,(R u12 Z579 12)⟩,⟨(R u93 Z1534 93),Z5444,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),Z6066,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3280,Z6801,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,Z6962,(R u65 Z69 65)⟩,⟨(R u20 Z997 20),Z4804,Z7693,(R u20 Z997 20)⟩,⟨(R u108 Z1855 108),(R Z5604 u96 96),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2734,(R Z6354 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z288,Z3990,Z7202,Z288⟩,⟨(R u20 Z1212 20),Z5101,(R Z7814 u128 128),(R u20 Z1212 20)⟩,⟨Z2074,(R Z5739 u96 96),Z2074,Z2074⟩,⟨Z2859,Z6520,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),Z4316,Z7345,(R u65 Z446 65)⟩,⟨Z1414,(R (R Z5239 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z5871,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3087 124),Z6717,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4560 u39 39) u103 103),Z7552,(R Z721 u80 80)⟩,⟨(R u93 Z1594 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z6108,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3384,(R Z6821 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,Z7003,(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z4831,(R Z7726 u128 128),(R u93 Z1077 93)⟩,⟨Z1930,Z5633,Z1930,Z1930⟩,⟨Z2773,Z6408,Z2773,Z2773⟩⟩,⟨⟨(R Z323 u39 39),Z4034,(R Z7233 u88 88),(R Z323 u39 39)⟩,⟨Z1316,Z5133,Z1316,Z1316⟩,⟨Z2156,(R (R Z5766 u39 39) u103 103),Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z6558,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4354,Z7373,(R Z506 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z5269 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z5988,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3176,Z6738,Z3176,Z3176⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4624 u39 39) u103 103),Z7592,(R u16 Z785 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5499,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),Z6152,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3540,Z6842,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3850,Z7086,(R Z189 u76 76)⟩,⟨Z1140,Z4866,Z7755,Z1140⟩,⟨Z1961,Z5666,Z1961,Z1961⟩,⟨(R Z2810 u39 39),(R Z6448 u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4160 u39 39) u103 103),Z7261,(R u16 Z355 16)⟩,⟨Z1354,Z5158,Z1354,Z1354⟩,⟨Z2209,Z5800,Z2209,Z2209⟩,⟨(R u124 Z2983 124),Z6608,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z556,Z4414,Z7498,Z556⟩,⟨(R u93 Z1498 93),Z5301,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z6024,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3234,Z6766,Z3234,Z3234⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4694,(R Z7638 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1774,(R Z5538 u96 96),Z1774,Z1774⟩,⟨(R u49 Z2589 49),Z6204,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3615,Z6861,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32855 ok32855)
